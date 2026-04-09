/*-------------------------------------------------------------------------
 *
 * index_advisor.c
 *	  Heuristic scoring engine for index candidates.
 *
 * On each advisor pass the BGW drains the ring buffer, aggregates
 * per-(relid, attnum, usage_type) counters, scores each candidate with
 *
 *   score = (exec_freq * cost_reduction_est) / (write_penalty * storage_est)
 *
 * and creates indexes whose score exceeds autoindex.min_score, subject
 * to per-table caps and duplicate checks.
 *
 * Portions Copyright (c) 1996-2026, PostgreSQL Global Development Group
 * Portions Copyright (c) 1994, Regents of the University of California
 *
 * src/backend/autoindex/index_advisor.c
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "autoindex/autoindex.h"

#include "access/htup_details.h"
#include "catalog/pg_class.h"
#include "catalog/pg_statistic.h"
#include "executor/spi.h"
#include "utils/builtins.h"
#include "utils/fmgroids.h"
#include "utils/lsyscache.h"
#include "utils/rel.h"
#include "utils/syscache.h"

/* ----------------------------------------------------------------
 * Aggregation hash table (BGW-local memory)
 * ----------------------------------------------------------------
 */

/* Usage type for a column */
typedef enum ColUsageType
{
	USAGE_PREDICATE = 'p',
	USAGE_SORT = 's',
	USAGE_JOIN = 'j'
} ColUsageType;

typedef struct ColStatsKey
{
	Oid			relid;
	int16		attnum;
	ColUsageType usage_type;
} ColStatsKey;

typedef struct ColStatsEntry
{
	ColStatsKey key;
	int64		exec_count;
	double		total_plan_cost;
	TimestampTz last_seen;
} ColStatsEntry;

/*
 * Simple fixed-size hash table for aggregation.
 * Keeps things simple for a course project.
 */
#define ADVISOR_HASH_SIZE	2048
#define ADVISOR_HASH_MASK	(ADVISOR_HASH_SIZE - 1)

static ColStatsEntry advisor_hash[ADVISOR_HASH_SIZE];
static bool advisor_hash_used[ADVISOR_HASH_SIZE];

static void
advisor_hash_reset(void)
{
	memset(advisor_hash_used, 0, sizeof(advisor_hash_used));
}

static uint32
advisor_hash_fn(Oid relid, int16 attnum, ColUsageType utype)
{
	uint32		h = (uint32) relid;

	h = h * 31 + (uint32) attnum;
	h = h * 31 + (uint32) utype;
	return h & ADVISOR_HASH_MASK;
}

static ColStatsEntry *
advisor_hash_find_or_create(Oid relid, int16 attnum, ColUsageType utype)
{
	uint32		idx = advisor_hash_fn(relid, attnum, utype);
	uint32		start = idx;

	for (;;)
	{
		if (!advisor_hash_used[idx])
		{
			/* empty slot -- initialize */
			advisor_hash_used[idx] = true;
			memset(&advisor_hash[idx], 0, sizeof(ColStatsEntry));
			advisor_hash[idx].key.relid = relid;
			advisor_hash[idx].key.attnum = attnum;
			advisor_hash[idx].key.usage_type = utype;
			return &advisor_hash[idx];
		}
		if (advisor_hash[idx].key.relid == relid &&
			advisor_hash[idx].key.attnum == attnum &&
			advisor_hash[idx].key.usage_type == utype)
		{
			return &advisor_hash[idx];
		}
		idx = (idx + 1) & ADVISOR_HASH_MASK;
		if (idx == start)
			return NULL;		/* table full -- unlikely */
	}
}

/* ----------------------------------------------------------------
 * Drain ring buffer into aggregation table
 * ----------------------------------------------------------------
 */
static void
drain_ring_buffer(void)
{
	WorkloadRingBuffer *ring;
	uint64		head;
	uint64		tail;
	int			i;

	if (AutoIndexShmem == NULL)
		return;

	ring = &AutoIndexShmem->ring;
	head = pg_atomic_read_u64(&ring->head);
	tail = pg_atomic_read_u64(&ring->tail);

	while (head != tail)
	{
		WorkloadEntry *e = &ring->entries[head & AUTOINDEX_RING_MASK];

		/* aggregate predicate columns */
		for (i = 0; i < e->n_pred; i++)
		{
			ColStatsEntry *cs = advisor_hash_find_or_create(
				e->pred_relids[i], e->pred_attnums[i], USAGE_PREDICATE);
			if (cs)
			{
				cs->exec_count++;
				cs->total_plan_cost += e->plan_cost;
				cs->last_seen = e->ts;
			}
		}

		/* aggregate sort columns */
		for (i = 0; i < e->n_sort; i++)
		{
			ColStatsEntry *cs = advisor_hash_find_or_create(
				e->sort_relids[i], e->sort_attnums[i], USAGE_SORT);
			if (cs)
			{
				cs->exec_count++;
				cs->total_plan_cost += e->plan_cost;
				cs->last_seen = e->ts;
			}
		}

		/* aggregate join columns */
		for (i = 0; i < e->n_join; i++)
		{
			ColStatsEntry *cs = advisor_hash_find_or_create(
				e->join_relids[i], e->join_attnums[i], USAGE_JOIN);
			if (cs)
			{
				cs->exec_count++;
				cs->total_plan_cost += e->plan_cost;
				cs->last_seen = e->ts;
			}
		}

		head++;
	}

	/* advance the shared head pointer */
	pg_atomic_write_u64(&ring->head, head);
}

/* ----------------------------------------------------------------
 * Candidate scoring
 * ----------------------------------------------------------------
 */

typedef struct IndexCandidate
{
	Oid			relid;
	int16		attnum;
	int64		exec_freq;
	double		avg_cost;
	double		score;
} IndexCandidate;

/*
 * Estimate write penalty for a table using pg_stat_user_tables.
 * Returns writes/sec estimate, minimum 1.0.
 */
static double
estimate_write_penalty(Oid relid)
{
	int			ret;
	double		writes = 1.0;
	StringInfoData query;

	initStringInfo(&query);
	appendStringInfo(&query,
					 "SELECT COALESCE(n_tup_ins + n_tup_upd + n_tup_del, 0) "
					 "FROM pg_stat_user_tables WHERE relid = %u", relid);

	ret = SPI_execute(query.data, true, 1);
	if (ret == SPI_OK_SELECT && SPI_processed > 0)
	{
		char	   *val = SPI_getvalue(SPI_tuptable->vals[0],
									  SPI_tuptable->tupdesc, 1);
		if (val != NULL)
		{
			double		total_writes = strtod(val, NULL);

			/* normalize: assume stats cover ~300s window */
			writes = (total_writes / 300.0);
			if (writes < 1.0)
				writes = 1.0;
			pfree(val);
		}
	}
	pfree(query.data);
	return writes;
}

/*
 * Estimate storage for a hypothetical single-column btree index.
 * Returns size in bytes, minimum 8192.
 */
static double
estimate_storage(Oid relid)
{
	int			ret;
	double		storage = 8192.0;
	StringInfoData query;

	initStringInfo(&query);
	appendStringInfo(&query,
					 "SELECT COALESCE(reltuples * 32 * 1.3, 8192) "
					 "FROM pg_class WHERE oid = %u", relid);

	ret = SPI_execute(query.data, true, 1);
	if (ret == SPI_OK_SELECT && SPI_processed > 0)
	{
		char	   *val = SPI_getvalue(SPI_tuptable->vals[0],
									  SPI_tuptable->tupdesc, 1);
		if (val != NULL)
		{
			storage = strtod(val, NULL);
			if (storage < 8192.0)
				storage = 8192.0;
			pfree(val);
		}
	}
	pfree(query.data);
	return storage;
}

/*
 * Check if an index already exists on (relid, attnum).
 */
static bool
index_already_exists(Oid relid, int16 attnum)
{
	int			ret;
	bool		exists = false;
	StringInfoData query;

	initStringInfo(&query);
	appendStringInfo(&query,
					 "SELECT 1 FROM pg_index i "
					 "JOIN pg_attribute a ON a.attrelid = i.indexrelid "
					 "WHERE i.indrelid = %u "
					 "AND a.attnum = 1 "
					 "AND EXISTS ("
					 "  SELECT 1 FROM pg_attribute a2 "
					 "  WHERE a2.attrelid = i.indrelid "
					 "  AND a2.attnum = %d "
					 "  AND a2.attname = a.attname"
					 ") LIMIT 1",
					 relid, attnum);

	ret = SPI_execute(query.data, true, 1);
	if (ret == SPI_OK_SELECT && SPI_processed > 0)
		exists = true;

	pfree(query.data);
	return exists;
}

/*
 * Count how many auto-created indexes exist on a table.
 * We identify auto-created indexes by naming convention: "autoindex_%".
 */
static int
count_auto_indexes(Oid relid)
{
	int			ret;
	int			count = 0;
	StringInfoData query;

	initStringInfo(&query);
	appendStringInfo(&query,
					 "SELECT count(*) FROM pg_class c "
					 "JOIN pg_index i ON c.oid = i.indexrelid "
					 "WHERE i.indrelid = %u "
					 "AND c.relname LIKE 'autoindex_%%'",
					 relid);

	ret = SPI_execute(query.data, true, 1);
	if (ret == SPI_OK_SELECT && SPI_processed > 0)
	{
		char	   *val = SPI_getvalue(SPI_tuptable->vals[0],
									  SPI_tuptable->tupdesc, 1);
		if (val != NULL)
		{
			count = atoi(val);
			pfree(val);
		}
	}
	pfree(query.data);
	return count;
}

/*
 * Get the column name for (relid, attnum).
 */
static char *
get_column_name(Oid relid, int16 attnum)
{
	return get_attname(relid, attnum, false);
}

/*
 * Get the table name for relid.
 */
static char *
get_table_name(Oid relid)
{
	return get_rel_name(relid);
}

/*
 * Create an index on (relid, attnum) using SPI.
 */
static void
create_index_for_candidate(Oid relid, int16 attnum)
{
	StringInfoData cmd;
	char	   *tblname;
	char	   *colname;
	int			ret;

	tblname = get_table_name(relid);
	colname = get_column_name(relid, attnum);

	if (tblname == NULL || colname == NULL)
		return;

	initStringInfo(&cmd);
	appendStringInfo(&cmd,
					 "CREATE INDEX IF NOT EXISTS autoindex_%s_%s "
					 "ON %s (%s)",
					 tblname, colname,
					 quote_identifier(tblname),
					 quote_identifier(colname));

	ereport(LOG,
			(errmsg("autoindex: creating index on %s(%s)",
					tblname, colname)));

	ret = SPI_execute(cmd.data, false, 0);
	if (ret != SPI_OK_UTILITY)
		ereport(WARNING,
				(errmsg("autoindex: failed to create index on %s(%s): SPI returned %d",
						tblname, colname, ret)));
	else
		ereport(LOG,
				(errmsg("autoindex: successfully created index on %s(%s)",
						tblname, colname)));

	pfree(cmd.data);
}

/* ----------------------------------------------------------------
 * Main advisor entry point
 * ----------------------------------------------------------------
 */
void
autoindex_run_advisor(void)
{
	IndexCandidate candidates[ADVISOR_HASH_SIZE];
	int			n_candidates = 0;
	int			i;

	/* reset aggregation */
	advisor_hash_reset();

	/* drain ring buffer into aggregation hash */
	drain_ring_buffer();

	/* if nothing was captured, skip */
	{
		bool		any_used = false;
		int			total_entries = 0;

		for (i = 0; i < ADVISOR_HASH_SIZE; i++)
		{
			if (advisor_hash_used[i])
			{
				any_used = true;
				total_entries++;
			}
		}

		if (AutoIndexShmem)
		{
			uint64		written = pg_atomic_read_u64(&AutoIndexShmem->total_written);
			uint64		dropped = pg_atomic_read_u64(&AutoIndexShmem->total_dropped);

			ereport(DEBUG1,
					(errmsg("autoindex advisor: ring buffer stats: written=%llu dropped=%llu, aggregated %d unique column entries",
							(unsigned long long) written,
							(unsigned long long) dropped,
							total_entries)));
		}

		if (!any_used)
			return;
	}

	/* connect to SPI */
	if (SPI_connect() != SPI_OK_CONNECT)
	{
		ereport(WARNING, (errmsg("autoindex advisor: SPI_connect failed")));
		return;
	}

	/* build candidate list from aggregation hash (predicate columns only) */
	for (i = 0; i < ADVISOR_HASH_SIZE; i++)
	{
		ColStatsEntry *cs;
		double		write_pen;
		double		storage;
		double		score;

		if (!advisor_hash_used[i])
			continue;

		cs = &advisor_hash[i];

		/* only score predicate and join columns for index creation */
		if (cs->key.usage_type != USAGE_PREDICATE &&
			cs->key.usage_type != USAGE_JOIN)
			continue;

		/* skip if below minimum frequency */
		if (cs->exec_count < autoindex_min_exec_freq)
			continue;

		/* skip invalid attnums */
		if (cs->key.attnum <= 0)
			continue;

		/* compute score */
		write_pen = estimate_write_penalty(cs->key.relid);
		storage = estimate_storage(cs->key.relid);

		/*
		 * cost_reduction_estimate: use average plan cost as a proxy.
		 * Real implementation would call cost_index() with a hypothetical
		 * IndexOptInfo -- we simplify for the MVP.
		 */
		{
			double		avg_cost = cs->total_plan_cost / (double) cs->exec_count;

			score = ((double) cs->exec_count * avg_cost) /
				(write_pen * (storage / 8192.0));
		}

		ereport(DEBUG1,
				(errmsg("autoindex advisor: candidate relid=%u attnum=%d exec_count=%lld avg_cost=%.2f write_pen=%.2f storage=%.2f score=%.2f (min=%.2f)",
						cs->key.relid, cs->key.attnum,
						(long long) cs->exec_count,
						cs->total_plan_cost / (double) cs->exec_count,
						write_pen, storage, score,
						autoindex_min_score)));

		if (score >= autoindex_min_score)
		{
			candidates[n_candidates].relid = cs->key.relid;
			candidates[n_candidates].attnum = cs->key.attnum;
			candidates[n_candidates].exec_freq = cs->exec_count;
			candidates[n_candidates].avg_cost = cs->total_plan_cost / cs->exec_count;
			candidates[n_candidates].score = score;
			n_candidates++;
		}
	}

	/* sort candidates by score descending (simple bubble sort) */
	for (i = 0; i < n_candidates - 1; i++)
	{
		int			j;

		for (j = i + 1; j < n_candidates; j++)
		{
			if (candidates[j].score > candidates[i].score)
			{
				IndexCandidate tmp = candidates[i];

				candidates[i] = candidates[j];
				candidates[j] = tmp;
			}
		}
	}

	/* create indexes for top candidates */
	for (i = 0; i < n_candidates; i++)
	{
		IndexCandidate *c = &candidates[i];

		/* check per-table cap */
		if (count_auto_indexes(c->relid) >= autoindex_max_indexes_per_table)
		{
			ereport(DEBUG1,
					(errmsg("autoindex: skipping index on relid=%u attnum=%d -- per-table cap reached",
							c->relid, c->attnum)));
			continue;
		}

		/* check if index already exists */
		if (index_already_exists(c->relid, c->attnum))
		{
			ereport(DEBUG1,
					(errmsg("autoindex: skipping index on relid=%u attnum=%d -- already exists",
							c->relid, c->attnum)));
			continue;
		}

		/* create the index */
		create_index_for_candidate(c->relid, c->attnum);
	}

	SPI_finish();
}
