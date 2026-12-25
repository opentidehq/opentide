# Splunk backtest fixtures

**Every fixture here is synthetic.** No recorded answer of a Splunk tenant
exists for the backtester yet: each file is the shape the search jobs endpoints
are documented to answer, written by hand. Each one carries `"synthetic": true`
in its header and its `answer` is what the stand-in tenant serves
(`tests/backtest_splunk.rs`). Until a recorded answer replaces them the
platform's `backtest` capability stays `no` (issue 18), as drift's read-backs
stayed "not yet qualified".

A job is three answers: its creation (`job_created`), its entry (`job_*`, read
by field name: `isDone`, `isFailed`, `isFinalized`, `dispatchState`,
`resultCount`, `messages[].type`) and a page of its results (the rest).

| File | What the stand-in answers |
|------|---------------------------|
| `job_created.json` | `{"sid": ...}` of `POST search/jobs` |
| `job_done.json` | a finished job of three results with only an `INFO` message |
| `job_running.json` | a job still running (`RUNNING`, not done) |
| `job_finalized.json` | a job the server finalized (`isFinalized`): its results are a lower bound |
| `job_warned.json` | a finished job with a `WARN` message (an array of `{type, text}`) |
| `job_warned_by_level.json` | the same warning, as a `messages` object keyed by level |
| `job_failed.json` | a failed job (`FAILED`) whose message quotes a secret and the search |
| `job_cancelled.json` | a job someone cancelled (`USER_CANCEL`) |
| `job_empty.json` | a finished job with no result |
| `rows.json` | three rows, the second with multi-byte text and no `src_ip` |
| `rows_warned.json` | a page whose `messages` carry a `WARN` |
| `no_time.json` | rows whose time is missing, or not an epoch |
| `bins.json` | four bins of two groups, one with the `fillnull` marker for a missing group |
| `bin_without_count.json` | a bin with no count |
| `source_count.json` | the count of the sources (`stats count`) |
| `sources_counted.json` | one `opentide_count` per source, the source's name beside it |
| `source_count_grouped.json` | a count per `EventCode`: an integer group column beside `count` |
| `source_count_unreadable.json` | a row with no count field |
| `empty.json` | a page with no row |
| `indexes.json` | `| rest /services/data/indexes`: `main` on two servers (two retentions), a disabled index and an internal one |
| `indexes_partial.json` | the same search with a `WARN` (a peer did not answer) |
| `indexes_unbounded.json` | an index with a period, one with `0` and one with `-1` (no stated period) |
| `indexes_all_unbounded.json` | the only index has no stated period |
| `indexes_unreadable.json` | an index whose `frozenTimePeriodInSecs` is not a number |

Not fixtures, built in the tests: the pages of 25,000, 499,999, 500,000, 500,001, 700,000 and 2 x
300,000 rows, and the failures (`401`, `403`, `429`, `503`, `504`, a request that
times out). The shapes are the documented ones, not recorded: **unverified**,
in particular `isFinalized` after `max_time`, the type codes of `messages`, and
that a tenant's `maxresultrows` can cap `max_count`.

`job_done.json` carries the job's `runDuration` (seconds) as a number and
`job_empty.json` as a text; the other jobs carry none, so their run time is
unknown.
