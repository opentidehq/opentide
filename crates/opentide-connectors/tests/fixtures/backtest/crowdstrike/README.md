# CrowdStrike backtest fixtures

**Every fixture here is synthetic.** No recorded answer of a Next-Gen SIEM
tenant exists for the backtester yet: each file is the shape the query job API
is documented to answer (and the stand-in `tests/cassettes/crowdstrike/query.json`
serves), written by hand. Each one carries `"synthetic": true` in its header and
its `answer` is what the stand-in tenant serves (`tests/backtest_crowdstrike.rs`).
Until a recorded answer replaces them the platform's `backtest` capability stays
`no` (issue 18), as drift's read-backs stayed "not yet qualified".

| File | What the stand-in answers |
|------|---------------------------|
| `start.json` | a started job (`id`) |
| `running.json` | a poll of a job that is not done |
| `rows.json` | a done job of three events: a millisecond time as a number and as a string, multi-byte text, a missing field and a `null` |
| `bins.json` | a done `bucket()` of four bins, counts and starts as numbers and as strings |
| `empty.json` | a done job with no events |
| `cancelled.json` | a job the tenant cancelled, two events kept |
| `messages.json` | a done job with a message in `messages` (whose words say timeout and exceeded: they are never read) |
| `source_count.json` | the `_count` of a source |
| `source_count_grouped.json` | a `_count` per group, an integer group column beside it |
| `source_count_missing.json` | a count answer with no `_count` |
| `oldest.json` | the oldest ingestion time of the repository |
| `oldest_null.json`, `oldest_unreadable.json` | no oldest, and one that is not a time |
| `no_time.json`, `no_count.json` | an event without `@timestamp`, a bin without `opentide_count` |
| `no_job.json` | a start that names no job |

Not fixtures, built in the tests: the answers of 499,999, 500,000 and 500,001
events and of two chunks, and the failures (`401`, `403`, `429`, `502`, `503`,
`504`, a request that times out, a job that outlives its time). The meaning of
`cancelled` and `messages` (a partial job) and of `done` is the documented one;
the way the tenant reports a failed job, and whether starting a job needs the
write scope, are **unverified**.

`rows.json` carries `metaData.timeMillis`, the time the job ran; the others carry
none, so their run time is unknown.
