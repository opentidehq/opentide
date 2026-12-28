# Sentinel backtest fixtures

**Every fixture here is synthetic.** No recorded answer of a Log Analytics
workspace exists for the backtester yet: each file is the shape the query API
is documented to answer, written by hand. Each one carries `"synthetic": true`
in its header and its `answer` is what the stand-in tenant serves
(`tests/backtest_sentinel.rs`). Until a recorded answer replaces them the
platform's `backtest` capability stays `no` (issue 18), as drift's read-backs
stayed "not yet qualified".

| File | What the stand-in answers |
|------|---------------------------|
| `rows.json` | three rows of a row query, the second with multi-byte text and a `null` |
| `bins.json` | four bins of two groups |
| `source_count.json` | the count of one source |
| `sources_counted.json` | one count per source, the source's name beside it (`opentide_count`) |
| `source_count_grouped.json` | a count per `EventID`: an integer group column beside `count_` |
| `oldest.json` | the oldest record of the workspace |
| `empty.json` | a table with no rows |
| `partial.json` | a `LogsQueryPartialResult`: two rows kept and an `error` |
| `timeout.json` | a partial result whose `details[].code` is a timeout (`QueryExecutionTimeoutError`) |
| `response_size.json` | a partial result whose `details[].code` is `ResponseSizeError` |
| `partial_with_limit_words.json` | a partial result whose *messages* say timeout and exceeded but whose codes do not: partial, not truncated |
| `oldest_partial.json` | an `oldest` answer that is partial (a timeout code): retention cannot be said |
| `no_time.json` | a row whose time cannot be read |

Not fixtures, built in the tests: the answers of 499,999, 500,000 and 2 x 300,000
records, and the failures (`401`, `403`, `429`, `503`, `504`, a request that
times out). The error codes of a partial answer (`QueryExecutionTimeoutError`,
`ResponseSizeError`) are the documented shapes, not recorded: **unverified**.

Not covered: a `respond-async` poll. The backtester waits on the server
(`Prefer: wait=600`) and never polls, so no such answer exists.

`rows.json` and `bins.json` carry `statistics.query.executionTime` (seconds), as
Log Analytics documents its answer to `Prefer: include-statistics=true`; the
others carry none, so their run time is unknown.
