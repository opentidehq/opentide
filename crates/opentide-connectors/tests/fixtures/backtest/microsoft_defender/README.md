# Microsoft Defender backtest fixtures

**Every fixture here is synthetic.** No recorded answer of Graph's advanced
hunting exists for the backtester yet: each file is the shape the API is
documented to answer, written by hand. Each one carries `"synthetic": true` in
its header and its `answer` is what the stand-in tenant serves
(`tests/backtest_microsoft_defender.rs`). Until a recorded answer replaces them
the platform's `backtest` capability stays `no` (issue 18), as drift's
read-backs stayed "not yet qualified".

| File | What the stand-in answers |
|------|---------------------------|
| `rows.json` | three rows of a row query, the second with multi-byte text and a `null`, the third with fractional seconds |
| `rows_capitalised.json` | two rows with `Schema`, `Results`, `Name` written capitalised (Graph writes either case) |
| `rows_stats.json` | one row and `stats.executionTime` of 4 seconds (the query time the meter adds up) |
| `bins.json` | four bins of two groups |
| `empty.json` | a schema and no result |
| `source_count.json` | the count of the sources (`Count`, what `\| count` names it) |
| `source_count_grouped.json` | a count per `ActionType`: an integer group column beside `count_` |
| `partial.json` | a `200` with an `error` beside two rows: partial |
| `partial_timeout.json` | a partial answer whose `details[].code` is a timeout (`QueryExecutionTimeout`): partial and truncated |
| `partial_with_limit_words.json` | a partial answer whose *messages* say timeout and exceeded but whose codes do not: partial, not truncated |
| `timeout_error.json` | a `400` whose `innererror.code` is `Timeout`: the chunk was cut |
| `bad_request_with_limit_words.json` | a `400` whose message says timeout and quotes the query but whose code is `BadRequest`: a refusal, not a cut |
| `throttled.json` | the body of a `429` (`TooManyRequests`) |
| `no_time.json` | a row whose time cannot be read |
| `no_result.json` | a `200` that holds no schema and no results |

Not fixtures, built in the tests: the answers of 99,999, 100,000 and 2 x 60,000
records, and the failures (`401`, `403`, `429`, `503`, `504`, a request that times
out, a sign-in that is refused). The status each answer is served with is the
test's.

**Unverified** against a recorded answer: the timeout codes (`Timeout`,
`QueryExecutionTimeout`, ...), the way a quota refusal is worded (it is read by
status `429` only), that `stats.executionTime` is in seconds and that a `200` may
carry an `error` beside its results. The 45 calls a minute and 4 hours of query
time a day are Microsoft's API terms, unverified for Graph (RFC 0023 question
13).

Not covered: polling. Advanced hunting answers on the request that asks; the
backtester never polls, so no such answer exists.
