# SentinelOne backtest fixtures

**Every fixture here is synthetic.** No recorded answer of Deep Visibility's
PowerQuery exists for the backtester yet, and the rule behaviour behind it is
from third-party documentation (RFC 0023 A.7): each file is the shape the API
is documented to answer, written by hand. Each one carries `"synthetic": true`
in its header and its `answer` is what the stand-in tenant serves
(`tests/backtest_sentinel_one.rs`). Until a recorded answer replaces them the
platform's `backtest` capability stays `no` (issue 18), as drift's read-backs
stayed "not yet qualified".

A start (`POST`) and a poll (`GET`) answer the same shape, so a fixture is
served to either.

| File | What the stand-in answers |
|------|---------------------------|
| `rows.json` | a finished job of three rows: the time as epoch milliseconds, multi-byte text, a `null`, and the time as ISO 8601 |
| `running.json` | a job still `RUNNING`, with its `queryId` |
| `running_without_id.json` | a `RUNNING` job that names no `queryId` |
| `empty.json` | a finished job of no rows |
| `cancelled.json` | a `CANCELLED` job with two rows: partial |
| `timed_out.json` | a `TIMED_OUT` job: truncated |
| `failed.json` | a `FAILED_CLIENT` job whose `responseError` quotes the token and the query |
| `match_count.json` | two rows and `matchCount` 5: a cap the console applied |
| `match_count_equal.json` | two rows and `matchCount` 2: no cap |
| `boundary.json` | rows 1 ms before the window, at its start, 1 ms before its end and at its end |
| `at_next_chunk.json` | one row exactly at the end of the first chunk |
| `no_time.json` | a row whose time cannot be read |
| `bad_row.json` | a row that is not a list of cells |
| `no_data.json` | an answer with no `data` |
| `count.json` | one `opentide_count` |
| `count_grouped.json` | a `count` per `event.type` |
| `count_both.json` | `count` and `opentide_count`: ours wins |
| `count_other.json` | two columns, neither a count |
| `count_text.json` | a count that is text |
| `throttled.json` | the body of a `429`, quoting the token |

Not fixtures, built in the tests: the answers of 19,999, 20,000 and 20,001 rows,
and the failures (`401`, `403`, `400`, `404`, `429`, `500`, `503`, `504`, a request
that times out, a non-JSON `200`).

**Unverified** against a recorded answer: the 20,000-row cap, the `matchCount`
member, `event.time` as the column of the event's time (epoch milliseconds or
ISO 8601), the statuses `FINISHED`, `CANCELLED`, `TIMED_OUT`, `FAILED` and
`FAILED_CLIENT`, that a window's dates are inclusive, and every limit of the
pace (no limit was found).
