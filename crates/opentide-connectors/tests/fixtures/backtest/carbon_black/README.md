# Carbon Black Cloud backtest fixtures

**Every fixture here is synthetic.** No recorded answer of a Carbon Black Cloud
tenant exists for the backtester yet: each file is the shape the process search
is documented to answer (and the connector's own tests serve), written by hand.
Each one carries `"synthetic": true` in its header and its `answer` is what the
stand-in tenant serves (`tests/backtest_carbon_black.rs`). Until a recorded
answer replaces them the platform's `backtest` capability stays `no` (issue 18),
as drift's read-backs stayed "not yet qualified".

| File | What the stand-in answers |
|------|---------------------------|
| `started.json` | a started search (`job_id`) |
| `running.json` | a poll of a search that is not complete (`completed` below `contacted`) |
| `empty.json` | a complete search that found nothing |
| `rows.json` | the full results of a search: four documents, two of one `process_guid`, one with multi-byte text, one with a `null` group |
| `no_time.json` | a document with no `device_timestamp` |
| `capped.json` | a complete search that matched more (`num_found` 12000) than it holds (`num_available` 10000) |
| `source_count.json` | a complete search for a source count: `num_found` is the count |
| `no_data.json` | the poll of an empty window: nothing contacted or completed, and the vendor's "No data available" message |
| `no_found.json` | a complete search that names no `num_found` |

Not fixtures, built in the tests: the pages of 499, 500 and 501 and of 9,999,
10,000 and 10,001 documents, and the failures (`401`, `403`, `404`, `429`, `502`,
`503`, `504`, a request that times out, a search that outlives its time).
**Unverified:** the field a row's time is read from (`device_timestamp`), the
sort's field names and shape (`device_timestamp`, `process_guid`), that
`contacted` and `completed` say when a search is done (an empty window is taken
to answer `contacted: 0` and the "No data available" message), the meaning
of `num_found` against `num_available`, and the permission the API key needs.
