# Google SecOps backtest fixtures

**Every fixture here is synthetic.** No recorded answer of a Google SecOps
instance exists for the backtester yet: each file is the shape the test rule
(`v1alpha legacy:legacyRunTestRule`, a streamed array of messages) and `udmSearch`
are documented to answer, written by hand. Each carries a `synthetic` header,
the `status` the stand-in tenant answers with and the `body` it serves
(`tests/backtest_google_secops.rs`). Until a recorded answer replaces them the
platform's `backtest` capability stays `no` (issue 18), as drift's read-backs
stayed "not yet qualified". The field names (`detectionTime`, `timeWindow`,
`progressPercent`, `tooManyDetections`, `warnings`, `error.code`) are
**unverified** against a recording.

| File | What the stand-in answers |
|------|---------------------------|
| `test_rule_two` | two detections, 100 percent |
| `test_rule_streamed` | three messages: detections in two, progress 30, 60, 100; a blank warning |
| `test_rule_empty` | 100 percent, no detections |
| `test_rule_time_window` | a detection with only a `timeWindow` |
| `test_rule_no_time` | a detection with no time at all |
| `test_rule_same_id` | one `id` twice, and two detections with none |
| `test_rule_too_many` | `tooManyDetections` at 40 percent |
| `test_rule_cut` | a stream that stopped at 60 percent |
| `test_rule_no_progress` | a detection and no `progressPercent` |
| `test_rule_warning_no_data` | 100 percent, no detections, a warning that the source has no data |
| `test_rule_error_late` | a detection, then an `UNAVAILABLE` error message |
| `test_rule_error_invalid` | `INVALID_ARGUMENT` whose message says timeout and permission denied |
| `test_rule_error_unauthenticated` | `UNAUTHENTICATED` (code 16) |
| `test_rule_error_by_name` | `PERMISSION_DENIED` as a name, no number |
| `test_rule_error_first` | `RESOURCE_EXHAUSTED`, then a complete detection |
| `test_rule_error_not_text` | an error whose code is not a status |
| `test_rule_object` | one message that is not in an array |
| `test_rule_not_json_shape` | a string |
| `search_events` | three events |
| `search_more` | one event and `moreDataAvailable` |
| `search_empty` | `{}` |
| `search_empty_events` | an empty `events` |
| `search_not_object` | an array |

Not fixtures, built in the tests: the answers of 10,000 and 10,001 detections,
the chunk-edge answers, and the failures (`400`, `401`, `403`, `429`, `503`,
`504`, a request that times out, a refused token, an unset credential).
