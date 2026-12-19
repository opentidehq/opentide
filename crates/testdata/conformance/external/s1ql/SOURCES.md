# S1QL — SentinelOne's detection-as-code (MIT)

Licence text: [`LICENSE.MIT-SentinelOne-detection-as-code.txt`](LICENSE.MIT-SentinelOne-detection-as-code.txt)
(Copyright (c) 2026 SentinelOne), the repository's `LICENSE` unmodified. The bodies are from
[Sentinel-One/detection-as-code](https://github.com/Sentinel-One/detection-as-code) at commit
`f5b1adeae44be4a78df58b80a00641ca8b963ed1`.

Each `<name>.s1ql` is the body of one STAR rule, unmodified: the YAML string as the rule holds it
(the quoting of the YAML scalar is removed, nothing else), followed by one newline. They are the
`s1ql` member of each `detections/**/*.yaml.example` whose `queryType` is `events`, and each
`correlationParams.subQueries[].subQuery` of those whose `queryType` is `correlation`, which is every
STAR body the repository publishes. The `scheduled` rules (`detections/scheduled/`,
`detections/hidden-logic/`) hold PowerQuery, not a filter expression, and are not vendored.

Each `<name>.broken.s1ql` is a modified copy of its body with one injected fault; the bodies are
unchanged, the twins are ours. [`FAULTS.toml`](FAULTS.toml) records each twin's fault and the code the engine must report
for it (codes of `specs/languages/s1ql-1.0.md`). The faults vary on purpose: an unclosed string, an
unparenthesised negation, a backtick-quoted name, a 1.0 operator (`ContainsCIS`), a pipe,
`field != *`, `field = null`, a shortcut field (`#name`), a dangling `AND`, `=:anycase`, an unknown
function and an indexed array.

`scripts/engine/sync_s1ql_corpus.py --dac <checkout>` writes all of it (`--check` compares).

12 bodies, 12 twins:

| Body | Rule file | Member | `queryType` | `queryLang` | Fault of the `.broken.` twin | Code |
|---|---|---|---|---|---|---|
| `endpoint-recovery-tampering-subquery-1.s1ql` | [`detections/correlation/endpoint-recovery-tampering.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/correlation/endpoint-recovery-tampering.yaml.example) | `correlationParams.subQueries[0].subQuery` | `correlation` | `2.0` | unclosed-string | `s1ql_parse_error` |
| `endpoint-recovery-tampering-subquery-2.s1ql` | [`detections/correlation/endpoint-recovery-tampering.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/correlation/endpoint-recovery-tampering.yaml.example) | `correlationParams.subQueries[1].subQuery` | `correlation` | `2.0` | unparenthesised-negation | `s1ql_unparenthesised_negation` |
| `endpoint-recovery-tampering-subquery-3.s1ql` | [`detections/correlation/endpoint-recovery-tampering.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/correlation/endpoint-recovery-tampering.yaml.example) | `correlationParams.subQueries[2].subQuery` | `correlation` | `2.0` | backtick | `s1ql_backtick` |
| `full-example-correlation-rule-subquery-1.s1ql` | [`detections/correlation/full-example-correlation-rule.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/correlation/full-example-correlation-rule.yaml.example) | `correlationParams.subQueries[0].subQuery` | `correlation` | `2.0` | legacy-operator | `s1ql_legacy_operator` |
| `full-example-correlation-rule-subquery-2.s1ql` | [`detections/correlation/full-example-correlation-rule.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/correlation/full-example-correlation-rule.yaml.example) | `correlationParams.subQueries[1].subQuery` | `correlation` | `2.0` | pipe | `s1ql_pipe_in_rule` |
| `ip-smb-sweep-then-rdp-subquery-1.s1ql` | [`detections/correlation/ip-smb-sweep-then-rdp.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/correlation/ip-smb-sweep-then-rdp.yaml.example) | `correlationParams.subQueries[0].subQuery` | `correlation` | `2.0` | not-star | `s1ql_not_star` |
| `ip-smb-sweep-then-rdp-subquery-2.s1ql` | [`detections/correlation/ip-smb-sweep-then-rdp.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/correlation/ip-smb-sweep-then-rdp.yaml.example) | `correlationParams.subQueries[1].subQuery` | `correlation` | `2.0` | null-comparison | `s1ql_null_comparison` |
| `full-example-events-rule.s1ql` | [`detections/events/full-example-events-rule.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/events/full-example-events-rule.yaml.example) | `s1ql` | `events` | `2.0` | shortcut-field | `s1ql_shortcut_field` |
| `temporary-outbound-rdp-watch.s1ql` | [`detections/events/temporary-outbound-rdp-watch.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/events/temporary-outbound-rdp-watch.yaml.example) | `s1ql` | `events` | not set | dangling-and | `s1ql_parse_error` |
| `adopted-legacy-rule.s1ql` | [`detections/imported/adopted-legacy-rule.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/imported/adopted-legacy-rule.yaml.example) | `s1ql` | `events` | `2.0` | anycase-equals | `s1ql_anycase_eq` |
| `rule1.s1ql` | [`detections/shared/rule1.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/shared/rule1.yaml.example) | `s1ql` | `events` | not set | unknown-function | `s1ql_unknown_function` |
| `rule2.s1ql` | [`detections/shared/rule2.yaml.example`](https://github.com/Sentinel-One/detection-as-code/blob/f5b1adeae44be4a78df58b80a00641ca8b963ed1/detections/shared/rule2.yaml.example) | `s1ql` | `events` | not set | indexed-array | `s1ql_indexed_array` |

Three events rules set no `queryLang`. SentinelOne stores an omitted `queryLang` as `1.0`, so as
deployed those rules would run as S1QL 1.0; their bodies are written in 2.0 syntax and are held to the
2.0 grammar here, which is the language opentide always deploys (`queryLang: "2.0"`).

The bodies use two fields the PowerQuery references do not list (`event.network.connection.direction`,
`event.network.port`): an unknown field is never a finding.
