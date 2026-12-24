# s1ql_sort_direction

A key of `sort` in a SentinelOne hunt is followed by `asc` or `desc`, which SentinelOne refuses (HTTP 400).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

PowerQuery writes the direction before the key: `-` sorts downwards, and nothing (or `+`) upwards.

## Example

```s1ql
event.type = 'Login'
| group logins = count() by src.process.user
| sort logins desc
```

## How to fix

Write the sign before the key: `| sort -logins`.
