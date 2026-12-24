# s1ql_columns_star

A SentinelOne hunt asks for every column with `columns *`, which SentinelOne refuses (HTTP 400).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

`columns` takes the fields to show, by name; there is no wildcard.

## Example

```s1ql
event.type = 'Login'
| columns *
```

## How to fix

Name the fields: `| columns event.time, src.process.user`.
