# s1ql_nolimit_subquery

A SentinelOne hunt has a `nolimit` and a membership subquery (`field in (filter | ...)`), which SentinelOne refuses together.

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

It is one finding for the whole query, wherever the two stand, on the first `nolimit`.

## Example

```s1ql
src.process.user in (event.type = 'Login' | columns src.process.user)
| nolimit
| columns src.process.user
```

## How to fix

Drop `nolimit` (a `limit` sets the number of rows), or write the values in place of the subquery.
