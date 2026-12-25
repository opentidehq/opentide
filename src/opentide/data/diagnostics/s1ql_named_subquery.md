# s1ql_named_subquery

A `let`, a `columns` or a `group` of a SentinelOne hunt gives a name to a query in parentheses, which SentinelOne does not support.

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

A query in parentheses stands on the right of `in` (`src.process.user in (event.type = 'Login' | columns src.process.user)`), and as a branch of `join` and `union`. It is not a value.

## Example

```s1ql
event.type = 'Login'
| let admins = (event.type = 'Group Creation' | columns src.process.user)
```

## How to fix

Put the query where it is used, on the right of `in`, or join the two with `join`.
