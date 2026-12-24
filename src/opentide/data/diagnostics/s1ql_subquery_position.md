# s1ql_subquery_position

A membership subquery (`field in (filter | ...)`) of a SentinelOne hunt stands after a `group`, a `sort` or a `limit`, which SentinelOne refuses (HTTP 400 `subqueries can't be used after group, sort, or limit`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

The stages counted are those of the pipeline the subquery stands in: a `group` inside the parentheses is right.

## Example

```s1ql
event.type = 'Login'
| group logins = count() by src.process.user
| filter src.process.user in (event.type = 'Logout' | columns src.process.user)
```

## How to fix

Filter with the subquery first, then group.
