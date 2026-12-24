# s1ql_command_position

A command of a SentinelOne hunt stands where SentinelOne refuses it.

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

`join` and `union` read their rows from the queries in their parentheses, so each is the first command of its query, with no filter before it. `transpose` and `compare` reshape the final table, so each is the last command, and a `limit` or a `nolimit` goes before it. The rule holds in each query of its own: a branch of a `join` or a `union` may start with a `union`.

## Example

```s1ql
event.type = 'Login'
| union (event.type = 'Logout'), (event.type = 'DNS Resolved')
```

## How to fix

Start with the command (`| union (event.type = 'Login'), (event.type = 'Logout')`), or end with it.
