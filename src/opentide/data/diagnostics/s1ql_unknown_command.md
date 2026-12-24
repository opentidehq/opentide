# s1ql_unknown_command

A stage of a SentinelOne hunt starts with a word that is no PowerQuery command, so SentinelOne refuses the query (HTTP 400 `Unknown command`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

The commands are those SentinelOne's PowerQuery reference documents: `filter`, `columns`, `let`, `group`, `sort`, `limit`, `nolimit`, `parse`, `lookup`, `dataset`, `savelookup`, `datasource`, `join`, `union`, `transpose`, `compare` and `top`, in any case. A near miss of one of them has it suggested, and `head` and `take`, other languages' names for it, have `limit`. What follows an unknown command, up to the next `|`, is not checked.

## Example

```s1ql
event.type = 'Login'
| head 10
```

## How to fix

Use the command SentinelOne documents: `| limit 10`.
