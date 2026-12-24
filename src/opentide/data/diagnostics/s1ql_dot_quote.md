# s1ql_dot_quote

A `columns`, `group` or `let` of a SentinelOne hunt names a field with a quoted key after a dot (`unmapped."user id"`), which SentinelOne refuses there (HTTP 400).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

The form is not reported in the other stages, where no refusal of it is known.

## Example

```s1ql
event.type = 'Login'
| columns unmapped."user id"
```

## How to fix

Write the flattened name, with a backslash before a character that ends a name: `| columns unmapped.user\ id`.
