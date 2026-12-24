# s1ql_ambiguous_hyphen

A hyphen without spaces in a SentinelOne hunt joins names of which the query already uses one (`total-errors` after `total`), so SentinelOne cannot tell a name from a subtraction and refuses it (HTTP 400 `Identifier is ambiguous`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

A hyphen is a character of a name in S1QL (`user-agent`). Reported in `let`, `group` and `columns`, when the first or the second part of the name is one that the same pipeline read or defined before. A catalogued field, or a name the pipeline defined whole, is not reported.

## Example

```s1ql
event.type = 'Login'
| group total = count(), errors = count(event.login.loginIsSuccessful = false) by src.process.user
| let ok = total-errors
```

## How to fix

Put spaces around the minus: `| let ok = total - errors`.
