# s1ql_duplicate_let

A `let` of a SentinelOne hunt defines a name that a `let` of the same pipeline has already defined, which SentinelOne refuses (HTTP 400 `duplicate definition of field`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

A name is defined once in a pipeline, in one `let` stage or in two. The queries in parentheses of a `join`, a `union` or an `in` are pipelines of their own, and may use the name again.

## Example

```text
event.type = 'Login'
| let score = 1
| let score = score + 1
```

## How to fix

Give the second value a name of its own: `| let total_score = score + 1`.
