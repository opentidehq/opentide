# s1ql_presence_in_expression

A SentinelOne hunt uses `field = *` as a value: in `let`, in `columns`, or in the argument of an aggregate. SentinelOne refuses it there (HTTP 400 `Don't understand [*]`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

`= *` tests that a field is present in a filter: the start of a query and `| filter`. In a value the test is a comparison with `null`, which is the form a filter refuses (`s1ql_null_comparison`). The `where` of an aggregate's argument is not checked.

## Example

```s1ql
event.type = 'Login'
| group named = count(src.process.user = *) by endpoint.name
```

## How to fix

Compare with `null`: `count(src.process.user != null)` for presence, `== null` for absence.
