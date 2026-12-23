# s1ql_first_last_without_sort

A `group` of a SentinelOne hunt uses `first()` or `last()` with no `sort` before it, which SentinelOne refuses (`requires a previous sort command`).

Severity: error. Reported by the analysis engine on a SentinelOne hunt (`response.procedure.searches[].query` with `system: sentinel_one`), which is S1QL 2.0's `search` profile, a PowerQuery pipeline, in `opentide validate` and the editor.

The rows of a hunt have no order until a `sort` gives them one, so there is no first or last row to take.

## Example

```text
event.type = 'Login'
| group latest = last(src.process.user) by endpoint.name
```

## How to fix

Sort first (`| sort event.time` before the `group`), or ask for the value at an extreme: `max_by(src.process.user, event.time)`.
