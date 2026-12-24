# datadog_range

A Datadog range is malformed (a missing bound, a lower-case `to`), has an open bound (`*`) in a Logs Search, or mixes an inclusive and an exclusive bound.

Severity: error (a malformed range, an open bound in profile `search`); warning (mixed bounds). Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

A range is `[low TO high]` (inclusive) or `{low TO high}` (exclusive), with `TO` in upper case. A range that is never closed, or has no `TO`, is an error. `*` for an open end is taken by a detection rule but refused by Logs Search (`Found incomplete range query`, probes `range_open_upper` and `range_open_lower`, #3418), so it is an error in a `.datadog` file, a hunt and `opentide query` (profile `search`) only. `[1 TO 5}`, which mixes the two brackets, is a warning: Datadog does not document it.

## Example

```datadog
@http.status_code:[400 to 499]
@http.status_code:[400 TO 499}
@network.destination.port:[443 TO *]
```

## How to fix

Write `TO` in upper case and the same bracket on both ends: `@http.status_code:[400 TO 499]`. For an open end, write a comparison: `@network.destination.port:>=443` (`>443` for `{443 TO *}`, `<=5` for `[* TO 5]`).
