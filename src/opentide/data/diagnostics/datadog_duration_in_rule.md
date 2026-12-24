# datadog_duration_in_rule

A detection rule's comparison carries a duration unit (`@duration:>1s`): a rule never matches it; write the number in the attribute's own unit.

Severity: warning. Reported by the analysis engine on a `datadog` block's queries (profile `rule`), in `opentide validate` and the editor; a `.datadog` file or a `system: datadog` hunt (profile `search`, Logs Search) does not report it.

The Log Explorer converts a duration unit (`ns`, `us`, `ms`, `s`, `m`, `h`, `d`, `w` and their spellings) to the attribute's own unit, so `@duration:>1s` finds the logs that took over a second there. A detection rule does not: Datadog takes the rule, but neither the comparison nor a range with units ever matches (probes `duration_unit_s`, `duration_unit_ms` and `range_duration_units`, #1918), while `@duration:>1000000000` does.

## Example

```datadog
@duration:>1s
@http.elapsed:[100ms TO 2s]
```

## How to fix

Write the number in the attribute's unit. Datadog's standard `@duration` is in nanoseconds: `@duration:>1000000000` for one second.
