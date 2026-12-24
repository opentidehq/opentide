# datadog_comparison_without_colon

A Datadog comparison is written without its colon (`@port>400`): Datadog accepts it but never matches it; write `@port:>400`.

Severity: error. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

A comparison goes right after the field's colon. Without it Datadog takes the query, in a rule and in Logs Search, but no event matches it: a rule with `@port>400`, or `port>400`, never fires on `port: 443` (probes `comparison_no_colon` and `comparison_no_colon_tag`, #3411). The engine reports it as an error on purpose, since such a rule never fires. The engine reports a word followed by one comparison and a value that starts with `@` or is a number.

## Example

```datadog
@scamalytics.risk_score>50
```

## How to fix

Put the colon between the field and the comparison: `@scamalytics.risk_score:>50`.
