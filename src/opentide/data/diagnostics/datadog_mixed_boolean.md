# datadog_mixed_boolean

A Datadog search puts OR beside an AND, written or implied, without parentheses: AND binds tighter, so the AND group is one operand of the OR.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

In Datadog's search syntax, a space between two clauses is AND, and AND binds tighter than OR, in detection rules and in Logs Search alike (probes `or_then_and` and `implicit_and_then_or`, #1918). `service:x status:error OR warning` reads as `(service:x status:error) OR warning`: any log containing the word `warning` matches. The same holds inside a value group: `@SourceFileName:(*.exe OR *.rar *.7z)` asks for a name ending in both `.rar` and `.7z`, so `a.rar` is not matched. The query does what Datadog says it does, rarely what it seems to: a warning.

## Example

```datadog
service:azure-service-bus status:error OR warning
```

## How to fix

Add parentheses to say which you mean: `service:azure-service-bus status:(error OR warning)`.
