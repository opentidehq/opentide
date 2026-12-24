# datadog_or_free_text

A bare word follows `OR` right after a field clause (`@a:x OR y`): it is searched as free text, not as a value of the field; write `@a:(x OR y)`.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

OR does not carry a field over to the next word: `@evt.name:StopLogging OR DeleteTrail` is `@evt.name:StopLogging` or any log whose text holds `DeleteTrail`, so an event with `evt.name: DeleteTrail` is not matched (probe `value_or_full_text`, #1918). The engine reports the first bare word (no field, wildcard or quotes) that follows `OR` right after a field clause whose value is a term or a phrase.

## Example

```datadog
@evt.name:StopLogging OR DeleteTrail
```

## How to fix

Put the values in a value group: `@evt.name:(StopLogging OR DeleteTrail)`, or repeat the field: `@evt.name:StopLogging OR @evt.name:DeleteTrail`.
