# datadog_unescaped_colon

A Datadog search value holds an unescaped `:`, which Datadog refuses: only a field's `:` stands unescaped; escape it (`\:`).

Severity: error. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

A field is everything before the first unescaped colon. A second one in a value is a syntax error on both Datadog APIs: a detection rule answers 400 (`mismatched input ':'`) and Logs Search refuses the query (probes `colon_in_value` and `colon_twice`, #3412). In a value group, `key:value` names another field, which Datadog refuses (`illegal field re-specification`, probe `group_field_respecification`) for every field but `tags`: `tags:(env:prod)` searches the tag `env:prod` (probe `tags_group_colon`). When `&&` or `||` touches the terms around it (`@pa:y&&@pb:y`), the next field clause's colon lands in the value: the message then says to put spaces around the operator.

## Example

```datadog
@usr.id:system:serviceaccount:x
@a:(b:c)
@pa:y&&@pb:y
```

## How to fix

Escape the colons: `@usr.id:system\:serviceaccount\:x`, `@a:(b\:c)`. Put spaces around an operator: `@pa:y && @pb:y`, or better `@pa:y AND @pb:y`.
