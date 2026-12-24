# datadog_symbol_operator

`&&`, `||` or `!` stands as a Datadog search operator: Datadog reads them as AND, OR and NOT, but its docs list them as characters to escape; write AND, OR or NOT.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Between clauses, Datadog reads `&&` as AND, `||` as OR and `!` (touching what it negates) as NOT, in rules and in Logs Search alike (#1918), but its documentation lists them among the characters to escape, not the operators. Touching a term they are not what they look like: `a&&b` is AND between free-text words, but `@pa:y&&x` matches only the value `y&&x`, and `a||b` does not match `a` (probes `symbol_and_glued_free_text`, `symbol_and_glued_value`, `symbol_or_glued_free_text`). Where such an operator leaves the next field clause's colon in a value (`@pa:y&&@pb:y`), Datadog refuses the query: that is `datadog_unescaped_colon`. A space after `!` is a syntax error (`datadog_parse_error`).

## Example

```datadog
source:okta && @evt.outcome:FAILURE
!@evt.name:ConsoleLogin
@pa:y&&x
```

## How to fix

Write the operator: `source:okta AND @evt.outcome:FAILURE`, `NOT @evt.name:ConsoleLogin` or `-@evt.name:ConsoleLogin`. To search for the characters, escape them: `@pa:y\&\&x`.
