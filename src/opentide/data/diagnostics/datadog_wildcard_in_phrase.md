# datadog_wildcard_in_phrase

A `*` or `?` touches a word inside a quoted phrase, where it is a literal character, not a wildcard: the phrase never matches what it seems to.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Wildcards work in terms only. Inside quotes, `"*mimikatz*"` matches only text holding the asterisks themselves, so in a detection rule it never matches a command line that merely contains `mimikatz` (probes `phrase_wrapped_in_stars` and `wildcard_in_phrase`, #1918). Datadog takes the query, so this is a warning.

## Example

```datadog
"*mimikatz*"
```

## How to fix

Take the wildcard out of the quotes, escaping any space: `*mimikatz*`, `*my\ test*`.
