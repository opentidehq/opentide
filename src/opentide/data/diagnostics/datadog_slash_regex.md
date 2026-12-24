# datadog_slash_regex

A Datadog search value is written as a regular expression (`/ab+c/`): the search syntax has none, so it is searched as that literal text.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Datadog's search syntax has no regular expression: `/` is an ordinary character, so `@x:/ab+c/` matches only the text `/ab+c/`, slashes included, and in a rule it never matches `abbc` (probe `slash_regex`, #1918). The engine reports a value that starts and ends with `/` and holds a character a pattern uses and a path does not (`+`, `|`, `$`, `.*`, `\d`, ...), so `@path:/var/log/` is not reported.

## Example

```datadog
@x:/ab+c/
```

## How to fix

Use wildcards (`*`, `?`) in a term, or list the values in a value group: `@x:(abc OR abbc)`.
