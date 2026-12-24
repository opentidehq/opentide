# datadog_unescaped_special

A Datadog search term holds an unescaped `!`, or a value starts with an unescaped `-`, which Datadog reads as an exclusion: escape it with `\`.

Severity: error. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Inside a term, Datadog reads `!` as NOT of what follows: `@a:foo!bar` is `@a:foo` without the word `bar`, so it never matches the value `foo!bar` (probe `bang_inside_term`, #1918); the engine reports it as an error on purpose. Before a clause, touching it, `!` is NOT (`!@a:b`, see `datadog_symbol_operator`). A value cannot start with an unescaped `!` (`@a:!x`): Datadog refuses it (probe `symbol_not_after_colon`); put `!` before the field (`!@a:x`), or escape it (`\!`). A `-` before a value excludes it. `<`, `>`, `<=` and `>=` inside a term are literal characters (`@q:*<script*`, `@a:a<b`); only right after a field's colon are they a comparison (`@x:>=5`), and a negative number there is fine (`@x:>-1`).

## Example

```datadog
foo!bar
@x:-1
```

## How to fix

Escape the character (`foo\!bar`, `@x:\-1`) or quote the value (`@x:"-1"`). To exclude, put `-` before the field: `-@x:1`.
