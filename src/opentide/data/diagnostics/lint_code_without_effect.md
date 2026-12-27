# lint_code_without_effect

`lint.toml` sets the level of a code that no lint reports: the setting loads and changes nothing.

Severity: warning. Reported by `opentide validate` (its `configuration` check), at the code, and printed by `opentide lint` as a warning about the file. The code is one only `opentide validate` reports, whose findings are errors whatever `lint.toml` says, or a retired one. It is also said of several old codes that one lint replaced, where only the most severe level counts.

## Example

```toml
[queries.codes]
kql_parse_error = "off"
```

## How to fix

Delete the line, or write the code the message names in its place.
