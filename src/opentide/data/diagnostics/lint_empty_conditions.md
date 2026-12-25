# lint_empty_conditions

The `conditions` of an `[[overrides]]` entry of `lint.toml`, or a list in them, are empty.

Severity: error. Reported by `opentide validate` (its `configuration` check), at the conditions. Every other command that reads the file, such as `opentide lint`, stops on it with exit `2` before it reads an object. Empty `conditions` are not a match-all, and an empty list matches nothing.

## Example

```toml
[[overrides]]
name = "everything"
conditions = {}
codes = { tests = "error" }
```

## How to fix

Name at least one condition with at least one value. To set a level for every object, use `[codes]`.
