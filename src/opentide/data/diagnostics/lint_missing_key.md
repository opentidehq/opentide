# lint_missing_key

An `[[overrides]]` entry of `lint.toml` has no `name`, `conditions` or `codes`, or its `codes` are empty.

Severity: error. Reported by `opentide validate` (its `configuration` check), at the entry. Every other command that reads the file, such as `opentide lint`, stops on it with exit `2` before it reads an object.

## Example

```toml
[[overrides]]
conditions = { severity = ["High"] }
codes = { tests = "error" }
```

## How to fix

Give the entry a `name`, at least one condition, and at least one code or group with its level.
