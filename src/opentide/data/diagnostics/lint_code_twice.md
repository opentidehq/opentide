# lint_code_twice

One `lint.toml` sets a code in `[codes]` and again in the `codes` of its check.

Severity: error. Reported by `opentide validate` (its `configuration` check), at the check's entry. Every other command that reads the file, such as `opentide lint`, stops on it with exit `2` before it reads an object. Two configuration folders may each set the code: the later one counts.

## Example

```toml
[codes]
kql_unknown_table = "off"

[queries.codes]
kql_unknown_table = "error"
```

## How to fix

Keep one of the two.
