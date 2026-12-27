# lint_invalid_value

`lint.toml` is not TOML, or a value in it is of the wrong type or out of range.

Severity: error. Reported by `opentide validate` (its `configuration` check), at the value. Every other command that reads the file, such as `opentide lint`, stops on it with exit `2` before it reads an object. A path pattern that could never match is one too: it is empty, starts with `/`, or has an empty, `.` or `..` part.

## Example

```toml
[codes]
performance = "warn"
```

## How to fix

Write a value the message names: a level is `error`, `warning`, `advisory`, `info` or `off`. Start a path at the workspace root: `objects/rules/*.yaml`.
