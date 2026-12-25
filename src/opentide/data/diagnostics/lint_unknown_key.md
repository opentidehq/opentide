# lint_unknown_key

`lint.toml` has a table, a key or a condition that it does not take.

Severity: error. Reported by `opentide validate` (its `configuration` check), at the key. Every other command that reads the file, such as `opentide lint`, stops on it with exit `2` before it reads an object.

## Example

```toml
[queries]
level = "warning"
```

## How to fix

Write one of the keys the message lists. [The configuration](lint.md#configuration) says what each one does.
