# lint_duplicate_name

Two `[[overrides]]` entries of one `lint.toml` have the same `name`.

Severity: error. Reported by `opentide validate` (its `configuration` check), at the second name. Every other command that reads the file, such as `opentide lint`, stops on it with exit `2` before it reads an object. A name is how a later configuration folder replaces an entry, so it is used once in a file.

## Example

```toml
[[overrides]]
name = "drafts"
conditions = { status = ["DEVELOPMENT"] }
codes = { tests = "off" }

[[overrides]]
name = "drafts"
conditions = { severity = ["Low"] }
codes = { tests = "off" }
```

## How to fix

Rename one of the entries, or join them.
