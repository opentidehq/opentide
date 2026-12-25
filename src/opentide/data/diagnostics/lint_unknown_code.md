# lint_unknown_code

A table of levels in `lint.toml` names something that is no code and no group of lints, or a code under the table of another check.

Severity: error. Reported by `opentide validate` (its `configuration` check), at the name. Every other command that reads the file, such as `opentide lint`, stops on it with exit `2` before it reads an object. The message names the nearest code, or the check that reports this one.

## Example

```toml
[codes]
kql_unknown_tabel = "error"
```

## How to fix

Correct the name. `opentide explain` lists every code, and [the lint page](lint-toml.md#groups) every group. `[codes]` takes the codes of every check.
