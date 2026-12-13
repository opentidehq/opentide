# falco_definition_name

A Falco macro's or list's name is not a Falco identifier.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the `name` of a `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml`: the name has to match `[A-Za-z_][A-Za-z0-9_]*` and not be a Falco operator or keyword (`and`, `or`, `not`, `in`, `exists`, `val`, `contains`, and the rest).

## Example

```text
falco_definition_name: 'ci-runners' is not a Falco name
```

## How to fix

Write the name with letters, digits and underscores, not starting with a digit, such as `ci_runners`.
