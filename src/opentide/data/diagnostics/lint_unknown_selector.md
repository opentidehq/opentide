# lint_unknown_selector

The `conditions` of an `[[overrides]]` entry of `lint.toml` name a platform, tenant, status, severity, kind or use that does not exist.

Severity: error. Reported by `opentide validate` (its `configuration` check), at the condition. Every other command that reads the file, such as `opentide lint`, stops on it with exit `2` before it reads an object. Case counts. Tenants are those of the platform files and statuses those of `deployment.toml`. `flags` and `objective_priority` are free text and are not checked.

## Example

```toml
[[overrides]]
name = "severe"
conditions = { severity = ["high"] }
codes = { tests = "error" }
```

## How to fix

Spell the value as the message lists it: `"High"`.
