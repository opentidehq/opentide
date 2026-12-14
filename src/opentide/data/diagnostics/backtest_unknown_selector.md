# backtest_unknown_selector

A `[[overrides]]` entry's `conditions` names a platform, tenant, status or severity that does not exist.

Severity: error. Reported by `opentide validate` (its `configuration` check) only (the editor does not read the rules for this check), at the value. Platforms are checked against the built-in platforms, tenants against the tenants of the platform files, statuses against `deployment.toml`'s `[[statuses]]`, and severities against `Informational`, `Low`, `Medium`, `High` and `Critical`, in exactly that case. `flags` are free text and are not checked. A selector that matches nothing would leave the override silently unused, and `backtest` refuses to run on a file that fails.

## Example

```toml
[[overrides]]
name = "lowercase-severity"
conditions = { severity = ["high"] }
daily_mean = 2
daily_peak = 10
```

## How to fix

Spell the value as the catalogue does: `"High"`, a tenant name from `platforms/<platform>.toml`, a status from `deployment.toml`, a platform id from `opentide info`.
