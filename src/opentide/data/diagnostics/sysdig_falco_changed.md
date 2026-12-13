# sysdig_falco_changed

A Falco entry on the tenant was changed since the last deploy, and deploy overwrites it.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). Before an update, deploy reads the entry: its `version` is above the one the state file records, so someone wrote it since the last deploy. Sysdig does not check `version`, so deploy goes on and replaces the entry with the workspace's content. A state entry with no `version` (an adopted entry) gives no warning.

## Example

```text
sysdig_falco_changed: the list 'ci_runners' (id 5120) is at version 5 on the tenant, above the 3 deploy last left: it was changed since, and is overwritten with the workspace's
```

## How to fix

If the console edit should stay, copy it into the entry in `sysdig.toml` before the next deploy.
