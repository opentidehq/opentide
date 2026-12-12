# sysdig_falco_retire_skipped

A Falco base was not retired because a rule of the run failed on the tenant.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). `--retire-definitions` deletes a base only when no rule of the run on the tenant failed, was held back, or ended in `sysdig_deploy_partial`: a rule that fails may be the one that names it.

## Example

```text
sysdig_falco_retire_skipped: a rule failed, was held back, or ended partial on this tenant, so no Falco base is retired there
```

## How to fix

Fix the failed rule and deploy again.
