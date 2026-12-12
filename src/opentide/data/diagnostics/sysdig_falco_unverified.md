# sysdig_falco_unverified

A Falco base to retire is on a tenant with no committed snapshot.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). `--retire-definitions` checks that no macro of the tenant names the base, which it reads from the tenant's committed snapshot (`opentide sync sysdig`). Without one deploy cannot check, and sends nothing.

## Example

```text
sysdig_falco_unverified: tenant sysdig-eu3 has no committed snapshot, so deploy cannot check that nothing names the base 'old_images'; run opentide sync sysdig and commit it
```

## How to fix

Run `opentide sync sysdig`, commit `.opentide/catalogs/sysdig/`, and deploy again.
