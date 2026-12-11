# sysdig_snapshot_drift

A Sysdig tenant's snapshot in the workspace differs from the tenant.

Severity: error. Reported by `opentide sync sysdig --check` (exit `1`) when a tenant's snapshot under `.opentide/catalogs/sysdig/<tenant>/` is missing, or would change if synced: a policy, rule, macro or list changed on the tenant, or `meta.json` names another tenant or URL. `--check` writes nothing. Each drifted row of the `--json` document's `tenants` lists the files that would change in `changed`. Line endings alone (a checkout with `core.autocrlf`) are no difference.

## Example

```text
The Sysdig snapshot of prod differs from the tenant: run opentide sync sysdig
```

## How to fix

Run `opentide sync sysdig --tenant <tenant>`, review what changed on the tenant with `git diff .opentide/catalogs/sysdig/`, and commit the snapshot. In CI, run `--check` to know when the committed snapshot is out of date.
