# splunk_snapshot_drift

A Splunk tenant's snapshot in the workspace differs from the tenant.

Severity: error. Reported by `opentide sync splunk --check` (exit `1`) when a tenant's snapshot under `.opentide/catalogs/splunk/<tenant>/` is missing, or would change if synced: a macro changed on the tenant, or `meta.json` names another tenant or URL. `--check` writes nothing. Each drifted row of the `--json` document's `tenants` lists the files that would change in `changed`. Line endings alone (a checkout with `core.autocrlf`) are no difference. A deploy that changes macros leaves the snapshot behind until the next sync.

## Example

```text
The Splunk snapshot of prod differs from the tenant: run opentide sync splunk
```

## How to fix

Run `opentide sync splunk --tenant <tenant>`, review what changed on the tenant with `git diff .opentide/catalogs/splunk/`, and commit the snapshot. After a deploy that changes macros, sync and commit the snapshot with the state.
