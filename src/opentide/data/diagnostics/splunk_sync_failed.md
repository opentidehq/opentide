# splunk_sync_failed

A Splunk tenant's snapshot could not be read from the tenant, or written into the workspace.

Severity: error. Reported by `opentide sync splunk` (exit `1`) when a tenant refuses the token, cannot be reached, answers the listing of its macros (`GET /servicesNS/-/-/configs/conf-macros`) with an error or with something that is not Splunk's entry envelope, or when its snapshot's folder cannot be written. The tenant's name must also name a folder on every system. The tenant's snapshot under `.opentide/catalogs/splunk/<tenant>/` is left as it was. The other tenants of the run are still synced. Each failed row of the `--json` document's `tenants` has the reason in `error`.

## Example

```text
Splunk sync failed on prod: list macros: Splunk answered HTTP 403 Forbidden
```

## How to fix

Read the row's `error`. For a refused token, check `token` in `.opentide/configurations/platforms/splunk.toml` and the variable it names; it needs read access to `macros.conf` in every app. Then run `opentide sync splunk --tenant <tenant>` again.
