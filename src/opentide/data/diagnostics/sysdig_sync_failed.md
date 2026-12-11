# sysdig_sync_failed

A Sysdig tenant's snapshot could not be read from the tenant, or written into the workspace.

Severity: error. Reported by `opentide sync sysdig` (exit `1`) when a tenant refuses the API token, cannot be reached, stays rate limited (30 resends of one request, or ten minutes of waits in all), answers a request with an error or with something that is not Sysdig's listing, or when its snapshot's folder cannot be written. The tenant's name must also name a folder on every system. The tenant's snapshot under `.opentide/catalogs/sysdig/<tenant>/` is left as it was: nothing of a partial read is written. The other tenants of the run are still synced. Each failed row of the `--json` document's `tenants` has the reason in `error`.

## Example

```text
Sysdig sync failed on prod: GET /api/secure/falco/lists/groups?name=shells: HTTP 500: down
```

## How to fix

Read the row's `error`. For a refused token, check `api_token` in `.opentide/configurations/platforms/sysdig.toml` and the variable it names; it needs read access to policies, rules, macros and lists. For a rate limit, sync later, or when other clients that share the token (Terraform, scripts) are idle. For a tenant name such as `../x`, `CON` or `prod.`, rename the tenant. Then run `opentide sync sysdig --tenant <tenant>` again.
