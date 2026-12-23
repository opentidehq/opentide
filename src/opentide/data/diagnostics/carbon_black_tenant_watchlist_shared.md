# carbon_black_tenant_watchlist_shared

A Carbon Black Cloud block deploys to one watchlist on two tenants of one organization, so both would write one report.

Severity: error. Reported by `opentide validate` (its `schema` check) on the rule's `carbon_black_cloud` block (carbon-black-cloud-1.0, 1.10). Two tenants of `platforms/carbon_black_cloud.toml` are of one organization when their `setup.url` (scheme and host in any case; a trailing `/`, surrounding white space, the default port and a host's trailing `.` ignored) and `setup.org_key` are equal; `validate` compares them as written, so two tenants that name the same `$VARIABLE` are equal. A tenant's watchlist is the block's `watchlist`, else its `setup.watchlist`, after the platform's modifiers. A pull-request run on the staging tenant would overwrite production's report, and retiring its copy would delete it. One finding per rule names the first two such tenants and the watchlist. `opentide deploy` refuses the rule on both tenants with the same code, before any write; it compares `url` and `org_key` as the run resolves them, else as written.

## Example

```toml
# platforms/carbon_black_cloud.toml
[[tenants]]
name = "production"

[tenants.setup]
url = "https://defense.conferdeploy.net"
org_key = "$CBC_ORG_KEY"
watchlist = "opentide"

[[tenants]]
name = "staging"

[tenants.setup]
url = "https://defense.conferdeploy.net"
org_key = "$CBC_ORG_KEY"
watchlist = "opentide"          # the same watchlist
```

## How to fix

Give one of the tenants its own watchlist (its `setup.watchlist`, or a modifier that sets the block's `watchlist` there), or limit the block's `tenants` to one of them.
