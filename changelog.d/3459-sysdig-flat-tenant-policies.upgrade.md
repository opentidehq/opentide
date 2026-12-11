1. If a Sysdig tenant in `.opentide/configurations/platforms/sysdig.toml` keys `[tenants.setup.policies]` by policy type, list its policies instead and leave the type out; the tenant's own type for each policy decides which rules join it. `opentide validate` reports the old table as `sysdig_tenant_policies`.
   ```toml
   [[tenants.setup.policies]]
   id = 101
   name = "opentide runtime detections"
   description = "Custom syscall detections"
   [[tenants.setup.policies]]
   id = 102
   name = "opentide cloudtrail"
   ```
