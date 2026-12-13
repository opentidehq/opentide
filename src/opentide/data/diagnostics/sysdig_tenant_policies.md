# sysdig_tenant_policies

A Sysdig tenant's `policies` is not a flat list of `{ id, name, description }` tables.

Severity: error. Reported by `opentide validate` (its `configuration` check) on `.opentide/configurations/platforms/sysdig.toml`, at the value it concerns. A tenant lists the runtime policies a custom rule may join, one `[[tenants.setup.policies]]` table each (an inline array is read the same): an integer `id` of at least 1, distinct within the tenant, and optional string `name` and `description`, labels for readers of the file. The policy's type is the tenant's, not the file's: a rule whose block names no `policies` joins the listed policies whose type is the one its source joins. The table keyed by policy type of earlier releases (`falco = [{ id = 101 }]`), a list of policy names (the sysdig-1.0 form) and any other key of a policy are this error too.

## Example

```toml
[[tenants.setup.policies]]
id = 101
[[tenants.setup.policies]]
id = 101                                  # an id twice
[[tenants.setup.policies]]
name = "no id"                            # id is required
```

```toml
[tenants.setup.policies]                  # keyed by policy type: replaced by the list
falco = [{ id = 101 }]
```

## How to fix

List each policy once, without its type:

```toml
[[tenants.setup.policies]]
id = 101
name = "opentide runtime detections"
description = "Custom syscall detections"

[[tenants.setup.policies]]
id = 102
name = "opentide AWS detections"
```
