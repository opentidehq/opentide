# sysdig_falco_tenant

An entry of `platforms/sysdig-falco.toml` names a tenant that is not a Sysdig tenant of `platforms/sysdig.toml`.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the entry's `tenants`. An entry is defined on the tenants it names, and Sysdig only has the ones the workspace configures.

## Example

```text
sysdig_falco_tenant: the list 'ci_runners' names tenant 'sysdig-eu9', which is no Sysdig tenant of platforms/sysdig.toml
```

## How to fix

Name a tenant by the `name` of a `[[tenants]]` table of `platforms/sysdig.toml`, or add the tenant there.
