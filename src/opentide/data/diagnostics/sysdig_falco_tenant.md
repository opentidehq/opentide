# sysdig_falco_tenant

A `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` names a tenant that is not one of its `[[tenants]]`.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the entry's `tenants`. An entry is defined on the tenants it names, and Sysdig only has the ones the workspace configures.

## Example

```text
sysdig_falco_tenant: the list 'ci_runners' names tenant 'sysdig-eu9', which is no Sysdig tenant of platforms/sysdig.toml
```

## How to fix

Name a tenant by the `name` of a `[[tenants]]` table of `platforms/sysdig.toml`, or add the tenant there.
