# splunk_macro_tenant

A `[[macros]]` entry of `platforms/splunk.toml` names a tenant that is not one of its `[[tenants]]`.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the entry's `tenants`. An entry is defined on the tenants it names, and Splunk only has the ones the workspace configures.

## Example

```text
splunk_macro_tenant: the macro 'corp_hosts' names tenant 'dr', which is no Splunk tenant of platforms/splunk.toml
```

## How to fix

Name a tenant by the `name` of a `[[tenants]]` table of `platforms/splunk.toml`, or add the tenant there.
