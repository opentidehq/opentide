# sysdig_falco_duplicate

Two enabled `[[macros]]` or `[[lists]]` entries of `platforms/sysdig.toml` are one entry on a tenant.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the second entry's `name`: two entries of one kind, name and `append` flag name the same tenant, or a macro and a list of one name do. A name has one base and one append per tenant.

## Example

```text
sysdig_falco_duplicate: the list 'ci_runners' is defined for tenant 'sysdig-eu3' in another entry
```

## How to fix

Give each variant of a name its own tenants (`tenants = ["sysdig-eu3"]` in one entry, `["sysdig-us2"]` in the other), merge the two, or set `enabled = false` on the one you do not want.
