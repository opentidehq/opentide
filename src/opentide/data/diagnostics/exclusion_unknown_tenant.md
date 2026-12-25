# exclusion_unknown_tenant

An entry's `tenants` names a tenant that the platform's configuration does not list, so the exclusion would never apply there. For an entry of `exclusions.toml`, each name of `conditions.tenants` must be a tenant of at least one platform of `match`.

Severity: error. Reported by `opentide validate` (check `schema`).

Judged for enabled platforms only.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2027-03-31
    tenants: [prdo]   # the file lists `prod`
    match: [{field: Account, is: scanner}]
```

## How to fix

Name a `[[tenants]]` entry of the platform's file, or leave `tenants` out to apply the exclusion to every tenant.
