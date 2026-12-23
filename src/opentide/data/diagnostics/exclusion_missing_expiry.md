# exclusion_missing_expiry

An exclusion limited to some tenants has no `expires`.

Severity: error. Reported by `opentide validate` (check `schema`).

A tenant-scoped exclusion is temporary by definition. One without `tenants` may stay without a date.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    tenants: [prod]
    match: [{field: Account, is: scanner}]
```

## How to fix

Add `expires: YYYY-MM-DD`, the last day the exclusion applies.
