# exclusion_missing_expiry

An exclusion limited to some tenants, or an entry of `exclusions.toml`, has no `expires`.

Severity: error. Reported by `opentide validate`: check `schema` for a rule's entry, `configuration` for an entry of `exclusions.toml`.

A tenant-scoped exclusion is temporary by definition. One of a rule block without `tenants` may stay without a date; an entry of `exclusions.toml` always needs one.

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
