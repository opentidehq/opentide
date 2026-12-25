# exclusion_expiring

An exclusion expires within `warn_before` of `exclusions.toml` (14 days by default); from the day after its `expires`, a deploy no longer applies it.

Severity: warning. Reported by `opentide validate` (check `schema`).

It does not fail `opentide validate`, with `--strict` either.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2027-01-05
    match: [{field: Account, is: scanner}]
```

## How to fix

Renew `expires` if the exclusion is still needed, or delete the entry.
