# exclusion_expired

An exclusion's `expires` is past, so it is no longer applied: the next deploy of the rule sends the query without it.

Severity: warning. Reported by `opentide validate` (check `schema`).

It does not fail `opentide validate`, with `--strict` either.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2020-01-01
    match: [{field: Account, is: scanner}]
```

## How to fix

Delete the entry, or renew `expires` if the exclusion is still needed.
