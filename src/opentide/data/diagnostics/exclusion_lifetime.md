# exclusion_lifetime

An exclusion's `expires` is too far ahead to be reviewed.

Severity: error. Reported by `opentide validate` (check `schema`).

The limit is `max_lifetime` of `exclusions.toml` (365 days by default) after the date of the workspace's HEAD commit, or after today where there is none, as in the language server.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    expires: 2999-01-01
    match: [{field: Account, is: scanner}]
```

## How to fix

Set a date within `max_lifetime`, and renew it when it comes if the exclusion is still needed.
