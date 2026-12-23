# exclusion_duplicate

Two entries of one block's `exclusions` have the same `name`, so a finding or a deployment record could not say which one it means.

Severity: error. Reported by `opentide validate` (check `schema`).

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match: [{field: Account, is: scanner}]
  - name: scanner
    reason: Second
    owner: soc-platform
    match: [{field: Account, is: probe}]
```

## How to fix

Rename one, or merge them: `is` takes a list.
