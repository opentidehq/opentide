# exclusion_duplicate

Two exclusions have the same `name`, so a finding or a deployment record could not say which one it means: twice in one block's `exclusions`, twice in one `exclusions.toml`, or in a block and in an entry of the file that targets it.

On Sysdig it is also a block's own exception whose name starts with `opentide_`, beside an entry: that is how opentide names the exceptions it writes.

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

Rename one, or merge them: `is` takes a list. Rename a Sysdig exception that starts with `opentide_`.
