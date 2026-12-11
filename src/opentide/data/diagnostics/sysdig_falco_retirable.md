# sysdig_falco_retirable

A Falco base is kept on the tenant until a run retires definitions.

Severity: warning. Reported by `opentide deploy` on a `falco::1.0` definition's Sysdig block (falco-1.0, Deploy to Sysdig). A `falco::1.0` base whose status deletes or disables it, whose object is gone (`--prune`), or that a replacement left, is never deleted as a side effect: Sysdig deletes a list a macro names inside a value list, with its appends, and a deploy cannot read the tenant's rule conditions. The dry run and `--json` list it with its known `referrers`.

## Example

```text
sysdig_falco_retirable: the base list 'old_images' (id 5004) is kept on the tenant and in deployment state until a run retires definitions (`opentide deploy --retire-definitions`)
```

## How to fix

Check the `referrers`, then run `opentide deploy --strategy RELEASE --all --retire-definitions` once a committed snapshot of the tenant is current.
