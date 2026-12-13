# sysdig_falco_retirable

A Falco base is kept on the tenant until a run retires definitions.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). A base the file no longer holds for a tenant (the entry was removed, set `enabled = false`, or lost the tenant) is never deleted as a side effect: Sysdig deletes a list a macro names inside a value list, with its appends, and a deploy cannot read the tenant's rule conditions. A full run reports it, and the dry run and `--json` list it with its known `referrers`.

## Example

```text
sysdig_falco_retirable: the base list 'old_images' (id 5004) is kept on the tenant and in the state file until a run retires definitions (`opentide deploy --retire-definitions`)
```

## How to fix

Check the `referrers`, then run `opentide deploy --strategy RELEASE --all --retire-definitions` once a committed snapshot of the tenant is current.
