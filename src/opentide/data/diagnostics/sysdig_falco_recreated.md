# sysdig_falco_recreated

A Falco entry was gone from the tenant, and deploy created it again.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). The entry deployment state binds answered `404`, so deploy created it again and recorded the new id (for an entry the file no longer holds, it only removes the state entry).

## Example

```text
sysdig_falco_recreated: the list 'ci_runners' (id 5120) is gone from the tenant, so it is created again
```

## How to fix

Nothing, unless the entry was deleted on purpose: then remove it from the file.
