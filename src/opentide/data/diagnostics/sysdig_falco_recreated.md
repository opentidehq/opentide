# sysdig_falco_recreated

A Falco definition's entry was gone from the tenant, and deploy created it again.

Severity: warning. Reported by `opentide deploy` on a `falco::1.0` definition's Sysdig block (falco-1.0, Deploy to Sysdig). The entry deployment state binds answered `404`, so deploy created it again and recorded the new id (under `DISABLEMENT` and `DELETION` it only removes the binding).

## Example

```text
sysdig_falco_recreated: the list 'ci_runners' (id 5120) is gone from the tenant, so it is created again
```

## How to fix

Nothing, unless the entry was deleted on purpose: then retire the definition.
