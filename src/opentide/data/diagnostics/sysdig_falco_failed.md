# sysdig_falco_failed

Sysdig refused a Falco definition's write, so the rules that name it are held back.

Severity: error. Reported by `opentide deploy` on a `falco::1.0` definition's Sysdig block (falco-1.0, Deploy to Sysdig). A `falco::1.0` definition's create, update or delete was refused with a `400` that no other `sysdig_falco_*` code names, or the entry bound in deployment state is not the definition's (its name or append flag differs). The message carries Sysdig's own. For the rest of the run, every rule that names the definition on that tenant is not sent, and fails with this code too.

## Example

```text
sysdig_falco_failed: create macro 'm': Sysdig refused it (HTTP 400): syntax error near 'and'
```

## How to fix

Read Sysdig's message, fix the definition, and deploy again. Sysdig does not validate a macro's fields, so `opentide validate` checks them first (`falco_unknown_field`).
