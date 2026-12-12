# sysdig_falco_failed

Sysdig refused a Falco entry's write, so the rules that name it are held back.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). An entry's create, update or delete was refused with a `400` that no other `sysdig_falco_*` code names, or the entry recorded in the state file is not the entry's (its name or append flag differs). The message carries Sysdig's own. For the rest of the run, every rule that names the entry on that tenant is not sent, and fails with this code too.

## Example

```text
sysdig_falco_failed: create macro 'm': Sysdig refused it (HTTP 400): syntax error near 'and'
```

## How to fix

Read Sysdig's message, fix the entry, and deploy again. Sysdig does not validate a macro's fields, so `opentide validate` checks them first (`falco_unknown_field`).
