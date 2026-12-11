# sysdig_falco_managed

A Falco macro or list that deploy would write is managed by Sysdig.

Severity: error. Reported by `opentide deploy` on a `falco::1.0` definition's Sysdig block (falco-1.0, Deploy to Sysdig). The entry deployment state binds, or one adopted by hand, has `origin` `Sysdig`. Deploy never creates, updates or deletes a Sysdig-managed entry; it may append to one. Nothing is written.

## Example

```text
sysdig_falco_managed: the list 'ci_runners' (id 5120) is managed by Sysdig; opentide never writes one. Append to it with an entry of your own
```

## How to fix

Remove the binding from the definition's shard and make the definition an append to the managed entry (`append: true`), or give it a name of your own.
