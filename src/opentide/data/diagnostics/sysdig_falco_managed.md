# sysdig_falco_managed

A Falco macro or list that deploy would write is managed by Sysdig.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). The entry the tenant's state file records, or one adopted by hand, has `origin` `Sysdig`. Deploy never creates, updates or deletes a Sysdig-managed entry; it may append to one. Nothing is written.

## Example

```text
sysdig_falco_managed: the list 'ci_runners' (id 5120) is managed by Sysdig; opentide never writes one. Append to it with an entry of your own
```

## How to fix

Remove the entry from the tenant's state file and make it an append to the managed entry (`append = true`), or give it a name of your own.
