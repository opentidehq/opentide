# sysdig_falco_entry_duplicated

A pull-request run found more than one Falco entry it could take for a macro or list, and wrote nothing.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml`, in a pull or merge request run (sysdig-falco 1.3, "Pull-request staging"), for an entry that neither the tenant's state file nor its inflight record binds. Before its create, the lookup (`GET /api/secure/falco/macros/groups?name=<name>`, or `lists`) found two or more bases of the name, or, for an append, an append of the same text that no file binds. The run cannot tell which is this change's, so it neither creates another nor takes one. The message names every id.

## Example

```text
sysdig_falco_entry_duplicated: the tenant eu3 holds more than one macro 'noisy_shell' that no state binds (ids 9, 10); nothing was written
```

## How to fix

Delete the extra entries in Sysdig on the staging tenant, keeping the one to use, and rerun. To keep one, write its id into the tenant's state file, or let the next run create a fresh one once none is left.
