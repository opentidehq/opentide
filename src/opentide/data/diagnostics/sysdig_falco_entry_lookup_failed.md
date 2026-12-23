# sysdig_falco_entry_lookup_failed

A pull-request run could not look a Falco macro or list up by name, so it did not create it.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml`, in a pull or merge request run (sysdig-falco 1.3, "Pull-request staging"), for an entry that neither the tenant's state file nor its inflight record binds. The lookup that tells whether the tenant already holds the entry (`GET /api/secure/falco/macros/groups?name=<name>`, or `lists`) failed. A create sent without it could make a second entry, so none is sent and nothing is written.

## Example

```text
sysdig_falco_entry_lookup_failed: the lookup of the macro 'noisy_shell' on tenant eu3 failed (HTTP 502); nothing was created
```

## How to fix

Rerun once the tenant answers. A refused token or an unreachable tenant is reported by its own code on the tenant's other calls too.
