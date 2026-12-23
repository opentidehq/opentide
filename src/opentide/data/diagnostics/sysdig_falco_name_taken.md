# sysdig_falco_name_taken

A Falco macro or list base is already defined on the Sysdig tenant.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). On an entry that is not an append, before its create: `groups?name=` holds a base of that name, Sysdig's own included, other than the one deployment state binds. Sysdig refuses a second base (`400`, `without append flag`), and deploy matches that message to the same code. Deploy never adopts an entry by itself. Nothing is written.

## Example

```text
sysdig_falco_name_taken: the list 'ci_runners' is already defined on the tenant (id 5120); Sysdig refuses a second base of a name. Append to it, or adopt it by recording its id in deployment state
```

## How to fix

Make the entry an append (`append = true`) to the base the tenant has, rename it, or adopt the existing entry by writing it into the tenant's state file `.opentide/states/sysdig-falco/<tenant>.json` as `{"append": false, "id": "5120", "kind": "list", "name": "ci_runners"}`; the next deploy reads it and updates it from then on.

In a pull or merge request run, an entry the tenant's inflight record binds is the workspace's, not this code (`sysdig_falco_entry_adopted`). A base neither file binds is still this code, and the message names the tenant and says what to do: it may be one an earlier run of this change created without publishing its record, from a fork's pipeline for example. Rerun from a branch of the repository instead of a fork, or delete it in Sysdig on the staging tenant and rerun.
