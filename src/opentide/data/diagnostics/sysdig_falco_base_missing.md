# sysdig_falco_base_missing

An append to a Falco macro or list has no base on the Sysdig tenant or in the run.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). On an entry with `append = true`, before its create: `GET /api/secure/falco/macros/groups?name=<name>` (lists likewise) holds no entry that is not an append, and no workspace base of that name deploys to the tenant earlier in the run. Sysdig refuses such an append (`400`, `could not find the parent`), and deploy matches that message to the same code. Nothing is written.

## Example

```text
sysdig_falco_base_missing: the macro 'user_hook' appends to a definition that is on neither the tenant nor this run; Sysdig refuses an append with no base (could not find the parent)
```

## How to fix

Deploy the base first: add it to the file as an entry of its own (`append = false`) on the tenant, or, if Sysdig ships the name, check the spelling and that the tenant has the Sysdig rules that define it.
