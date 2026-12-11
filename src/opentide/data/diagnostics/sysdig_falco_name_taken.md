# sysdig_falco_name_taken

A Falco macro or list base is already defined on the Sysdig tenant.

Severity: error. Reported by `opentide deploy` on a `falco::1.0` definition's Sysdig block (falco-1.0, Deploy to Sysdig). On a `falco::1.0` definition that is not an append, before its create: `groups?name=` holds a base of that name, Sysdig's own included, other than the one deployment state binds. Sysdig refuses a second base (`400`, `without append flag`), and deploy matches that message to the same code. Deploy never adopts an entry by itself. Nothing is written.

## Example

```text
sysdig_falco_name_taken: the list 'ci_runners' is already defined on the tenant (id 5120); Sysdig refuses a second base of a name. Append to it, or adopt it by recording its id in deployment state
```

## How to fix

Make the definition an append (`append: true`) to the base the tenant has, rename it, or adopt the existing entry by writing its id into the definition's deployment state shard as `{"id": "5120", "name": "ci_runners", "kind": "list", "append": false}`; the next deploy reads it and updates it from then on.
