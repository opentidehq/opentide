# sysdig_falco_not_deployed

A Sysdig rule names a macro or list that `platforms/sysdig-falco.toml` defines for other tenants, not for one the rule reaches.

Severity: error. Reported by the analysis engine on the rule's condition (and a macro's), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A bare name resolves for each tenant the rule deploys to (its `tenants`, else every Sysdig tenant of `platforms/sysdig.toml`): the block's own macros and lists, then that tenant's enabled entries, then its snapshot, then (only without a snapshot) the Falco defaults. The finding names each tenant where none of them defines the name.

## Example

```text
sysdig_falco_not_deployed: `ci_runners` is a Falco list that `platforms/sysdig-falco.toml` defines for other tenants, not for tenant `sysdig-us2`
```

## How to fix

Add the tenant to the entry's `tenants`, or define the name for it in another entry, or limit the rule's `tenants` to those that have it.
