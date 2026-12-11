# sysdig_policy_required

A new Sysdig rule joins no runtime policy.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`) whose `configurations.sysdig.policies` is an empty list, and shown by an editor running `opentide lsp start`. With a tenant configured, `opentide validate`'s compile check, `opentide deploy --dry-run` and `opentide deploy` also report it, before any write, for a rule whose block names no `policies` on a tenant whose `[tenants.setup.policies]` names none of the type its source joins (`falco` for `syscall`); a rule to disable (status `DISABLEMENT`) is exempt. Sysdig runs only the rules a policy holds, so a rule in no policy never alerts. A block's `policies` replaces the tenant's, so an empty list does not mean "the tenant's": leave `policies` out to take them. A tuning (`append_to_rule`) joins no policy and is exempt. `opentide deploy` neither creates such a rule nor takes it out of the policies it is in.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies: []
```

## How to fix

Name at least one Sysdig policy id (`policies: [101]`), or leave `policies` out so the rule joins the tenant's policies, and give each tenant a policy of the source's type:

```toml
[tenants.setup.policies]
falco = [{ id = 101, name = "opentide runtime detections" }]
```
