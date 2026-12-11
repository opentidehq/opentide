# sysdig_policy_required

A new Sysdig rule joins no runtime policy.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`) whose `configurations.sysdig.policies` is an empty list, and shown by an editor running `opentide lsp start`. A rule whose block names no `policies` joins the policies the tenant lists in `[[tenants.setup.policies]]` whose type is the one its source joins (`falco` for `syscall`, any other source its own name), the type being the tenant's own. `opentide deploy` reports it before any write for the rule when the tenant's policy listing has no listed policy of that type, `opentide deploy --dry-run` and `opentide doctor --live` likewise (the dry run from the tenant's snapshot, `opentide sync sysdig`). `opentide validate`'s compile check, `opentide lint` and an editor running `opentide lsp start` report it only when a snapshot gives the tenant's policy types, apart from the certain case of a tenant that lists no policy at all, which `validate` reports without one. A rule to disable (status `DISABLEMENT`) is exempt. Sysdig runs only the rules a policy holds, so a rule in no policy never alerts. A block's `policies` replaces the tenant's, so an empty list does not mean "the tenant's": leave `policies` out to take them. A tuning (`append_to_rule`) joins no policy and is exempt. `opentide deploy` neither creates such a rule nor takes it out of the policies it is in.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies: []
```

## How to fix

Name at least one Sysdig policy id (`policies: [101]`), or leave `policies` out so the rule joins the tenant's policies, and list in each tenant a policy of the source's type:

```toml
[[tenants.setup.policies]]
id = 101
name = "opentide runtime detections"
```
