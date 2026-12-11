# sysdig_policy_required

A new Sysdig rule joins no runtime policy.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`) whose `configurations.sysdig.policies` is an empty list, and shown by an editor running `opentide lsp start`. Sysdig runs only the rules a policy holds, so a rule in no policy never alerts. A block's `policies` replaces the tenant's, so an empty list does not mean "the tenant's": leave `policies` out to take them. A tuning (`append_to_rule`) joins no policy and is exempt. `opentide deploy` also fails a rule to run with this code, before any write, when neither its block nor the tenant's setup names a policy (#3448): it neither creates the rule nor takes it out of the policies it is in. `opentide deploy` reports it too when a renamed rule, which it replaces, would join no policy: retiring the old rule would then leave the detection running in none, so nothing is changed.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies: []
```

## How to fix

Name at least one Sysdig policy id (`policies: [101]`), or leave `policies` out so the rule joins the tenant's policies.
