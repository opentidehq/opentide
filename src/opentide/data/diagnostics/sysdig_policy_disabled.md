# sysdig_policy_disabled

A policy in a Sysdig block's `policies` is disabled on a tenant.

Severity: warning. Shown by an editor running `opentide lsp start`, at the item of `configurations.sysdig.policies`, from the tenants' snapshots (`opentide sync sysdig`). The rule deploys into the policy, but a disabled policy raises no event: the rule cannot alert there until the policy is enabled. The message names the tenants where it is disabled. The editor also checks each tenant's `[tenants.setup.policies]` in `sysdig.toml` against that tenant's snapshot, at the entry's `id`.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies:
      - 102  # Quiet
```

## How to fix

Enable the policy on the tenant, then run `opentide sync sysdig`; or name an enabled policy.
