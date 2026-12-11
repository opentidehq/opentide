# sysdig_policy_managed

A policy in a Sysdig block's `policies` is Sysdig-managed on a tenant.

Severity: error. Shown by an editor running `opentide lsp start`, at the item of `configurations.sysdig.policies`, from the tenants' snapshots (`opentide sync sysdig`). Sysdig changes a managed policy with its own releases and does not take a custom rule into it. The message names the tenants where the policy is managed. The editor also checks each tenant's `[tenants.setup.policies]` in `sysdig.toml` against that tenant's snapshot, at the entry's `id`.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies:
      - 103  # Sysdig Runtime Notable Events
```

## How to fix

Name a custom policy of the same type (completion leaves managed policies out), or create one on the tenant and run `opentide sync sysdig`.
