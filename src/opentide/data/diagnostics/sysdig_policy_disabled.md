# sysdig_policy_disabled

A policy a Sysdig rule joins is disabled on the tenant.

Severity: warning. Reported by `opentide deploy` on a `sysdig` block (its preflight, before the rule is written) and by `opentide doctor --live` (its `tenant_setup` check) for a policy the tenant setup names; an editor running `opentide lsp start` shows it from the tenants' snapshots (`opentide sync sysdig`). A policy whose `enabled` is `false` takes the rule, so deploy carries on and the rule joins it, but a disabled policy raises no event: the rule cannot alert there until the policy is enabled. A rule being disabled leaves its policies and is not warned. The editor also checks each tenant's `[tenants.setup.policies]` in `sysdig.toml` against that tenant's snapshot, at the entry's `id`.

## Example

```text
sysdig_policy_disabled: policy 101 ('opentide runtime detections') is disabled on tenant sysdig-eu3: the rule joins it, but raises no event there until the policy is enabled
```

## How to fix

Enable the policy in Sysdig Secure (Policies > Runtime Policies), or name an enabled policy of the same type in the block's or the tenant's `policies`.
