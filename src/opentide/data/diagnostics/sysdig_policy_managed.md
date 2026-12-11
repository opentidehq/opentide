# sysdig_policy_managed

A runtime policy a Sysdig rule should join is managed by Sysdig.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Preflight) before any write for the rule, and by `opentide doctor --live` (its `tenant_setup` check); an editor running `opentide lsp start` shows it at a rule's `configurations.sysdig.policies` item, from the tenants' snapshots (`opentide sync sysdig`). A policy whose `isDefault` is `true` or whose `templateId` is not 0 is one of Sysdig's own (the "Sysdig Runtime Threat Detection" family): it takes no custom rule, and writing it may detach it from Sysdig's updates. Deploy never writes one. The editor also checks each tenant's `[tenants.setup.policies]` in `sysdig.toml` against that tenant's snapshot, at the entry's `id`.

## Example

```text
sysdig_policy_managed: preflight on tenant sysdig-eu3: policy 10018804 ('Sysdig Runtime Threat Detection') is Sysdig-managed (isDefault, or a templateId other than 0), and takes no custom rule; nothing was written. Name a policy of the tenant that has the type the rule's source joins and that Sysdig does not manage, in the block's or the tenant's policies
```

## How to fix

Create a custom runtime policy of the right type in Sysdig Secure (or use one you made), and name its id in the block's or the tenant's `policies`.
