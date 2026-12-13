# sysdig_policy_missing

A runtime policy a Sysdig rule should join is not on the tenant.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Preflight) before any write for the rule, and by `opentide doctor --live` (its `tenant_setup` check) for a policy the tenant setup names. Deploy lists the tenant's runtime policies once per run (`GET /api/v2/policies`) and looks each desired policy up by its id: the block's `policies`, else the tenant setup's. A policy that is not there fails the rule before anything is written, so no rule is created that joins no policy. A policy deleted between the listing and the write (`GET /api/v2/policies/{id}` answers `404`) is reported the same way. An editor running `opentide lsp start` reports it as a warning, from the tenants' snapshots (`opentide sync sysdig`), which may predate the policy: at a rule's `configurations.sysdig.policies` item, naming the tenants whose snapshot lacks the id, and at a `[tenants.setup.policies]` entry's `id` in `sysdig.toml`.

## Example

```text
sysdig_policy_missing: preflight on tenant sysdig-eu3: policy 101 is not on the tenant; nothing was written. Name a policy of the tenant that has the type the rule's source joins and that Sysdig does not manage, in the block's or the tenant's policies
```

## How to fix

Find the policy's id in Sysdig Secure (Policies > Runtime Policies; the id is in the policy's URL) or with `opentide sync sysdig`, then correct the block's `policies` or the tenant setup's. If the policy was deleted, create it again in Sysdig Secure first.
