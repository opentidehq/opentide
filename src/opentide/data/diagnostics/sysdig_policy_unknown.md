# sysdig_policy_unknown

A policy id in a Sysdig block's `policies` is not in a tenant's snapshot.

Severity: error. Shown by an editor running `opentide lsp start`, at the item of `configurations.sysdig.policies`, for each tenant the block reaches that has a snapshot (`opentide sync sysdig`, `.opentide/catalogs/sysdig/<tenant>/`): the block's `tenants` when it lists any, else every tenant with a snapshot. The message names the tenants that lack the id. `opentide validate` does not read snapshots, and a deploy reports a missing policy as `sysdig_policy_missing`. The editor also checks each tenant's `[tenants.setup.policies]` in `sysdig.toml` against that tenant's snapshot, at the entry's `id`.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies:
      - 999
```

## How to fix

Name a policy the tenant has: completion in `policies` lists the policies of the tenants' snapshots. If the policy was created on the tenant since the snapshot was taken, run `opentide sync sysdig`.
