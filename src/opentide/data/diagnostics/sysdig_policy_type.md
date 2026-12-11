# sysdig_policy_type

A policy in a Sysdig block's `policies` has a type that does not fit the block's `source`.

Severity: error. Shown by an editor running `opentide lsp start`, at the item of `configurations.sysdig.policies`, from the tenants' snapshots (`opentide sync sysdig`). A rule of source `syscall` (the default) or `observation` joins a `falco` policy; a rule of any other source joins a policy of the type that bears its name (`awscloudtrail`, `okta`, ...). Sysdig refuses a rule in a policy of another type. The editor also checks each tenant's `[tenants.setup.policies]` in `sysdig.toml` against that tenant's snapshot, at the entry's `id`.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies:
      - 201  # Cloud (an awscloudtrail policy)
```

## How to fix

Name a policy of the type the source joins (completion offers only those), or set the `source` the rule is written for.
