# sysdig_policy_type_mismatch

A runtime policy a Sysdig rule should join has a type that does not run the rule's source.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Preflight) before any write for the rule, and by `opentide doctor --live` (its `tenant_setup` check). A Sysdig policy runs only rules of the sources its type holds: a `syscall` rule joins a `falco` policy, an `awscloudtrail` rule an `awscloudtrail` policy, and every other source the policy type of its own name (the source registry of sysdig-1.1). `awscloudtrail_stateful` and `malware` policies hold no Falco rule at all. Sysdig itself refuses such a join with `400 refers to a rule that does not exist`, which deploy reports under this code too: that message also means the rule was deleted meanwhile. An editor running `opentide lsp start` reports it from the tenants' snapshots (`opentide sync sysdig`): at a rule's `configurations.sysdig.policies` item whose policy's type does not fit the block's `source`.

## Example

```text
sysdig_policy_type_mismatch: preflight on tenant sysdig-eu3: policy 102 ('opentide AWS detections') is a 'awscloudtrail' policy, and a 'syscall' rule joins a 'falco' policy; nothing was written. Name a policy of the tenant that has the type the rule's source joins and that Sysdig does not manage, in the block's or the tenant's policies
```

## How to fix

Name a policy of the type the block's `source` joins, or correct the `source`. It concerns a block's own `policies` only: a policy the tenant setup lists is joined only by the rules whose source has its type, and a rule of another type simply does not join it.
