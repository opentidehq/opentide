# sysdig_policy_unrecorded

A runtime policy holds the Sysdig rule though deploy did not add it there.

Severity: warning. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`) when a policy holds the rule by hand (or from an earlier opentide) and is not one of the block's policies. A replacement (a renamed rule) takes the old rule out of every policy that holds it so that it can delete it, but adds the new rule only to the block's policies: a membership deploy did not make is not carried to the new name, and the warning names each such policy.

## Example

```text
sysdig_policy_unrecorded: policy 'SOC on-call' (10105712) held the old rule 'Terminal shell in container', which deployment state does not record for this block: the rule 'Terminal shell in a container' was not added to it
```

## How to fix

If the rule should run in that policy, add the policy's id to the block's `policies` (or the tenant's) and deploy again; otherwise nothing is needed.
