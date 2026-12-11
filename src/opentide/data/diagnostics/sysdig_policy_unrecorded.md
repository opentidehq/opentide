# sysdig_policy_unrecorded

A runtime policy holds the Sysdig rule, but deployment state does not record it and the block does not name it: deploy leaves it alone.

Severity: warning. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Reconcile). Deployment state records, per rule and tenant, the policies deploy put the rule in. Every deploy joins each policy the block (or the tenant) wants, leaves each recorded policy no longer wanted, and records the wanted ones. A policy that holds the rule and is in neither set was joined by hand in the Sysdig Secure console, or by an opentide release before 1.3.0, which recorded no policies: deploy never takes a rule out of a policy it did not put it in, so the rule keeps running there. For a disabled rule (a `DISABLEMENT` status), the warning says the rule is still active in those policies. The warning names each policy by id and name. A delete or a prune does not report it: it takes the rule out of every policy that holds it. A replacement (a renamed rule, which Sysdig cannot rename) takes the old rule out of every policy that holds it so that it can delete it, and adds the new rule only to the wanted policies: it reports each such policy, whose membership is not carried to the new name.

## Example

```text
sysdig_policy_unrecorded: the rule is also in policies deployment state does not record, which deploy leaves alone: 10150201 ('Legacy runtime policy')
```

## How to fix

If the rule belongs in that policy, add its id to the block's `policies` (or the tenant's): the next deploy records it, and a later change of `policies` that drops it takes the rule out. If it does not, remove the rule from the policy in the Sysdig Secure console. A rule first deployed by an earlier opentide reports every policy it was in other than the wanted ones, once; the next deploy records the wanted ones.
