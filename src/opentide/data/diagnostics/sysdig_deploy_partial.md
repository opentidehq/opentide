# sysdig_deploy_partial

A Sysdig rule's replacement stopped after its new rule was created; the next deploy finishes it.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`) whose rule is being replaced: Sysdig keeps a rule's name on update, so a renamed rule is created under the new name, joins its policies (each read back), and only then is the old rule taken out of every policy that holds it and deleted. When a step after the create fails, the message names the steps done and those not done, then the step's own code and message. Deployment state records the new rule's id with the old one as `replaces`, and the next deploy finishes the replacement before anything else. The old rule leaves its policies only after every join of the new one has landed, so the detection keeps running in at least one of the two rules at every step.

## Example

```text
sysdig_deploy_partial: replace rule 10188574 ('Terminal shell in container') with a rule named 'Terminal shell in a container': done: create rule 10190011, add rule 10190011 to policy 'opentide detections' (10105700); not done: remove 'Terminal shell in container' from the policies that hold it, delete rule 10188574; the next deploy finishes the replacement: sysdig_policy_write_conflict: update policy 'opentide detections (2)': removing rule 'Terminal shell in container' did not hold after a retry (the policy read back without it): the policy is being changed on the tenant meanwhile; deploy again
```

## How to fix

Fix what the step's own code reports, commit deployment state (it holds the pending replacement), and deploy again: the next deploy joins whatever policy still lacks the new rule, then retires the old one.
