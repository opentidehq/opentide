# sysdig_rule_in_use

Sysdig refused to delete a rule a runtime policy still holds.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`). Sysdig refuses to delete a rule that a policy holds (`400`, `still being used by policies`), so deploy first takes the rule out of every policy of the tenant's policy list that holds it, then deletes it. The refusal means a policy took the rule after deploy listed the policies. Deployment state is kept as it was before that delete, so the next deploy tries again.

## Example

```text
sysdig_rule_in_use: delete rule 10188574: a policy still holds the rule (HTTP 400: Rule is still being used by policies): a policy joined it after the policies were listed; deploy again
```

## How to fix

Deploy again: the next run lists the policies afresh and takes the rule out of the one that joined it. If it keeps failing, something adds the rule back to a policy (the console, Terraform, another deploy); stop it first.
