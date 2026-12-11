# sysdig_rule_in_use

Sysdig refused to delete a rule because a runtime policy still holds it.

Severity: error. Reported by `opentide deploy` on a `sysdig` block with a `DELETION` status, by `opentide deploy --prune` for a rule whose file is gone, and as the `cause` of [`sysdig_deploy_partial`](#sysdig_deploy_partial) when a replacement retires a renamed rule's old one (sysdig-1.1, Delete and prune, Replacement). Sysdig refuses to delete a rule a policy holds (`400`, `still being used by policies`), so before the delete, deploy takes the rule out of every policy whose rule names hold it, recorded in deployment state or not, from the policy listing it read at the start of the tenant's run. A policy that joined the rule after that listing (someone in the console, Terraform, another deploy) still holds it, and the delete is refused. The rule stays on the tenant and its id stays in deployment state; in a replacement, the old rule stays pending (`replaces`), and the next deploy retires it again.

## Example

```text
sysdig_rule_in_use: delete rule 10188564: a policy still holds the rule (HTTP 400: Rule is still being used by policies: Runtime policy): it joined the rule after the policies were read; deploy again
```

## How to fix

Deploy again: the next run lists the policies afresh and takes the rule out of the one that joined it. If it keeps failing, something keeps adding the rule to a policy; stop it first.
