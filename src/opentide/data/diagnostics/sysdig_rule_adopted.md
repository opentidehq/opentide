# sysdig_rule_adopted

A Sysdig rule with no recorded id was found on the tenant by its `opentide_uuid` tag, and adopted: its id is recorded.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`), in every run, when deployment state (and, in a pull or merge request run, the inflight id record) holds no id for the rule on the tenant. Before creating anything, deploy looks the rule up with `GET /api/secure/rules/groups?name=<name>` (the call the name check sends; one a tenant and name per run). A rule of that name is the rule's when its `tags` hold `opentide_uuid:<uuid>` as a whole tag, in exact case, it is not Sysdig's own (`origin`), it is not a tuning (`details.append`), and no other rule's binding names its id. Exactly one rule qualified, so deploy took it as the rule's: it was read, updated when it differed (or disabled, or deleted, as the strategy says), joined to its policies, and its id and name recorded as a create's. A staging run of a pull request whose recorded id was lost therefore updates the rule it created before instead of failing `sysdig_rule_name_taken`. A recorded rule gone from the tenant is looked up the same way before it is created again. So is the new name of a renamed rule, before the replacement creates it: a pull or merge request run that cannot persist state leaves the rule it created unrecorded, so a rerun, and the production run after the merge, take that rule as the new one instead of creating another or failing `sysdig_rule_name_taken`. A tuning is never adopted.

## Example

```text
sysdig_rule_adopted rule_id=20482
```

## How to fix

Nothing to fix. If the rule found is not this rule's (someone copied the tag onto another rule), remove the tag `opentide_uuid:<uuid>` from it in Sysdig Secure, forget its id in `.opentide/states/deployment/<uuid>.json`, and deploy again.
