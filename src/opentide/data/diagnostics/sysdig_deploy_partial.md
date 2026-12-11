# sysdig_deploy_partial

Some of a Sysdig rule's writes landed and some did not.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Diagnostics). A deploy writes a rule in steps: create or update the rule, then join or leave each policy. When a later step fails, the earlier ones stay on the tenant: a rule created but in no policy, or updated but not joined. A token the tenant refuses, or a tenant that stops answering, after a write landed is reported here too, its `cause` `sysdig_tenant_unauthorized` or `sysdig_tenant_unreachable`, so the write is not lost from the report; the tenant stops at its next rule. The message lists what was applied and what was not, and the failure's `cause` field is the code of the step that failed (`sysdig_policy_write_conflict`, `sysdig_request_failed`, ...). A rule created keeps its id in deployment state, so the next deploy finishes the steps that did not land.

## Example

```text
sysdig_deploy_partial: applied: rule 20482 created; not applied (sysdig_policy_write_conflict): update policy 'opentide runtime detections': adding rule 'Shell in container' did not hold after a retry (the policy read back without it): the policy is being changed on the tenant meanwhile; deploy again; the next deploy finishes it
```

## How to fix

Fix what the cause names, then deploy again: the rule is updated (or left as it is) and its policies joined. Until then a rule in no policy does not run.
