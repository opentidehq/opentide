# sysdig_rule_lookup_failed

Looking up a Sysdig rule by its name and `opentide_uuid` tag failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`) for a rule with no recorded id on the tenant, a recorded rule gone from it, or a renamed rule before its new name is created. Deploy looks the rule up before it creates it (`sysdig_rule_adopted`), with `GET /api/secure/rules/groups?name=<name>`. The request was refused (a non-2xx answer other than a refused token), or its answer is not a list of objects that each have an `id` and a `tags` list. Deploy never reads a failed lookup as "no rule holds the tag": a create then could make a second copy of a rule an earlier run made. The rule fails and nothing is written.

Every retire sends the same lookup before a rule that is not a tuning leaves its policies (sysdig-1.25, Retire one rule): a delete (`DELETION`, `--prune`), the old rule of a replacement, and `opentide deploy retire-staging`'s staging copies. A retire needs no `tags`: the lookup fails when it is refused, or its answer is not a list of objects that each have an `id`, or a rule's `name` is not text. A lookup that lists no rule with the retired id finds the rule already gone, and counts it as retired, only when no read found the rule (the old rule of a pending replacement, which is not read). After a read that found it (a delete, a `--prune`, `retire-staging`), the read and the lookup disagree: that fails with this code, its message saying the lookup does not list the rule. On a failure the rule is not taken out of its policies or deleted, and its id stays in deployment state. On a replacement the old rule stays pending (`replaces`), and the run reports `sysdig_deploy_partial` with this code as its cause, since the new rule was already created; while it is pending, the new rule gets no later update until the lookup answers and the old name is the old rule's alone. In `retire-staging` the entry fails with `staging_retire_failed`, and the record keeps the entry for the next run.

The same code is reported when Sysdig answers that the recorded rule does not exist, yet still lists it, under its name or the one it was deployed under. A tuning is checked too. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept. On a delete, the same answer is `sysdig_request_failed`, and the id is kept too.

## Example

```text
sysdig_rule_lookup_failed: the lookup of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11 by its opentide marker failed, so nothing was written: look up rule name 'Terminal shell in container': HTTP 500: boom
```

## How to fix

Read the lookup's error at the end of the message. A rate limit passes: deploy again. Check that the token's role can read rules. Once the lookup answers, deploy again.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.
