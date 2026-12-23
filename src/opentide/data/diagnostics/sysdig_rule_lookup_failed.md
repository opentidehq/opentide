# sysdig_rule_lookup_failed

Looking up a Sysdig rule by its name and `opentide_uuid` tag failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`) for a rule with no recorded id on the tenant, a recorded rule gone from it, or a renamed rule before its new name is created. Deploy looks the rule up before it creates it (`sysdig_rule_adopted`), with `GET /api/secure/rules/groups?name=<name>`. The request was refused (a non-2xx answer other than a refused token), or its answer is not a list of objects that each have an `id` and a `tags` list. Deploy never reads a failed lookup as "no rule holds the tag": a create then could make a second copy of a rule an earlier run made. The rule fails and nothing is written.

Every retire sends the same lookup before a rule that is not a tuning leaves its policies (sysdig-1.23, Retire one rule): a delete (`DELETION`, `--prune`), the old rule of a replacement, and `opentide deploy retire-staging`'s staging copies. A failed lookup fails the rule with nothing written. Its id stays in deployment state, or, for a replacement, the old rule stays pending (`replaces`). In `retire-staging` the entry fails with `staging_retire_failed`, and the record keeps the entry for the next run.

## Example

```text
sysdig_rule_lookup_failed: the lookup of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11 by its opentide marker failed, so nothing was written: look up rule name 'Terminal shell in container': HTTP 500: boom
```

## How to fix

Read the lookup's error at the end of the message. A rate limit passes: deploy again. Check that the token's role can read rules. Once the lookup answers, deploy again.
