# datadog_rule_lookup_failed

Listing the org's rules to find a Datadog rule by its `opentide_uuid` tag failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`) for a rule with no recorded id on the tenant, or a recorded rule gone from it. Deploy looks the rule up by its tag before it creates it (`datadog_rule_adopted`), with `GET /api/v2/security_monitoring/rules`, every page of 100. The listing was refused (a non-2xx answer other than a refused key), stayed rate limited, answered something that is not a list of rules, or held more than 100 000 rules. Deploy never reads a failed listing as "no rule holds the tag", so the rule fails and nothing is written: a create then could make a second copy of a rule an earlier run made.

The same code is reported when Datadog answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept. On a delete or a disable, the same answer is `datadog_request_failed`, and the id is kept too.

## Example

```text
datadog_rule_lookup_failed: the lookup of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11 by its opentide marker failed, so nothing was written: listing the org's rules to find the rule tagged opentide_uuid:2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11 failed, so it is not known whether Datadog already holds it; nothing was created: GET /api/v2/security_monitoring/rules?page%5Bsize%5D=100&page%5Bnumber%5D=0: HTTP 400
```

## How to fix

Read the listing's error at the end of the message. A rate limit passes: deploy again. Check that the application key can read detection rules (`security_monitoring_rules_read`). Once the listing answers, deploy again.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.
