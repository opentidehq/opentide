# google_secops_rule_lookup_failed

The instance's Google SecOps rules could not be listed to look the rule up by its opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0).

Deploy lists the instance's rules (`GET rules?view=FULL`) to find the one whose `meta:` holds `opentide_uuid = "<uuid>"`. It does so before it creates a rule with no binding, and before it creates again a recorded rule that answered `404`. The listing failed, for one of these reasons:

- Google refused a page;
- a page could not be read (a rule with no `name`, a `name` that ends with a malformed `ru_` id, a rule with no `text`, or a `nextPageToken` that is not text); a rule whose id is not a `ru_` one is left out, not a failure;
- a page token repeated;
- the listing passed its page limit.

An adoption whose rule id is not a UUID fails the same way: no marker can name it.

Deploy never creates a rule it could not look up, so a copy is never doubled. Credentials the instance refuses, or an instance that cannot be reached, stop the tenant instead (`google_secops_tenant_unauthorized`, `google_secops_tenant_unreachable`). A listing that failed is not kept: the tenant's next rule lists again.

The same code is reported when Google answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept. On a delete, the same answer is `google_secops_request_failed`, and the id is kept too.

## Example

```text
google_secops_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000061 by its opentide marker failed, so nothing was written: the rules of the instance could not be listed (GET rules: HTTP 500 INTERNAL: backend error)
```

## How to fix

Run the deploy again. If it keeps failing, check that the credentials may list rules (`chronicle.rules.list`).

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.
