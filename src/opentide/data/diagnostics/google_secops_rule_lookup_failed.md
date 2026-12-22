# google_secops_rule_lookup_failed

The instance's Google SecOps rules could not be listed to look the rule up by its opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0).

Deploy lists the instance's rules (`GET rules?view=FULL`) to find the one whose `meta:` holds `opentide_uuid = "<uuid>"`. It does so before it creates a rule with no binding, and before it creates again a recorded rule that answered `404`. The listing failed, for one of these reasons:

- Google refused a page;
- a page could not be read (a rule whose `name` does not end with a `ru_` id, or that has no `text`);
- a page token repeated;
- the listing passed its page limit.

Deploy never creates a rule it could not look up, so a copy is never doubled. Credentials the instance refuses, or an instance that cannot be reached, stop the tenant instead (`google_secops_tenant_unauthorized`, `google_secops_tenant_unreachable`). The failure is kept for the run, so the tenant's other rules fail with it and do not list again.

## Example

```text
google_secops_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000061 by its opentide marker failed, so nothing was written: the rules of the instance could not be listed (GET rules: HTTP 500 INTERNAL: backend error)
```

## How to fix

Run the deploy again. If it keeps failing, check that the credentials may list rules (`chronicle.rules.list`).
