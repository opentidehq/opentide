# crowdstrike_rule_lookup_failed

The tenant's CrowdStrike rules could not be looked up by the rule's opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `crowdstrike` block (crowdstrike-1.0).

Deploy lists the tenant's correlation rules: the rule ids, 100 at a time (`GET queries/rules/v1`), then the rules themselves (`GET entities/rules/v1`) to find the one whose description ends with `opentide: <uuid>`. It does so before it creates a rule with no recorded id, and when the recorded rule is gone. The listing failed, for one of these reasons:

- CrowdStrike answered a request with a status other than 2xx;
- an answer could not be read (no `resources` list, or a rule with no `rule_id`);
- a read of the rules lacked an id that was asked for;
- the listing named no `meta.pagination.total`, or a negative one;
- a page of ids ended short of that total;
- the listing was not at its end after 100 pages.

The same code is reported when:

- the adoption's rule id is not a UUID: it "is not a UUID, so no marker can name it";
- the ids other rules bind on the tenant are not known, so a rule carrying the marker could be another rule's;
- a rule found by its marker answered not found when the request was sent to it.

Deploy never creates a rule it could not look up, so a copy is never doubled. Credentials the tenant refuses (the sign-in, or a `401` for a new token too) stop the tenant instead (`authentication_failed`), as does a tenant that does not answer (`tenant_unreachable`, `tenant_timeout`). A listing that failed is not kept: the tenant's next rule lists again.

The same code is reported when CrowdStrike answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept.

## Example

```text
crowdstrike_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000051 by its opentide marker failed, so nothing was written: the CrowdStrike correlation rules of tenant "falcon-eu" could not be listed (Was not able to list rules (listing the correlation rule ids) against tenant falcon-eu - Error Code 500)
```

## How to fix

Run the deploy again. If it keeps failing, check that the API client may read correlation rules.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.
