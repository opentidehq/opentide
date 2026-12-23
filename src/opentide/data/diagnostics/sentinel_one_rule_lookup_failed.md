# sentinel_one_rule_lookup_failed

The tenant's SentinelOne rules could not be looked up by the rule's opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `sentinel_one` block (sentinel-one-1.0).

Deploy lists the STAR rules of the scope it writes into, the site if the tenant names one, else the account (`GET /web/api/v2.1/cloud-detection/rules`, every page) to find the one whose description ends with `opentide: <uuid>`; a rule of another scope is left out. It does so before it creates a rule with no recorded id, and when the recorded rule is gone. The listing failed, for one of these reasons:

- SentinelOne answered a page with a status other than 2xx (a `401` stops the tenant instead);
- a page could not be read (no `data` list, a non-empty `errors`, no `pagination` object, a rule with no readable `id`, or a `nextCursor` that is neither text nor `null`);
- a cursor repeated;
- the listing still had a next cursor after 100 pages;
- it ended short of the `pagination.totalItems` SentinelOne counts (a rule deleted while the pages were read does this too).

The same code is reported when:

- the adoption's rule id is not a UUID: it "is not a UUID, so no marker can name it";
- the ids other rules bind on the tenant are not known, so a rule carrying the marker could be another rule's;
- a rule found by its marker answered not found when the request was sent to it.

Deploy never creates a rule it could not look up, so a copy is never doubled. A refused API token (`401`) stops the tenant instead (`sentinel_one_unauthorized`), as does a tenant that does not answer (`tenant_unreachable`, `tenant_timeout`). A listing that failed is not kept: the tenant's next rule lists again.

The same code is reported when SentinelOne answers that the recorded rule does not exist, yet still lists it (in any scope or group the token reads). A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept.

## Example

```text
sentinel_one_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000051 by its opentide marker failed, so nothing was written: the SentinelOne STAR rules of tenant "s1-eu" could not be listed (SentinelOne refused the listing of the STAR rules on s1-eu (HTTP 500))
```

## How to fix

Run the deploy again. If it keeps failing, check that the API token may list the STAR rules of the site or account.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.
