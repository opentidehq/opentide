# bitdefender_rule_lookup_failed

The tenant's GravityZone rules could not be listed to look the rule up by its opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). Deploy lists the company's custom rules (`getCustomRulesList`) to find the one tagged `opentide:<uuid>` before it creates a rule with no recorded id, or creates again a recorded rule that is gone. The listing failed: GravityZone refused a page with a JSON-RPC error, a page could not be read (an item without an `id` or a `tags` list), the listing passed 500 pages, or it ended short of the `total` GravityZone reports. An adoption whose rule id is not a UUID fails the same way: no marker can name it. Deploy never creates a rule it could not look up, so a copy is never doubled. A refused key stops the tenant instead (`bitdefender_tenant_unauthorized`), as does a tenant that does not answer (`bitdefender_tenant_unreachable`). A listing that failed is not kept: the tenant's next rule lists again.

When GravityZone refused a create for its name, or a retried create may have landed, and the listing then fails, the rule keeps that failure (`bitdefender_name_conflict`, `bitdefender_create_unconfirmed`) and this code is a warning before it.

The same code is reported when GravityZone answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept.

## Example

```text
bitdefender_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000051 by its opentide marker failed, so nothing was written: the GravityZone rules of tenant "gravityzone-eu" could not be listed (getCustomRulesList: error -32000: Server error)
```

## How to fix

Run the deploy again. If it keeps failing, check that the API key may call `getCustomRulesList` (the Incidents API).

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.
