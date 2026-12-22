# bitdefender_rule_lookup_failed

The tenant's GravityZone rules could not be listed to look the rule up by its opentide marker, so nothing was written.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). Deploy lists the company's custom rules (`getCustomRulesList`) to find the one tagged `opentide:<uuid>` before it creates a rule with no recorded id, or creates again a recorded rule that is gone. The listing failed: GravityZone refused a page with a JSON-RPC error, a page could not be read (an item without an `id` or a `tags` list), or the listing passed 500 pages. Deploy never creates a rule it could not look up, so a copy is never doubled. A refused key stops the tenant instead (`bitdefender_tenant_unauthorized`), as does a tenant that does not answer (`bitdefender_tenant_unreachable`). The failure is kept for the run, so the tenant's other rules fail with it without listing again.

When GravityZone refused a create for its name, or a retried create may have landed, and the listing then fails, the rule keeps that failure (`bitdefender_name_conflict`, `bitdefender_create_unconfirmed`) and this code is a warning before it.

## Example

```text
bitdefender_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000051 by its opentide marker failed, so nothing was written: the GravityZone rules of tenant "gravityzone-eu" could not be listed (getCustomRulesList: error -32000: Server error)
```

## How to fix

Run the deploy again. If it keeps failing, check that the API key may call `getCustomRulesList` (the Incidents API).
