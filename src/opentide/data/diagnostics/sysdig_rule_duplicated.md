# sysdig_rule_duplicated

More than one rule on the Sysdig tenant carries a rule's `opentide_uuid` tag: deploy cannot tell which one is the rule, and writes nothing.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`) for a rule with no recorded id on the tenant (or a recorded rule gone from it, or a renamed rule under its new name): the lookup by name (`GET /api/secure/rules/groups?name=<name>`) found several custom rules of that name, none a tuning, that hold the tag `opentide_uuid:<uuid>`. Sysdig keeps custom rule names unique, so this is a tenant where it did not, or two rules that carry one marker. Deploy records none of them, sends nothing, and the error's `ids` field lists them.

## Example

```text
sysdig_rule_duplicated: 2 Sysdig rules on this tenant carry the opentide marker of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11: 20482, 20511. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In Sysdig Secure, delete every rule the message names but one (take it out of its policies first) and deploy again: deploy adopts the one left and records its id. Or delete them all and deploy again.
