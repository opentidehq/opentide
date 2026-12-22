# exabeam_rule_duplicated

More than one rule of the tenant carries a rule's `opentide:` marker: deploy cannot tell which one is the rule, and writes nothing.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (`platform::exabeam::1.0`) for a rule with no recorded id on the tenant, or a recorded rule whose `PUT` answered `404`. The tenant's rule listing (`GET /correlation-rules/v2/rules`, unfiltered) held several rules whose `description` ends with the line `opentide: <uuid>` with the rule's uuid (the lookup that `exabeam_rule_adopted` reports when it finds one). Deploy records none, and sends nothing: the rule fails, naming every id.

## Example

```text
exabeam_rule_duplicated: 2 Exabeam rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000071: 7a1b2c3d-0000-4000-8000-00000000000a, 7a1b2c3d-0000-4000-8000-00000000000b. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In the Exabeam console, delete every rule the message names but one and deploy again: deploy adopts the one left and records its id. Or delete them all and deploy again.
