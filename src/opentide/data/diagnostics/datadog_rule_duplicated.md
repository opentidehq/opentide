# datadog_rule_duplicated

More than one of the org's rules holds a rule's `opentide_uuid` tag: deploy cannot tell which one is the rule, and writes nothing.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`) in two cases. Before a create: the rule has no recorded id on the tenant, and the org's custom rules hold several tagged `opentide_uuid:<uuid>` with its uuid (the lookup that `datadog_rule_adopted` reports when it finds one). After a create that went unconfirmed (the create timed out, the connection was reset, or Datadog answered `5xx`): the listing taken after it found several. Either way it records none, and sends nothing.

## Example

```text
datadog_rule_duplicated: 2 Datadog rules on this tenant carry the opentide marker of rule 2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11: abc-def-ghi, jkl-mno-pqr. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In Datadog, delete every rule the message names but one and deploy again: deploy adopts the one left and records its id. Or delete them all and deploy again.
