# google_secops_rule_duplicated

Several Google SecOps rules carry the rule's opentide marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Deploy looked the rule up by its `opentide_uuid` meta entry, either because the rule has no binding or because its recorded rule answered `404`. More than one of the instance's rules held it. Nothing was written. The error's `ids` field lists them.

## Example

```text
google_secops_rule_duplicated: 2 Google SecOps rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000061: ru_…b1, ru_…b2. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In Google SecOps (Detection, Rules), archive or delete every rule the message names but one, or all of them. Then deploy again.
