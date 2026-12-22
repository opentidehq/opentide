# bitdefender_rule_duplicated

Several GravityZone rules carry the rule's opentide marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). Deploy looked the rule up by its `opentide:<uuid>` tag (a rule with no recorded id, a create refused for its name, or a recorded rule that is gone) and more than one of the company's custom rules held it. Nothing was written; the error's `ids` field lists them.

## Example

```text
bitdefender_rule_duplicated: 2 GravityZone rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000051: 6372b7a3897aaa77ee021650, 6372b7a3897aaa77ee021651. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In the GravityZone console (Incidents, Custom rules), delete every rule the message names but one, or all of them, and deploy again.
