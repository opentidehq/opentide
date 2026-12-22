# crowdstrike_rule_duplicated

Several CrowdStrike rules carry the rule's opentide marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `crowdstrike` block (crowdstrike-1.0). Deploy looked the rule up by its `opentide: <uuid>` description line (a rule with no recorded id, or a recorded rule that is gone) and more than one of the tenant's correlation rules held it. Nothing was written; the error's `ids` field lists them.

## Example

```text
crowdstrike_rule_duplicated: 2 CrowdStrike rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000051: 0a1b2c3d4e5f40718293a4b5c6d7e8f1, 0a1b2c3d4e5f40718293a4b5c6d7e8f2. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In the Falcon console, delete every rule the message names but one, or all of them, and deploy again.
