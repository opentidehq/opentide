# harfanglab_rule_duplicated

Several HarfangLab YARA files carry the rule's marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `harfanglab` block with a `yara` rule (harfanglab-1.0). Deploy looked the rule's file up by its meta `id = "<uuid>"` (a rule with no recorded id, or a recorded file that is gone) and more than one file of the tenant's YARA source held it. Nothing was written; the error's `ids` field lists them.

## Example

```text
harfanglab_rule_duplicated: 2 HarfangLab rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000061: 41, 42. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In the HarfangLab console, delete every YARA file the message names but one, or all of them, and deploy again.
