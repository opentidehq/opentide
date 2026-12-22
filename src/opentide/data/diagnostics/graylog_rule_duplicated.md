# graylog_rule_duplicated

More than one of the tenant's event definitions carries a rule's opentide marker: deploy cannot tell which one is the rule, and writes nothing.

Severity: error. Reported by `opentide deploy` on a `graylog` block (`platform::graylog::1.0`) for a rule with no recorded id on the tenant, or whose recorded definition is gone. The listing of the tenant's definitions found several holding the marker: the tag `opentide.<uuid>` or the description's last line `opentide: <uuid>` on 7.2 and later (a tag on one definition and the line on another are two), the line before 7.2. One definition holding both is one. Deploy records no id, and sends nothing.

## Example

```text
graylog_rule_duplicated: 2 Graylog rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000060: 65f1c0de2a3b4c5d6e7f0001, 65f1c0de2a3b4c5d6e7f0002. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In Graylog, delete every definition the message names but one and deploy again: deploy adopts the one left and records its id. Or delete them all and deploy again.
