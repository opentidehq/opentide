# sentinel_one_rule_duplicated

Several SentinelOne rules carry the rule's opentide marker, so deploy cannot tell which one is the rule.

Severity: error. Reported by `opentide deploy` on a `sentinel_one` block (sentinel-one-1.0). Deploy looked the rule up by its `opentide: <uuid>` description line (a rule with no recorded id, or a recorded rule that is gone) and more than one of the STAR rules of the tenant's site or account held it. Nothing was written; the error's `ids` field lists them.

## Example

```text
sentinel_one_rule_duplicated: 2 SentinelOne rules on this tenant carry the opentide marker of rule 00000000-0000-4000-8003-000000000051: 1234567890123456781, 1234567890123456782. Nothing was written. Delete all but one of them, or all of them, and deploy again.
```

## How to fix

In the SentinelOne console, delete every rule the message names but one, or all of them, and deploy again.
