# bitdefender_name_conflict

GravityZone refused a create because a rule with the same name exists in the company.

Severity: error. Reported by `opentide deploy` on a `bitdefender` tenant. GravityZone names are unique per company. Deploy then lists the company's custom rules and adopts the one rule of them that carries the rule's opentide marker (`opentide:<uuid>`, `bitdefender_rule_adopted`): a rule it created whose id it did not keep. This code means none carries it, so the rule of that name is not one opentide created for this rule, and is not adopted. `opentide validate` reports two opentide rules with one GravityZone name as `bitdefender_name_duplicate`; this code is a rule created outside opentide, or by another workspace.

## Example

```yaml
name: Office application spawns encoded PowerShell   # a console rule has this name
configurations:
  bitdefender:
    status: PRODUCTION
```

## How to fix

Set a distinct `configurations.bitdefender.name`, or delete the other rule in the console. To take over a rule made in the console, record its id in the rule's deployment state shard.
