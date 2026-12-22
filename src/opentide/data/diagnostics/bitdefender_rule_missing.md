# bitdefender_rule_missing

The recorded GravityZone rule a disable was sent to is gone.

Severity: warning. Reported by `opentide deploy` under `DISABLEMENT` on a `bitdefender` block (bitdefender-1.0). `updateCustomRule` answered `-32002`. Deploy lists the company's custom rules for one tagged with the rule's opentide marker (`opentide:<uuid>`), leaving out the recorded id and ids bound to other rules. When exactly one is tagged, deploy disables it and records its id (`bitdefender_rule_adopted`), and this warning comes before that adoption. Otherwise nothing exists to disable: deploy creates nothing and forgets the binding.

## Example

```text
bitdefender_rule_missing: the recorded rule no longer exists on the tenant
```

## How to fix

Nothing to do: commit `.opentide/states/deployment/`. Delete rules through a `DELETION` status, not in the console.
