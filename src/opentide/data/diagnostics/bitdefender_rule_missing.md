# bitdefender_rule_missing

The recorded GravityZone rule is gone: another rule that carries its opentide marker was adopted, or, under `DISABLEMENT`, its id was removed.

Severity: warning. Reported by `opentide deploy` on a `bitdefender` block (bitdefender-1.0). `updateCustomRule` answered `-32002`. Deploy lists the company's custom rules for one tagged with the rule's opentide marker (`opentide:<uuid>`), other than the recorded id. When exactly one is, deploy updates it and records its id (`bitdefender_rule_adopted`). Otherwise, under `DISABLEMENT`, nothing exists to disable, so deploy creates nothing and forgets the binding; under any other status the rule is created again (`bitdefender_rule_recreated`).

## Example

```text
bitdefender_rule_missing: the recorded rule no longer exists on the tenant; its id is removed
bitdefender_rule_missing: the recorded rule no longer exists on the tenant; rule 6372b7a3897aaa77ee021650 carries its opentide marker and is adopted
```

## How to fix

Commit the updated deployment state.
