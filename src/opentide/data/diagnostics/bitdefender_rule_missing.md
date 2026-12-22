# bitdefender_rule_missing

The recorded GravityZone rule a disable was sent to is gone, so its id was removed.

Severity: warning. Raised by the Bitdefender connector's own `deploy_rule` (the SDK) under `DISABLEMENT`, when `updateCustomRule` answers `-32002`: nothing exists to disable, so the connector creates nothing and forgets the binding.

`opentide deploy` does not raise this code. It first looks the rule up by its opentide marker (`opentide:<uuid>`), leaving out the recorded id and ids bound to other rules, and disables the one rule that carries it (`bitdefender_rule_adopted`). When none does, the rule is skipped with `external_id_missing` and its binding is forgotten.

## Example

```text
bitdefender_rule_missing: the recorded rule no longer exists on the tenant; its id is removed
```

## How to fix

Nothing to do: commit `.opentide/states/deployment/`. Delete rules through a `DELETION` status, not in the console.
