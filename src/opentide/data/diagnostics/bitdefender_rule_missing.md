# bitdefender_rule_missing

The recorded GravityZone rule a disable was sent to is gone, so its id was removed.

Severity: warning. Raised under `DISABLEMENT` when `updateCustomRule` answers `-32002` (bitdefender-1.0, Errors): nothing exists to disable, so deploy creates nothing and forgets the binding. `opentide deploy` then looks the rule up by its opentide marker (`opentide:<uuid>`), leaving out the recorded id and ids bound to other rules: it disables the one rule that carries it (`bitdefender_rule_adopted`) and records its id, or, when none does, skips the rule with `external_id_missing`.

## Example

```text
bitdefender_rule_missing: the recorded rule no longer exists on the tenant; its id is removed
```

## How to fix

Nothing to do: commit `.opentide/states/deployment/`. Delete rules through a `DELETION` status, not in the console.
