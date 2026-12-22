# bitdefender_rule_recreated

The recorded GravityZone rule was gone, so it was created again.

Severity: warning. Raised by the Bitdefender connector's own `deploy_rule` (the SDK) when `updateCustomRule` answers `-32002` (resource not found), meaning someone deleted the rule in the console. The connector creates the rule again and replaces the id.

`opentide deploy` does not raise this code. It first looks the rule up by its opentide marker (`opentide:<uuid>`) and adopts the one rule that carries it (`bitdefender_rule_adopted`). Only when none does is the rule created again, and the row is then noted `recreated: missing on tenant`.

## Example

```text
bitdefender_rule_recreated: the recorded rule no longer exists on the tenant; creating it again
```

## How to fix

Commit the updated deployment state. Delete rules through a `DELETION` status, not in the console.
