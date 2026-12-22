# bitdefender_rule_recreated

The recorded GravityZone rule was gone, so it was created again.

Severity: warning. Raised when `updateCustomRule` answers `-32002` (resource not found), meaning someone deleted the rule in the console (bitdefender-1.0, Errors). `opentide deploy` first looks the rule up by its opentide marker (`opentide:<uuid>`), leaving out the recorded id and ids bound to other rules. The one rule found is adopted instead (`bitdefender_rule_adopted`, not this warning). When none carries it, the rule is created again, the id is replaced, and this warning is raised. A request that names no rule UUID (the SDK's `deploy_rule`) creates it again without the lookup.

## Example

```text
bitdefender_rule_recreated: the recorded rule no longer exists on the tenant; creating it again
```

## How to fix

Commit the updated deployment state. Delete rules through a `DELETION` status, not in the console.
