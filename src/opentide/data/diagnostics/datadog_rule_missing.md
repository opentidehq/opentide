# datadog_rule_missing

The rule a deployment state names no longer exists on the Datadog tenant.

Severity: warning. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). Under a DELETION or a DISABLEMENT status, the stored id's read answered `isDeleted: true`, or a `404` (to the read, the update or the `DELETE`) that the org's custom rules, listed after it (`GET /api/v2/security_monitoring/rules`, every page), confirm: the complete listing lacks the id. There is nothing to delete or disable, so the id is removed from the deployment state. A `404` the listing does not confirm (it still holds the id, or a page fails) is not this warning: Datadog's `404` body does not name the rule, so it may be a route's, and the rule fails (`datadog_request_failed`) and keeps its id.

## Example

```text
datadog_rule_missing: Datadog rule abc-def-ghi no longer exists on the tenant; its id is removed
```

## How to fix

Nothing to do; commit the updated `.opentide/states/deployment/` shard.
