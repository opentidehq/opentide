# sysdig_create_unconfirmed

A Sysdig rule create got no answer, or a server error, so whether the rule exists is unknown.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Failure handling). A create (`POST /api/secure/rules`) that timed out, whose connection was lost once the request was sent, whose answer could not be read, or that Sysdig answered `5xx` may have created the rule. Deploy never sends it again, which could make two rules, and never lists rules to find it. Nothing is recorded in deployment state.

## Example

```text
sysdig_create_unconfirmed: create rule: HTTP 503: Service Unavailable; Sysdig may have created the rule, so it is not sent again. If it did, the next create of this name fails with sysdig_rule_name_taken: delete that rule in Sysdig, or record its id in deployment state
```

## How to fix

Look for the rule in Sysdig Secure (Policies > Rules). If it is there, record its id in the rule's deployment state, or delete it; then deploy again. If it is not, deploy again. While it is there and unrecorded, the next create fails with `sysdig_rule_name_taken`.
