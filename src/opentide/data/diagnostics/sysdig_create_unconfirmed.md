# sysdig_create_unconfirmed

A Sysdig rule create got no answer, or a server error, so whether the rule exists is unknown.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Failure handling). A create (`POST /api/secure/rules`) that timed out, whose connection was lost once the request was sent, whose answer could not be read, or that Sysdig answered `5xx` may have created the rule. Deploy never sends it again, which could make two rules. The lookup by name that came before the create is kept for the run and cannot see the rule, so the rule fails in this run and nothing is recorded in deployment state. The next run's lookup finds the rule by the `opentide_uuid` tag the create sent and adopts it (`sysdig_rule_adopted`). A tuning carries no tag and is not adopted: its next create is `sysdig_rule_name_taken`.

## Example

```text
sysdig_create_unconfirmed: create rule: HTTP 503: Service Unavailable; Sysdig may have created the rule, so it is not sent again (the lookup before the create cannot see it). If it did, the next deploy finds it by its opentide marker tag and adopts it: there is nothing to delete or record by hand
```

## How to fix

Deploy again: the lookup finds a rule the create made by its `opentide_uuid` tag and adopts it, and creates the rule when there is none. Nothing is deleted or recorded by hand. A tuning that was created has no tag: find it in Sysdig Secure (Policies > Rules), record its id in the rule's deployment state or delete it, then deploy again.
