# datadog_create_confirmed

A Datadog create went unconfirmed, and the org's rules held the rule it made: its id is recorded.

Severity: warning. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The create timed out, the connection was reset, or Datadog answered `5xx`. Deploy then listed the org's custom rules and found exactly one tagged `opentide_uuid:<uuid>` with the rule's uuid, so it recorded that rule's id as the create's, and sent nothing again.

## Example

```text
datadog_create_confirmed: the create of 'Okta brute force followed by a successful login' was not confirmed, and the org's rules hold one tagged opentide_uuid:2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11: Datadog rule abc-def-ghi, whose id is recorded
```

## How to fix

Nothing to fix: commit the updated `.opentide/states/deployment/` shard. The next deploy compares the recorded rule with the block and updates it if they differ.
