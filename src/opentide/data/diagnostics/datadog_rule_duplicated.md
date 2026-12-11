# datadog_rule_duplicated

A Datadog create went unconfirmed, and more than one of the org's rules holds the rule's uuid tag.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The create timed out, the connection was reset, or Datadog answered `5xx`. Deploy then listed the org's custom rules and found several tagged `opentide_uuid:<uuid>` with the rule's uuid, so it cannot tell which one is the rule. It records none, and sends nothing again.

## Example

```text
datadog_rule_duplicated: the create of 'Okta brute force followed by a successful login' was not confirmed, and the org's rules hold 2 tagged opentide_uuid:2b0d7c1e-0b55-4f0e-9d0b-3c0f2a8f9a11: abc-def-ghi, jkl-mno-pqr. Delete all but one in Datadog and record its id in .opentide/states/deployment/, or delete them all and deploy again
```

## How to fix

In Datadog, delete every rule the message names but one, and record that one's id under `platforms.datadog.<tenant>` in `.opentide/states/deployment/<uuid>.json`. Or delete them all and deploy again.
