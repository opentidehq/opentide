# datadog_third_party_cases_kept

A Datadog rule that is no longer `third_party` still holds its old third-party cases.

Severity: warning. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The rule on the tenant has third-party cases, and the block's `detection.method` is now another one. Datadog refuses an update that sends both kinds of cases, so deploy leaves the old ones out, and an update keeps what it leaves out. The warning says that the rule Datadog answered still has them, or that Datadog refused the update with a `400` (the rule then also fails).

## Example

```text
datadog_third_party_cases_kept: Datadog rule abc-def-ghi was updated, and still holds its old third-party cases. To replace it, deploy the rule once with a DELETION status, then with its own status again: Datadog then creates it under a new id
```

## How to fix

Replace the rule: deploy it once with a DELETION status, then with its own status again. The rule detects nothing between the two deploys, and the new rule has a new Datadog id, so earlier signals stay with the old one.
