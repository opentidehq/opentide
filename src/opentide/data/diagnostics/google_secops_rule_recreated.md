# google_secops_rule_recreated

The Google SecOps rule a binding names no longer exists, so it was created again.

Severity: warning. Raised by the Google SecOps connector when reading or updating the recorded rule answers 404 for a request that names no rule UUID (the SDK's `deploy_rule`, among others). The connector verifies and creates the rule again, and replaces the binding with the new id. Detections of the old rule are not carried over.

`opentide deploy` does not raise this code. It first lists the instance's rules for one whose `meta:` holds the rule's `opentide_uuid`, and adopts it (`google_secops_rule_adopted`). Only when none does is the rule created again, and its row is then noted `recreated: missing on tenant`.

## Example

```text
google_secops_rule_recreated: the recorded rule no longer exists on the instance; creating it again
```

## How to fix

Nothing to do: commit `.opentide/states/deployment/` with the new id. Find out who deleted the rule if that was not intended.
