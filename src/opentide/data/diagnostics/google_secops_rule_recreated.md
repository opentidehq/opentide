# google_secops_rule_recreated

The Google SecOps rule a binding names no longer exists, so it was created again.

Severity: warning. Raised when reading or updating the recorded rule answers 404 (google-secops-1.0, Errors). `opentide deploy` first lists the instance's rules for one whose `meta:` holds the rule's `opentide_uuid`, leaving out the recorded id and ids bound to other rules. One found is adopted instead (`google_secops_rule_adopted`, not this warning). When none is, the rule is verified and created again, the binding is replaced with the new id, and this warning is raised. A request that names no rule UUID (the SDK's `deploy_rule`) creates it again without the lookup. Detections of the old rule are not carried over.

## Example

```text
google_secops_rule_recreated: the recorded rule no longer exists on the instance; creating it again
```

## How to fix

Nothing to do: commit `.opentide/states/deployment/` with the new id. Find out who deleted the rule if that was not intended.
