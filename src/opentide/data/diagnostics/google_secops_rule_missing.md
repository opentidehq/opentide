# google_secops_rule_missing

The Google SecOps rule a binding names no longer exists, and the rule is being retired.

Severity: warning. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Under `DISABLEMENT`, reading or updating the recorded rule answered 404. Under `DELETION`, its `DELETE`, or the archive's read and writes, answered `404` with `NOT_FOUND` in Google's error envelope, and the rule's row is `skipped`, `already gone from the tenant`. Deploy created nothing and removed the binding. An instance or location that does not exist may answer `NOT_FOUND` too, and reads the same; a `404` without Google's `NOT_FOUND` (a proxy's page, an endpoint that is not the Chronicle API) is not this warning: it fails the rule and keeps the binding.

## Example

```text
google_secops_rule_missing: the recorded rule no longer exists on the instance; its id is removed
```

## How to fix

Nothing to do: commit `.opentide/states/deployment/`. If every rule of a tenant reports it, check that tenant's `project`, `location` and `instance`.
