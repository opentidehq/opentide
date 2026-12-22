# google_secops_rule_missing

The Google SecOps rule a binding names no longer exists, and the rule is being retired.

Severity: warning. Reported by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Under `DELETION`, its `DELETE`, or the archive's read and writes, answered `404` with `NOT_FOUND` in Google's error envelope, and the instance's rule list (`GET rules`, every page) answered without the rule; the rule's row is `skipped`, `already gone from the tenant`. Deploy created nothing and removed the binding. Under `DISABLEMENT`, reading or updating the recorded rule answered 404: deploy creates nothing, removes the binding and raises this warning. `opentide deploy` then looks the rule up by its `opentide_uuid`: it disables the one rule found (`google_secops_rule_adopted`) and records its id, or, when none carries it, skips the rule with `external_id_missing`. A project, location or instance that does not exist answers `NOT_FOUND` too, and its rule list fails: that is not this warning, nor a list that still names the rule, nor a `404` without Google's `NOT_FOUND` (a proxy's page, an endpoint that is not the Chronicle API). Each fails the rule and keeps the binding.

## Example

```text
google_secops_rule_missing: the recorded rule no longer exists on the instance; its id is removed
```

## How to fix

Nothing to do: commit `.opentide/states/deployment/`. If every rule of a tenant reports it, check that tenant's `project`, `location` and `instance`.
