# exabeam_rule_missing

A rule to disable or delete was already gone from Exabeam, so its id was removed.

Severity: warning. Reported by `opentide deploy` on an `exabeam` block (exabeam-1.0). Under `DISABLEMENT`, the `PUT` answered `404`. Under `DELETION`, the `DELETE` did, and the tenant's rule list (`GET /correlation-rules/v2/rules`, unfiltered) holds no rule of the recorded id; the rule's row is `skipped`, `already gone from the tenant`. Deploy creates nothing and removes the binding from `.opentide/states/deployment/`. A `DELETE`'s `404` the list does not confirm (it still holds the id, the listing fails, or it is not a list of rules) is not this warning: a wrong route (a tenant `url` that is not the API's) answers `404` too, so the rule fails (`exabeam_request_failed`) and keeps its id. Under `DISABLEMENT`, a wrong route's `404` still reads the same.

## Example

```text
exabeam_rule_missing: the recorded rule no longer exists on the tenant; its id is removed
```

## How to fix

Commit the updated deployment state. Nothing else is needed: the rule is not on the tenant. If every rule of a tenant reports it, check that tenant's `url`.
