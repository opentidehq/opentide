# datadog_concurrent_modification

The Datadog rule changed between deploy's read and its update.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). An update sends the `version` the `GET` returned; Datadog answers a stale version with `409` (`{"error": {"code": "ConcurrentModification"}}`). Someone or something changed the rule meanwhile. Through 1.2 opentide read a `401` on an update as this code; a `401` is now a refused key (`datadog_tenant_unauthorized`).

## Example

```text
datadog_concurrent_modification: Datadog rule abc-def-ghi changed after deploy read it (HTTP 409 on the update, which carries the version read): run the deploy again
```

## How to fix

Deploy again. If the rule keeps changing, find what else edits it (the UI, Terraform) and stop it.
