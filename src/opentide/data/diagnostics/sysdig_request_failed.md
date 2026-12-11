# sysdig_request_failed

A Sysdig request failed for a reason no other Sysdig code names.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Failure handling): an answer to a rule's or a policy's request that is not a success and none of the answers with a code of their own (`400` on a rule write is `sysdig_rule_invalid`, a `5xx` on a create `sysdig_create_unconfirmed`, `401` and `403` `sysdig_tenant_unauthorized`), such as a `500` to a read, or an answer without what deploy needs (no rule id). A read or a delete a gateway answered (`502`, `503`, `504`) is sent again first; a create and an update are sent once.

## Example

```text
sysdig_request_failed: read policy 'opentide runtime detections': HTTP 500: internal error
```

## How to fix

Read Sysdig's message, then deploy again.
