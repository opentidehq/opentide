# authentication_failed

A tenant refused the check itself, not a query: its credentials, or the account's rights on it.

Exit 1, as `failure.code` of `validate query --live`. The run goes on: that tenant's remaining queries are not sent and the next tenant is checked; `tenant` names the first tenant that refused, `refused_tenants` names them all when there are several, and `rejected` lists every query any tenant refused as invalid. A query refused as invalid is `query_rejected`. Splunk's `401` (a token it refuses) and `403` (a role it refuses) are this code, whichever call of the check they answer. `doctor` and the SDKs use the same code for the same refusal.

`opentide deploy` reports it as `failure.code` when no rule failed and every tenant that failed refused its credential (an HTTP `401`, or a role the tenant refuses, on any platform): `tenant` names the first tenant, `refused_tenants` names them all when there are several, and `failures` holds each tenant's own entry. A tenant that failed another way too (one it cannot reach, an unset variable) makes the run `command_failed`; a rule the tenant refuses, a `403` on a write among them, is `issues_found` ([a real run](./deploy-results.md#a-real-run)). Earlier releases reported it as `command_failed`.

## Example

```bash
opentide validate query --live --platform splunk
```

## How to fix

Check the credentials of the tenant named in `tenant` (the environment variables its setup names) and the account's rights on the tenant.
