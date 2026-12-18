# authentication_failed

A tenant refused the check itself, not a query: its credentials, or the account's rights on it.

Exit 1, as `failure.code` of `validate query --live`. The run goes on: that tenant's remaining queries are not sent and the next tenant is checked; `tenant` names the first tenant that refused, `refused_tenants` names them all when there are several, and `rejected` lists every query any tenant refused as invalid. A query refused as invalid is `query_rejected`. Splunk's `401` (a token it refuses) and `403` (a role it refuses) are this code, whichever call of the check they answer. `doctor` and the SDKs use the same code for the same refusal; `opentide deploy` reports a tenant that refuses the credentials as the tenant's failure, `failure.code` `command_failed` with the tenant's entry in `failures` (a rule it refuses is `issues_found`: [a real run](./deploy.md#a-real-run)).

## Example

```text
opentide validate query --live --platform splunk
```

## How to fix

Check the credentials of the tenant named in `tenant` (the environment variables its setup names) and the account's rights on the tenant.
