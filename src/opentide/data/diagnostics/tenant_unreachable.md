# tenant_unreachable

A tenant did not answer, so nothing was checked on it.

Exit 1, as `failure.code` of `validate query --live`, after three queries in a row get no answer or when the tenant answers none. `tenant` and `host` name it, `advice` says what to check, and `rejected` lists the queries refused as invalid before it. `doctor` and the SDKs use the same code for the same failure.

`opentide deploy` reports it as `failure.code` when no rule failed and every tenant that failed could not be reached (a refused or dropped connection, an unknown host, a proxy, a certificate it does not trust): `tenant` names the first tenant, `unreachable_tenants` names them all when there are several, and `failures` holds each tenant's own entry. A tenant that answered too slowly (a timeout, a gateway's error) is not one that could not be reached; a tenant that failed another way too (one that refused the credential, an unset variable) makes the run `command_failed`; a rule that failed is `issues_found` ([a real run](./deploy-results.md#a-real-run)). Earlier releases reported it as `command_failed`.

## Example

```bash
opentide validate query --live --platform splunk
```

## How to fix

Check the tenant's URL in `.opentide/configurations/platforms/<platform>.toml` and the network path to its host; behind a proxy, pass `opentide --proxy`. If the tenant is up and only slow, raise `--check-timeout` or `OPENTIDE_QUERY_CHECK_TIMEOUT`.
