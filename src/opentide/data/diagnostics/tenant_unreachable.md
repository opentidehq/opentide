# tenant_unreachable

A tenant did not answer, so nothing was checked on it.

Exit 1, as `failure.code` of `validate query --live`, after three queries in a row get no answer or when the tenant answers none. `tenant` and `host` name it, `advice` says what to check, and `rejected` lists the queries refused as invalid before it. `doctor` and the SDKs use the same code for the same failure; `opentide deploy` reports a tenant it cannot reach (a refused certificate too) as the tenant's failure, `failure.code` `command_failed` with the tenant's entry in `failures`.

## Example

```text
opentide validate query --live --platform splunk
```

## How to fix

Check the tenant's URL in `.opentide/configurations/platforms/<platform>.toml` and the network path to its host; behind a proxy, pass `opentide --proxy`. If the tenant is up and only slow, raise `--check-timeout` or `OPENTIDE_QUERY_CHECK_TIMEOUT`.
