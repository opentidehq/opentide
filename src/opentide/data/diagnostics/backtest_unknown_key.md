# backtest_unknown_key

A tenant's `[tenants.backtest]` table has a key it does not take.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the key. The table takes the platform's own credential keys (`api_token`, `api_key`, `client_secret`, ...) and, for Datadog, `native_jobs`. A setting of the tenant (`url`, `workspace_id`), another platform's credential key, and `native_jobs` on any other platform are unknown keys.

## Example

```text
backtest_unknown_key: native_jobs is Datadog-only: sentinel has no historical job a backtest could run
```

## How to fix

Remove the key. A setting such as `url` stays in the tenant's `[tenants.setup]`; `native_jobs` belongs to a Datadog tenant only.
