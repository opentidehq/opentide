# backtest_unknown_key

A key that `backtest.toml`, or a tenant's `[tenants.backtest]` table, does not take.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the key.

**In `backtest.toml`**: the file has four tables, `[backtest]`, `[budget]`, `[[overrides]]` and `[[exceptions]]`, each with a fixed set of keys; `conditions` takes `platforms`, `tenants`, `severity`, `status` and `flags`. A key outside them is refused rather than ignored, so a misspelling cannot leave a limit unset without a word.

**In `[tenants.backtest]`**: the table takes the platform's own credential keys (`api_token`, `api_key`, `client_secret`, ...) and, for Datadog, `native_jobs`. A setting of the tenant (`url`, `workspace_id`), another platform's credential key, and `native_jobs` on any other platform are unknown keys.

## Example

In `backtest.toml`:

```toml
[budget]
alerts_per_day = 5
```

```text
backtest_unknown_key: [budget]: unknown key "alerts_per_day".
```

In a tenant's `[tenants.backtest]` table:

```text
backtest_unknown_key: native_jobs is Datadog-only: sentinel has no historical job a backtest could run
```

## How to fix

In `backtest.toml`, use the key the table has: `daily_mean`, `daily_peak`, `max_increase`, `breach`, `unmeasured`, `estimated_breach` or `grandfather` in `[budget]`, an override or an exception; `docs/usage/configuration.md` lists every key. In `[tenants.backtest]`, remove the key: a setting such as `url` stays in the tenant's `[tenants.setup]`, and `native_jobs` belongs to a Datadog tenant only.
