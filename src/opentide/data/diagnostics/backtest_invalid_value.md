# backtest_invalid_value

A value of `backtest.toml`, or of a tenant's `[tenants.backtest]` table, that is of the wrong type, out of range, or a literal secret; or a `backtest.toml` that is not valid TOML.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the value.

**In `backtest.toml`**: a level is `"error"`, `"warning"`, `"info"` or `"off"` (lower case); `window` is whole days from `"1d"` to `"90d"`; `timeout` is a positive whole number and `m`, `h` or `d`; `max_queries_per_rule` is a whole number from 1; `max_exception_days` from 1 to 365; `daily_mean` and `max_increase` are finite numbers from 0; `daily_peak` is a whole number from 0; `grandfather` is `true` or `false`; `expires` is a date (`2027-01-15`); `rule` is a lower-case canonical UUID; `name`, `reason` and `owner` are not empty or blank. A value of the wrong type is not converted: `daily_peak = 2.5` and `grandfather = "true"` are both refused.

**In `[tenants.backtest]`**: `native_jobs` is `true` or `false`; every credential is a `$NAME` or `${NAME}` placeholder naming an environment variable. The message names the key and never the value, since these are credentials.

## Example

In `backtest.toml` (the message names the key and shows the value: the file holds no credential):

```toml
[budget]
breach = "fail"
```

```text
backtest_invalid_value: [budget] breach = "fail": expected one of "error", "warning", "info" or "off".
```

In a tenant's `[tenants.backtest]` table (the message never shows the value):

```text
backtest_invalid_value: the value is not a $NAME placeholder
```

## How to fix

In `backtest.toml`, write the value the key takes (the list above, or the key's row in `docs/usage/configuration.md`). In `[tenants.backtest]`, write the credential as `$NAME` (for example `api_token = "$READONLY_API_TOKEN"`), set that variable in the environment, and write `native_jobs` as a boolean.
