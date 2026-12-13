# backtest_invalid_value

A tenant's `[tenants.backtest]` value is of the wrong type or is a literal secret.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the key. `native_jobs` is `true` or `false`; every credential is a `$NAME` or `${NAME}` placeholder naming an environment variable. The message names the key and never the value.

## Example

```text
backtest_invalid_value: the value is not a $NAME placeholder
```

## How to fix

Write the credential as `$NAME` (for example `api_token = "$READONLY_API_TOKEN"`), set that variable in the environment, and write `native_jobs` as a boolean.
