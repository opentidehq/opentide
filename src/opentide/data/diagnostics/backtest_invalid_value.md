# backtest_invalid_value

`backtest.toml` is not valid TOML, or a value is of the wrong type or out of range.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the value. The checks are: a level is `"error"`, `"warning"`, `"info"` or `"off"` (lower case); `window` is whole days from `"1d"` to `"90d"`; `timeout` is a positive whole number and `m`, `h` or `d`; `max_queries_per_rule` is a whole number from 1; `max_exception_days` from 1 to 365; `daily_mean` and `max_increase` are numbers from 0; `daily_peak` is a whole number from 0; `grandfather` is `true` or `false`; `expires` is a date (`2027-01-15`); `rule` is a lower-case canonical UUID; `name`, `reason` and `owner` are not empty or blank.

## Example

```toml
[budget]
breach = "fail"
```

## How to fix

Write the value the key takes (the list above, or the key's row in `docs/usage/configuration.md`). A value of the wrong type is not converted: `daily_peak = 2.5` and `grandfather = "true"` are both refused.
