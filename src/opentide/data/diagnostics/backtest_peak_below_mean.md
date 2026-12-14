# backtest_peak_below_mean

A budget of `backtest.toml`, resolved for some rule and tenant of the catalogue, has `daily_peak` below `daily_mean`.

Severity: error. Reported by `opentide validate` (its `configuration` check) only (the editor does not read the rules for this check), at the `daily_mean` of the override or exception that set the larger mean (or of `[budget]`). A busiest day cannot average less than the mean, so `daily_peak` must be at least `daily_mean` once every override and exception is applied. The check resolves the budget of every rule and tenant of the catalogue, so it catches an override that raises only the mean, and an exception whose mean is above the bundled `daily_peak` of 25 when it sets no peak of its own. The message names the rule and the tenant it was found for, and where the mean and the peak came from.

## Example

```toml
# The bundled daily_peak = 25 stays under this exception's mean.
[[exceptions]]
name = "DET-4001"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]
daily_mean = 60
reason = "Noisy by design."
owner = "soc-detection"
expires = 2027-01-15
```

## How to fix

Set `daily_peak` beside `daily_mean` in the same override or exception, to at least the mean (the busiest day is usually well above it).
