# backtest_exception_incomplete

An `[[exceptions]]` entry of `backtest.toml` has no `reason`, `owner` or `expires`, or sets no budget key.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the entry. An exception is a reviewed budget for one rule: it says why the volume is acceptable, who answers for it and when it ends, and it sets at least one budget key (`breach = "off"` alone counts).

## Example

```toml
[[exceptions]]
name = "DET-4002"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
daily_mean = 6
daily_peak = 30
reason = "No owner."
expires = 2027-01-15
```

## How to fix

Add the missing `reason`, `owner` or `expires`, or the budget key the exception sets. An exception without `name` or `rule` is `backtest_missing_key`.
