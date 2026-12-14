# backtest_missing_key

An `[[overrides]]` entry of `backtest.toml` has no `name` or no `conditions`, or an `[[exceptions]]` entry has no `name` or no `rule`.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the entry. `name` is what merges an entry across layers and what a report names, so an entry without one cannot be layered. An override applies to the results its `conditions` match, and an exception to one rule.

## Example

```toml
[[overrides]]
daily_mean = 2
daily_peak = 10
```

## How to fix

Add the missing key: a unique `name`, and for an override the `conditions` it applies to; for an exception the `rule`'s UUID. An exception that lacks `reason`, `owner` or `expires` is `backtest_exception_incomplete`.
