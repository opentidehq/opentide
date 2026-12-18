# backtest_exception_too_long

An `[[exceptions]]` entry's `expires` is more than `max_exception_days` after today (UTC).

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at `expires`. The bound is checked against the current date, never a commit date, which the author sets and a shallow clone lacks. `max_exception_days` is 90 by default (1 to 365, in `[backtest]`); an exception that expires exactly that many days from today is allowed.

## Example

```toml
[[exceptions]]
name = "DET-4003"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
daily_mean = 6
daily_peak = 30
reason = "Too far away."
owner = "soc-detection"
expires = 2028-01-01
```

## How to fix

Set `expires` no later than today plus `max_exception_days`, and renew the exception through a reviewed change when it lapses. Raising `max_exception_days` is a decision for whoever owns the budget.
