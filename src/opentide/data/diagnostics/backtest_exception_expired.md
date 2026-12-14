# backtest_exception_expired

An `[[exceptions]]` entry's `expires` is before today (UTC): the exception no longer applies.

Severity: warning. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at `expires`. `expires` is the last day the exception applies, so one that expires today is not expired. An expired exception is not an error, so trunk never turns red on a date: the rule is held to the budget it would have without it, and only the next change to the rule that is over that budget fails.

## Example

```toml
[[exceptions]]
name = "DET-5001"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
daily_mean = 60
daily_peak = 150
reason = "Entra ID migration."
owner = "soc-detection"
expires = 2026-12-12
```

## How to fix

Delete the exception, or renew it (a new `expires`, within `max_exception_days`) through a reviewed change.
