# backtest_empty_conditions

An `[[overrides]]` entry of `backtest.toml` has empty `conditions`, or an empty list in them, or sets no budget key.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the entry's `conditions` (or at the entry, when it sets no key). An empty `conditions` table is an error, not a match-all: `[budget]` is the match-all. An empty list matches nothing. An override that sets no budget key changes nothing.

## Example

```toml
[[overrides]]
name = "match-nothing-yet"
conditions = {}
daily_mean = 2
daily_peak = 10
```

## How to fix

Name at least one of `platforms`, `tenants`, `severity`, `status` and `flags`, each with at least one value, and at least one budget key (`daily_mean`, `daily_peak`, `max_increase`, `breach`, `unmeasured`, `estimated_breach`, `grandfather`). To change every rule, edit `[budget]`.
