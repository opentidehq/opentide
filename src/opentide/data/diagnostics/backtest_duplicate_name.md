# backtest_duplicate_name

Two `[[overrides]]` entries, or two `[[exceptions]]` entries, of one `backtest.toml` have the same `name`.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at each entry that repeats a name. Across layers a name is how an entry replaces the one before it (the bundled file, the workspace's, then a parent instance's), so within one file it must name one entry.

## Example

```toml
[[overrides]]
name = "twice"
conditions = { severity = ["High"] }
daily_mean = 2
daily_peak = 10

[[overrides]]
name = "twice"
conditions = { severity = ["Low"] }
daily_mean = 3
daily_peak = 12
```

## How to fix

Give each entry its own `name`. An exception's name works best as a ticket id.
