# backtest_unknown_key

`backtest.toml` has a table or a key the budget file does not have.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the key. The file has four tables: `[backtest]`, `[budget]`, `[[overrides]]` and `[[exceptions]]`, each with a fixed set of keys; `conditions` takes `platforms`, `tenants`, `severity`, `status` and `flags`. A key outside them is refused rather than ignored, so a misspelling cannot leave a limit unset without a word.

## Example

```toml
[budget]
alerts_per_day = 5
```

## How to fix

Use the key the table has: `daily_mean`, `daily_peak`, `max_increase`, `breach`, `unmeasured`, `estimated_breach` or `grandfather` in `[budget]`, an override or an exception. `docs/usage/configuration.md` lists every key.
