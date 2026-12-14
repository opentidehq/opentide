# backtest_exception_stale

An `[[exceptions]]` entry names a rule the catalogue does not have, or a tenant the rule does not deploy to.

Severity: warning. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the entry (or at the listed tenant). The exception applies to nothing, so a change that deletes the rule, or drops the tenant from its routing, is never blocked by the exception that names it.

## Example

```toml
[[exceptions]]
name = "DET-5002"
rule = "00000000-0000-4000-8000-000000000000"
daily_mean = 6
daily_peak = 30
reason = "The rule was deleted."
owner = "soc-detection"
expires = 2027-01-15
```

## How to fix

Delete the exception, or correct the rule's UUID or the tenant's name.
