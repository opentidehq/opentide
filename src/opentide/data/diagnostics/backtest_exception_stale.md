# backtest_exception_stale

An `[[exceptions]]` entry names a rule the catalogue does not have, or a tenant the rule does not deploy to.

Severity: warning. Reported by `opentide validate` (its `configuration` check) only (the editor does not read the rules for this check), at the entry (or at the listed tenant). A rule is measured only where its release would deploy it, so an exception on a rule whose status does not deploy (a `DEVELOPMENT` rule, say) is stale too until the rule is promoted. The exception applies to nothing, so a change that deletes the rule, or drops the tenant from its routing, is never blocked by the exception that names it.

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
