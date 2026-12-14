# backtest_exception_overlap

Two `[[exceptions]]` entries for one rule both list a tenant, or both list none.

Severity: error. Reported by `opentide validate` (its `configuration` check) only (the editor does not read the rules for this check), at the later entry. Overlap is checked whatever the expiry dates. An exception for every tenant and one that lists tenants do not overlap: the one that lists the tenant applies, and, if it has expired, the one for every tenant does.

## Example

```toml
[[exceptions]]
name = "DET-4004"
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod", "sentinel-dev"]
daily_mean = 6
daily_peak = 30
reason = "First."
owner = "soc-detection"
expires = 2027-01-15

[[exceptions]]
name = "DET-4005"             # sentinel-prod is listed by both
rule = "9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40"
tenants = ["sentinel-prod"]
daily_mean = 7
daily_peak = 30
reason = "Second."
owner = "soc-detection"
expires = 2027-01-15
```

## How to fix

Keep one exception for the rule and tenant, or give each a disjoint `tenants` list.
