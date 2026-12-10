# datadog_condition

A case's condition does not parse, names an unknown query, does not suit the method or the window, or a query is in no condition.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A condition compares query names with numbers or with other queries (`>`, `>=`, `<`, `<=`), joined by `&&` or `||` and grouped by parentheses: `(failed > 10 || denied > 10) && success > 0`. One upper-case `THEN` orders two conditions: `failed > 4 THEN success > 0`. The query name comes first (Datadog allows `a > 3`, not `3 < a`). Datadog refuses `=`, `==`, `!=`, `!`, `and`, a lower-case `then`, a second `THEN`, signs and exponents, and `THEN` when `detection.window` is `0`.

Each method has its own rule. `threshold` cases need a condition, and compare with whole numbers (Datadog refuses `a > 0.5`). `anomaly` cases may have none; a condition compares with a percentile, `0.95`, `0.99`, `0.995` or `0.999`, using `>` or `>=`. `new_value` cases take none. Every query is used by at least one condition, on either side of a comparison: Datadog refuses a rule with a query no case uses (reported at the query).

## Example

```yaml
configurations:
  datadog:
    queries:
      - name: failed
        query: source:okta @evt.outcome:FAILURE
    cases:
      - condition: 3 < failed
```

## How to fix

Put the query name first (`failed > 3`), name a query the block has, use every query in some case, and under `anomaly` compare with one of the four percentiles.
