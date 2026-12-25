# leql_having

A LEQL `having` names a function with a key that the query does not calculate.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profile `search`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`having` filters groups by a value the query's `calculate` produces. `count` and `bytes` need no `calculate`: `groupby(user) having(count > 15)` is complete.

## Example

```leql
where(a = 1) groupby(a) calculate(count) having(sum:b > 5)
```

## How to fix

Calculate the function: `calculate(sum:b) having(sum:b > 5)`.
