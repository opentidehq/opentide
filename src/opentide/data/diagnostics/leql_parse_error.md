# leql_parse_error

The LEQL query does not parse: an unbalanced bracket or quote, a missing operator or value, an unknown clause or function, a `limit` or percentile out of range, a second `from`, `where` or `select`, or a `from` in a search.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The engine reports where the query stops reading as LEQL. It also refuses a `limit` that is not a whole number above 0, a percentile outside (0, 100], a repeated `from`, `where` or `select`, a `from` after `where`, and a `from` in a search, whose log sets come from the request.

## Example

```leql
where(user = "admin"
where(a = 1) where(b = 2)
```

## How to fix

Close the bracket or quote, or write each clause once: `where(user = "admin" AND b = 2)`.
