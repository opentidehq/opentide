# leql_clause_order

LEQL clauses are out of the reference's order (`where`, `groupby`, `calculate`, `having`, `sort`, `limit`, `timeslice`), or one is written twice.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The reference writes the clauses in one order.

## Example

```leql
where(a = 1) limit(5) sort(asc)
```

## How to fix

Order them `where`, `groupby`, `calculate`, `having`, `sort`, `limit`, `timeslice`.
