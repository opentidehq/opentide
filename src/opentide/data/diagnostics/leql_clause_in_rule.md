# leql_clause_in_rule

A Rapid7 detection rule's query or exception uses `select`, `groupby`, `calculate`, `having`, `sort`, `limit` or `timeslice`, or an exception uses `from`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profiles `rule` and `exception`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

A rule's query takes `from` and `where` only, an exception `where` only. The other clauses shape a search's results.

## Example

```leql
from(event_type = asset_auth) where(user = admin) groupby(user)
```

## How to fix

Remove the clause. Aggregate in a log search instead.
