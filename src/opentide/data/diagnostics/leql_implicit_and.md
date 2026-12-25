# leql_implicit_and

Two terms of a Rapid7 detection rule or exception have no `AND` or `OR` between them.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profiles `rule` and `exception`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

A search reads two terms side by side as an `AND`. Rapid7 does not support that in a detection rule.

## Example

```leql
from(event_type = asset_auth) where(user = admin result = SUCCESS)
```

## How to fix

Write the operator: `user = admin AND result = SUCCESS`.
