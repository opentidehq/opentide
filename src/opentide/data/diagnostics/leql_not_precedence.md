# leql_not_precedence

A LEQL `NOT` stands before an `OR` that no parentheses close: Rapid7 does not document which binds first.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

Rapid7 documents no precedence between `NOT` and `OR`.

## Example

```leql
where(NOT a = 1 OR b = 2)
```

## How to fix

Write the parentheses you mean: `(NOT a = 1) OR b = 2`, or `NOT (a = 1 OR b = 2)`.
