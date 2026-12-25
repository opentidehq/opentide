# leql_bad_negation

A LEQL `!` stands before an operator family, or `NOT` before `=`, `>`, `<` or `==`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`!` negates `=` alone (`!=`), and `NOT` negates a term or an operator family, not a comparison.

## Example

```leql
where(user !ICONTAINS admin)
where(user NOT = admin)
```

## How to fix

Write `user NOT ICONTAINS admin`, or `user != admin`.
