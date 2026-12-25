# leql_select

A LEQL `select` is not the first clause, or stands with `groupby` or `calculate`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`select` chooses the keys a search returns. It is the first clause, and an aggregating query has none.

## Example

```leql
where(a = 1) select(a)
select(a) where(a = 1) groupby(a)
```

## How to fix

Put `select` first, or remove it beside `groupby` and `calculate`.
