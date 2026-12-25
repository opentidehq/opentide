# leql_groupby_keys

A LEQL `groupby` takes more than 5 keys.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`groupby` takes at most 5 keys.

## Example

```leql
where(a = 1) groupby(a, b, c, d, e, f)
```

## How to fix

Keep 5 keys or fewer.
