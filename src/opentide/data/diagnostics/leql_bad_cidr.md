# leql_bad_cidr

A LEQL `IP()` stands outside a key-value condition, or is not an IPv4 block with a prefix from /1 to /32.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`IP()` is the value of a key, holding an IPv4 block with a prefix from `/1` to `/32`.

## Example

```leql
where(source_address = IP(10.0.0.0/33))
where(IP(10.0.0.0/8))
```

## How to fix

Name the key and write a valid block: `source_address = IP(10.0.0.0/8)`.
