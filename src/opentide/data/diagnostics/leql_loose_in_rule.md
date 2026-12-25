# leql_loose_in_rule

A Rapid7 detection rule uses `loose`, which Rapid7 documents for searches only.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in profile `rule`. No opentide command reports it yet: the command line and the editors read LEQL once the Rapid7 wiring lands (#5159).

`loose` turns a comparison into a partial, case-insensitive match. Rapid7 documents it for searches.

## Example

```leql
from(event_type = asset_auth) where(user = admin, loose)
```

## How to fix

Remove `loose` and write the whole value, or a partial-match operator such as `ICONTAINS`.
