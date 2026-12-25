# leql_unknown_key

A LEQL key is not listed by the schema of the query's event type.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The event type's schema does not list the key. Keys under `source_json` and `custom_data` are not checked. A search checks the keys of all the event types of its log sets.

## Example

```leql
from(event_type = asset_auth) where(usr = admin)
```

## How to fix

Use the key the schema lists, or sync the catalogue again.
