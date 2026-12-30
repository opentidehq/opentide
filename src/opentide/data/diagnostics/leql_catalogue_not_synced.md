# leql_catalogue_not_synced

The LEQL event type, key and value checks did not run: no Rapid7 catalogue is synced, or the event type is not known.

Severity: information. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`, as a warning that `--strict` does not count; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

Without the catalogue the engine cannot check event types, keys or values, and says so, rather than report nothing.

## Example

```leql
from(event_type = asset_auth) where(user = admin)
```

## How to fix

Sync the catalogue (the `opentide catalogs sync rapid7` command arrives with the Rapid7 wiring, #5159), or give the query an event type the catalogue knows.
