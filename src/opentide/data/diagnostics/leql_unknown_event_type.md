# leql_unknown_event_type

A LEQL `from(event_type = …)` names no event type of the synced Rapid7 catalogue.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in profile `rule`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The synced catalogue has no event type of that name. The finding suggests the nearest one.

## Example

```leql
from(event_type = asset_authentication) where(user = admin)
```

## How to fix

Use the event type's name, or sync the catalogue again: it may be older than the type.
