# leql_unknown_value

A LEQL value is outside the closed list of its key, or a prefix or substring that matches none of it.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

The event type's schema lists the values the key takes. The condition matches none of them, so it matches nothing.

## Example

```leql
from(event_type = asset_auth) where(result = OK)
```

## How to fix

Write one of the listed values. Rapid7's schema for the event type lists them.
