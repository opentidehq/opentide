# leql_rule_needs_where

A Rapid7 detection rule's query or exception has no `where(…)` that tests a key.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profiles `rule` and `exception`. No opentide command reports it yet: the command line and the editors read LEQL once the Rapid7 wiring lands (#5159).

A rule's query and an exception each need a `where` that tests at least one key.

## Example

```leql
from(event_type = asset_auth)
```

## How to fix

Add the condition: `from(event_type = asset_auth) where(user = "admin")`.
