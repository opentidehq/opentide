# leql_rule_needs_from

A Rapid7 detection rule's query has no `from(event_type = …)`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profile `rule`. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

A custom detection rule watches one event type, which its query names with `from`.

## Example

```leql
where(user = "admin")
```

## How to fix

Name the event type: `from(event_type = asset_auth) where(user = "admin")`.
