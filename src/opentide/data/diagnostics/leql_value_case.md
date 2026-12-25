# leql_value_case

A LEQL `=` or `IN` value is in the closed list of its key only in another letter case.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

Rapid7 does not document whether `=` and `IN` fold letter case. If they do not, the condition matches nothing.

## Example

With `GRANTED` in the list of `result`:

```leql
from(event_type = asset_auth) where(result = granted)
```

## How to fix

Write the value as the list writes it, or use `IIN`, which ignores case.
