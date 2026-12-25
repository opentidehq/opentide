# leql_type_mismatch

A LEQL condition compares a text key with `>` or `<`, or `IP()` with a key that is not an address.

Severity: warning. Reported by the `opentide-leql` engine on a LEQL query, in every profile. No opentide command reports it yet: the command line and the editors read LEQL once the Rapid7 wiring lands (#5159).

The key's type does not take the operator.

## Example

```leql
from(event_type = asset_auth) where(user > 5)
from(event_type = asset_auth) where(user = IP(10.0.0.0/8))
```

## How to fix

Compare a number key, or test an address key with `IP()`.
