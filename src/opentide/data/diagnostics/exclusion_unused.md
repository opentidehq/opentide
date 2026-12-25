# exclusion_unused

An entry of `.opentide/configurations/exclusions.toml` targets no rule block: no rule has a block for a platform of its `match` that meets its `rules`, `flags` and `status` conditions, so the entry removes nothing.

Severity: warning. Reported by `opentide validate` (check `schema`).

## Example

```toml
[exclusions.conditions]
flags = ["network-scna"]
```

## How to fix

Correct the UUID, flag or status, add the flag to the rules it is for, or delete the entry.
