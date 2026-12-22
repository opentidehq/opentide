# graylog_definition_missing

The recorded Graylog event definition was gone when deploy came to disable it.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0) under `DISABLEMENT`. The scope read or `PUT` answered 404; deploy looks the rule up by its opentide marker, and when no definition carries it there is nothing to disable, so it creates nothing and removes the id from `.opentide/states/deployment/` (a definition that carries it is adopted and disabled instead: `graylog_rule_adopted`).

## Example

```text
graylog_definition_missing: the recorded definition no longer exists on the tenant; its id is removed
```

## How to fix

Commit the updated deployment state.
