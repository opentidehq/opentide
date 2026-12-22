# graylog_definition_recreated

The recorded Graylog event definition was gone, so deploy created it again.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). The scope read or `PUT /api/events/definitions/{id}` answered 404 (`Event definition <id> doesn't exist`): someone deleted the definition in Graylog. Deploy looks the rule up by its opentide marker in the tenant's definitions first; when none carries it, it creates the definition again and replaces the id in `.opentide/states/deployment/` (when one does, it adopts that one: `graylog_rule_adopted`).

## Example

```text
graylog_definition_recreated: the recorded definition no longer exists on the tenant; creating it again
```

## How to fix

Commit the updated deployment state. Delete definitions through a `DELETION` status, not in Graylog.
