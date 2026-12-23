# exclusion_state_unreadable

A record of applied exclusions is not the JSON shape opentide writes, or its name is not its `object_uuid`.

Severity: warning. Reported by `opentide deploy`, which goes on and replaces the file.

## Example

```json
{"schema": "exclusions.state::1.0", "object_uuid": "00000000-0000-4000-8003-000000000010", "platforms": {}}
```

## How to fix

Nothing: the deploy that warned rewrote the record with what it applied. Commit it. The records of other tenants the file held are written again by the next deploy of the rule there.
