# exclusion_state_unreadable

A record of applied exclusions is not the JSON shape opentide writes, or its name is not its `object_uuid`.

Severity: warning in `opentide deploy`, which goes on and replaces the file. In `opentide exclusions hygiene` and `opentide exclusions list` it is an error (exit 2): they cannot tell what is applied.

## Example

```json
{"schema": "exclusions.state::1.0", "object_uuid": "00000000-0000-4000-8003-000000000010", "platforms": {}}
```

## How to fix

After a deploy that warned: nothing, it rewrote the record with what it applied. Commit it. Where the hygiene job or `list` stopped: restore the file from git, or deploy the rule. The records of other tenants the file held are written again by the next deploy of the rule there.
