# graylog_definition_invalid

Graylog refused an event definition, naming the fields at fault.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). Graylog answered 400 with `{"errors": {<field>: [<message>]}}`: a value it does not accept. Graylog saves a definition that names a notification it does not hold, so before a create or an update deploy reads each notification (`GET /api/events/notifications/<id>`, which needs `eventnotifications:read`); one Graylog answers "doesn't exist" for is this error on `notifications`, and nothing is written. A notification deploy cannot read (a token without `eventnotifications:read`, a route's 404, a 5xx) does not fail the rule: Graylog decides, and deploy warns `graylog_notification_unchecked`.

## Example

```text
graylog_definition_invalid: notifications: Notification 65f0c0ffee0123456789abcf doesn't exist; nothing is saved
```

## How to fix

Fix the field Graylog names: for an id, the tenant's `stream_ids` or `notification_ids` table.
