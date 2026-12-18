# graylog_notification_unchecked

Deploy could not read a notification a Graylog event definition names, so nothing checked that it exists.

Severity: warning. Reported by `opentide deploy` on a `graylog` block (graylog-1.0), once per rule that names such a notification, listing each id and the answer Graylog gave. Before a create or an update deploy reads each notification (`GET /api/events/notifications/<id>`, which needs `eventnotifications:read`) to refuse an id Graylog does not hold (`graylog_definition_invalid`). Graylog itself saves a definition that names an unknown notification, so when the read fails (HTTP 403 for want of `eventnotifications:read`, which the documented least-privilege token does not have; a 404 that is not Graylog's "doesn't exist", such as a proxy's; a 5xx) the id is unchecked, and a wrong one deploys without an error and notifies nothing. The check stays optional so that a token without the permission still deploys: deploy goes on.

## Example

```text
graylog_notification_unchecked: could not read the notification(s) the definition names: 65f0c0ffee0123456789abcf (HTTP 403: the token lacks `eventnotifications:read`); opentide does not check that they exist, and Graylog will not check them either, so an id Graylog does not hold is saved without an error; grant `eventnotifications:read` to check them before saving
```

## How to fix

Grant the deploy token `eventnotifications:read` so that deploy refuses an unknown notification before anything is written, or check by hand that each id in the tenant's `notification_ids` table is a notification the tenant holds. For a 404 or a 5xx, check the tenant's address, proxy and health, then deploy again.
