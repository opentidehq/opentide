# datadog_tenant_unauthorized

Datadog refused the tenant's API or application key.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). Also reported by `validate query --live` and `opentide query`. Datadog answered `401` or `403`. Datadog answers `403` for a key it does not know, for an application key without the scopes opentide uses, and on the rules API while Cloud SIEM is not activated in the organisation; the message says so. The application key needs `security_monitoring_rules_read` and `security_monitoring_rules_write` (validation needs write), and `logs_read_data` for queries and for checking `.datadog` files live. The tenant's other rules are not attempted.

## Example

```text
datadog_tenant_unauthorized: tenant datadog-eu refused GET /api/v2/security_monitoring/rules/abc-def-ghi: HTTP 403 (Forbidden)
```

## How to fix

Check `$DD_API_KEY` and `$DD_APP_KEY`, the scopes of the application key, that the tenant's `site` is the organisation's, and that Cloud SIEM is activated (Security > Cloud SIEM in Datadog).
