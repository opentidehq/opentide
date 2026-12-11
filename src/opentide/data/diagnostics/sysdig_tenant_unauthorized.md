# sysdig_tenant_unauthorized

A Sysdig tenant refused the API token.

Severity: error. Reported by `opentide deploy` on a `sysdig` tenant (sysdig-1.1, Failure handling). Sysdig answered `401` (a token it does not accept) or `403` (a role without rule or policy rights); no further rule on the tenant deploys. The token is sent as `Authorization: Bearer <api_token>`. `opentide doctor --live` reports the same refusal as `authentication_failed`, as for every platform.

## Example

```text
sysdig_tenant_unauthorized: Tenant sysdig-eu3 refused the API token: HTTP 403: Forbidden: missing permission secure.rules.read
```

## How to fix

Set the token's environment variable (`api_token = "$SYSDIG_SECURE_API_TOKEN"`) to a Sysdig Secure API token whose role can read and write custom rules and edit runtime policies (Advanced User or Admin on the team that owns the policies), and check that `url` is the region of the account.
