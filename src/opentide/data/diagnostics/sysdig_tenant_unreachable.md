# sysdig_tenant_unreachable

A Sysdig tenant could not be reached.

Severity: error. Reported by `opentide deploy` on a `sysdig` tenant (sysdig-1.1, Failure handling): DNS, TLS, the connection or a timeout failed, so no further rule on the tenant deploys. A create whose answer timed out is `sysdig_create_unconfirmed` instead, since Sysdig may have taken it.

## Example

```text
sysdig_tenant_unreachable: sysdig tenant 'sysdig-eu3' could not be reached at https://app.eu3.sysdig.com: dns error
```

## How to fix

Check the tenant setup's `url` (the account's region: `https://app.eu3.sysdig.com`, `https://secure.sysdig.com`, ...), the network and the proxy (`--proxy`, `HTTPS_PROXY`), and `ssl` with the CA bundle for an on-premises URL; then deploy again.
