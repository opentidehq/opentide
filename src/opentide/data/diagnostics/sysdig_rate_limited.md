# sysdig_rate_limited

Sysdig's rate limit held after the waits a deploy allows.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.0`). Sysdig answers `429` when a token has spent its requests for the window (the `X-Ratelimit-*` headers). A rate-limited request was not executed, so it is sent again whatever its method, a create or a policy update included, after the seconds its `Retry-After` gives, else until its `X-RateLimit-Reset`, else after 5 seconds, at most three times and never more than 120 seconds at once. The rule fails; the next rule is tried.

## Example

```text
sysdig_rate_limited: create rule: still rate limited after 3 retries: Too many requests, retry in 5 seconds
```

## How to fix

Deploy again later, or deploy fewer rules in one run. Other clients that share the token (Terraform, scripts) spend the same limit.
