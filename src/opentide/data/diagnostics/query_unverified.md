# query_unverified

`validate query --live` could not verify a query, because the tenant answered its check with a server error or a rate limit.

Exit 2, as `failure.code` when no query was rejected and no check timed out; as the `code` of each entry under `unverified` otherwise. A server error (HTTP 5xx), or a 408 or 429 still there after the retries, says nothing about the query, so it is neither a pass nor a rejection. A rejected query wins: a run with both exits 1 with `query_rejected`. The other rules are still checked, and the check counts as an answer, so it never reports the tenant unreachable.

A query check that only reads (a Log Analytics query, a Defender advanced hunting query, the Splunk parser, Carbon Black Cloud's search validation, Graylog's query check, Elastic's searches) is sent again on a 408, a 429 or a gateway's 502, 503 or 504, up to three times, honouring `Retry-After`. A 500 is not sent again. A gateway or proxy's HTML page after a slow request is a timeout, not this: see `query_check_timeout`.

## Example

A Sentinel run where Log Analytics answered one query with HTTP 503 four times, trimmed to the keys that say so (illustrative: it needs a tenant):

```json illustrative
{"status": "failed", "exit_code": 2, "message": "Queries unverified on sentinel · 585 checked on 3 tenants · 1 unverified", "unverified": [{"rule": "…", "name": "…", "tenant": "…", "status": "unverified", "code": "query_unverified", "errors": ["Log Analytics answered HTTP 503 (ServiceUnavailable) on …: Unexpected Error"]}], "failure": {"code": "query_unverified", "message": "…"}}
```

## How to fix

Nothing in the rule: run the check again later. When the tenant keeps answering 429, it is rate limiting the run: check fewer rules at once (`--uuid`, `--file`) or ask the platform for a higher limit.
