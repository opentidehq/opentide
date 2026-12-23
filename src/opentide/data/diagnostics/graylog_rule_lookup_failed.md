# graylog_rule_lookup_failed

Listing the tenant's event definitions to find a Graylog rule by its opentide marker failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on a `graylog` block (`platform::graylog::1.0`) for a rule with no recorded id on the tenant, or whose recorded definition is gone. Deploy looks the rule up by its marker before it creates it (`graylog_rule_adopted`), with `GET /api/events/definitions/paginated`, page after page of 100 until the definitions read reach the answer's `pagination.total`. The listing was refused (a non-2xx answer other than a refused token), answered something that is not a page of definitions (no `elements` list, or no `pagination.total`), came back short or empty with fewer definitions read than the largest `pagination.total` a page gave (also when definitions were created or deleted while it was read), or needed more than 50 pages (5,000 definitions). Deploy never reads a failed listing as "no definition carries the marker", so the rule fails and nothing is written: a create then could make a second copy of a definition an earlier run made.

## Example

```text
graylog_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000060 by its opentide marker failed, so nothing was written: GET /api/events/definitions/paginated?page=1&per_page=100: HTTP 500: Internal error
```

## How to fix

Read the listing's error at the end of the message. Check that the token's user can read event definitions (`eventdefinitions:read`). Once the listing answers, deploy again. A tenant of more than 5,000 definitions cannot be looked up: remove the definitions it does not need.
