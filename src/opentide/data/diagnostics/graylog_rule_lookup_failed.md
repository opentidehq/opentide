# graylog_rule_lookup_failed

Listing the tenant's event definitions to find a Graylog rule by its opentide marker failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on a `graylog` block (`platform::graylog::1.0`) for a rule with no recorded id on the tenant, or whose recorded definition is gone. Deploy looks the rule up by its marker before it creates it (`graylog_rule_adopted`), with `GET /api/events/definitions/paginated`, page after page of 100 until the definitions read reach the answer's `pagination.total`. Graylog leaves out of that listing, and of its total, each definition the token's user may not read, and still answers 200, so deploy first reads an id no definition has (`GET /api/events/definitions/000000000000000000000000`): a user that may read every definition is answered Graylog's own 404 (`Event definition <id> doesn't exist`), one that may read none, or only some, 403. Any answer but that 404 is a failed lookup. So is a listing that was refused (a non-2xx answer other than a refused token), that answered something that is not a page of definitions (no `elements` list, or no `pagination.total`), that came back short or empty with fewer definitions read than the largest `pagination.total` a page gave (also when definitions were created or deleted while it was read), or that needed more than 50 pages (5,000 definitions). Deploy never reads a failed lookup as "no definition carries the marker", so the rule fails and nothing is written: a create then could make a second copy of a definition an earlier run made.

The same code is reported when Graylog answers that the recorded definition does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the definition, so it is not known to be gone: nothing is created beside it, and its recorded id is kept.

## Example

```text
graylog_rule_lookup_failed: the lookup of rule 00000000-0000-4000-8003-000000000060 by its opentide marker failed, so nothing was written: GET /api/events/definitions/000000000000000000000000: HTTP 403: the token's user may not read every event definition (eventdefinitions:read), and Graylog leaves the ones it may not read out of its listing: Not authorized to access resource id <000000000000000000000000>
```

## How to fix

Read the error at the end of the message. For an HTTP 403, give the token's user a role with `eventdefinitions:read`, not limited to one definition (`eventdefinitions:read:<id>`): Graylog's `Event Definition Creator` role and definitions shared with the user are not enough. `opentide doctor --live` checks it. For a 404 that is not Graylog's own, check the tenant's `url` and any proxy in front of it. Once the lookup answers, deploy again. A tenant of more than 5,000 definitions cannot be looked up: remove the definitions it does not need.

When the message says that the tenant still lists the recorded definition, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.
