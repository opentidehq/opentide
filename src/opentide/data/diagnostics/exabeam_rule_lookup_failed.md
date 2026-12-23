# exabeam_rule_lookup_failed

Listing the tenant's rules to find an Exabeam rule by its `opentide:` marker failed, so nothing was created.

Severity: error. Reported by `opentide deploy` on an `exabeam` block (`platform::exabeam::1.0`) for a rule with no recorded id on the tenant, or a recorded rule whose `PUT` answered `404`. Deploy looks the rule up by the last line of its `description` (`opentide: <uuid>`) before it creates it (`exabeam_rule_adopted`), in the unfiltered `GET /correlation-rules/v2/rules`. The listing was refused (a non-2xx answer other than a refused key), answered something that is not a list of rules, held rules and no `description` to read a marker from, carried a paging member (a next token or link), or counted (`total`, `count`) a number of rules other than the ones it listed. Deploy never reads such a listing as "no rule holds the marker", so the rule fails and nothing is written: a create then could make a second copy of a rule an earlier run made.

The same code is reported when Exabeam answers that the recorded rule does not exist, yet still lists it. A not-found answer can also mean that the credentials may not change the rule, so it is not known to be gone: nothing is created beside it, and its recorded id is kept. On a delete or a disable, the same answer is `exabeam_request_failed`, and the id is kept too.

## Example

```text
exabeam_rule_lookup_failed: listing the tenant's rules to find the rule with the opentide marker of rule 00000000-0000-4000-8003-000000000071 failed, so it is not known whether Exabeam already holds it; nothing was created: GET /correlation-rules/v2/rules: HTTP 500
```

## How to fix

Read the listing's error at the end of the message. Check that the API key can read correlation rules, and that the tenant's rules carry a description. Once the listing answers whole, deploy again.

When the message says that the tenant still lists the recorded rule, check that the credentials can change it. If it was only just deleted, wait until the tenant no longer lists it. Then deploy again.
