# datadog_create_unconfirmed

A Datadog create got no answer, or a server error, and deploy could not find out whether it happened.

Severity: error. Reported by `opentide deploy` on a `datadog` block (`platform::datadog::1.0`). The create timed out, the connection was reset, or Datadog answered `5xx`, so Datadog may have created the rule without its id reaching opentide. Deploy then lists the org's custom rules to look for one tagged `opentide_uuid:<uuid>` (`datadog_create_confirmed`, `datadog_rule_duplicated`); this code is reported when that listing fails (its error is the line's `listing`), or when no rule was listed and the create sent once more went unanswered too. Deploy sends a create at most twice.

## Example

```text
datadog_create_unconfirmed: the create of 'Okta brute force followed by a successful login' got HTTP 503, so Datadog may have created it with an id opentide does not know
```

## How to fix

Look for the rule by its name, or by the tag `opentide_uuid:<uuid>`, in Datadog. Delete it and deploy again, or record its id under `platforms.datadog.<tenant>` in `.opentide/states/deployment/<uuid>.json` and commit it. If there is none, deploy again.
