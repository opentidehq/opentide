# google_secops_rule_adopted

A Google SecOps rule that carries the rule's opentide marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `google_secops` tenant (google-secops-1.0). Its `--json` row has `adopted: true` when the rule had no recorded id. Deploy writes `opentide_uuid = "<uuid>"` into every rule's `meta:` section.

Deploy looks the rule up by that marker, compared exactly, in two cases:

- before it creates a rule that has no binding for the tenant in `.opentide/states/deployment/` (a pull request's staging job, whose state is never committed, among others);
- when the recorded rule answers `404`.

To look, it lists the instance's rules (`GET rules?view=FULL`, every page). A rule whose id is bound to another rule in deployment state never counts. Exactly one other rule held the marker. Deploy updated it (or disabled it, archived it or deleted it, as the status says) instead of creating another, and recorded its `ru_` id as a create's. The listing is read once per tenant per run.

Every opentide release that deployed to Google SecOps (0.28.0 on) wrote the marker, so a copy an earlier run created without keeping its id is found too. A rule whose `opentide_uuid` was edited out in the console is not.

## Example

```text
google_secops_rule_adopted: rule_id ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1
```

## How to fix

Nothing to fix. Commit the updated deployment state wherever the run keeps it.
