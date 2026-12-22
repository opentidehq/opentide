# sentinel_one_rule_adopted

A SentinelOne STAR rule that carries the rule's opentide marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `sentinel_one` block (sentinel-one-1.0); its `--json` row has `adopted: true` when the rule had no recorded id. Deploy ends every STAR rule's description with the line `opentide: <uuid>`.

Deploy looks the rule up by that line, compared exactly, in two cases:

- before it creates a rule with no id for the tenant in `.opentide/states/deployment/` (a pull request's staging job, whose state is never committed, among others);
- when the recorded rule is gone.

To look, it lists the STAR rules of the scope it writes into, the site if the tenant names one, else the account (`GET /web/api/v2.1/cloud-detection/rules`, every page). A rule of another scope is left out. The marker must be the description's last non-empty line. A rule whose id is bound to another rule in deployment state never counts. Exactly one other rule held the marker, so deploy updated it (or disabled or deleted it, as the status says) instead of creating another, and recorded its id as a create's. The listing is read once per tenant per run.

A rule deployed by an earlier release has no marker line until its next update writes one, so a copy such a release left without an id is not found. Neither is a rule whose marker line was removed or edited in the console.

## Example

```text
sentinel_one_rule_adopted: rule_id 1234567890123456781
```

## How to fix

Nothing to fix. Commit the updated deployment state where the run keeps it.
