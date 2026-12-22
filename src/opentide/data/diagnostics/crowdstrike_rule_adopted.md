# crowdstrike_rule_adopted

A CrowdStrike correlation rule that carries the rule's opentide marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `crowdstrike` block (crowdstrike-1.0); its `--json` row has `adopted: true` when the rule had no recorded id. Deploy ends every correlation rule's description with the line `opentide: <uuid>`.

Deploy looks the rule up by that line, compared exactly, in two cases:

- before it creates a rule with no id for the tenant in `.opentide/states/deployment/` (a pull request's staging job, whose state is never committed, among others);
- when the recorded rule is gone.

To look, it lists the tenant's correlation rules: the rule ids, 100 at a time (`GET queries/rules/v1`), then the rules themselves (`GET entities/rules/v1`). The marker must be the description's last non-empty line. A rule whose id is bound to another rule in deployment state never counts. Exactly one other rule held the marker, so deploy updated it (or disabled or deleted it, as the status says) instead of creating another, and recorded its id as a create's. The listing is read once per tenant per run.

A rule deployed by an earlier release has no marker line until its next update writes one, so a copy such a release left without an id is not found. Neither is a rule whose marker line was removed or edited in the console.

## Example

```text
crowdstrike_rule_adopted: rule_id 0a1b2c3d4e5f40718293a4b5c6d7e8f1
```

## How to fix

Nothing to fix. Commit the updated deployment state where the run keeps it.
