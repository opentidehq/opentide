# bitdefender_rule_adopted

A GravityZone rule that carries the rule's opentide marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `bitdefender` block (bitdefender-1.0); its `--json` row has `adopted: true` when the rule had no recorded id. Deploy tags each rule `opentide:<uuid>`. Before it creates a rule with no id for the tenant in `.opentide/states/deployment/` (a pull request's staging job, whose state is never committed, among others), it lists the company's custom rules (`getCustomRulesList`, every page) and looks for that tag, matched exactly after trimming. It does the same when GravityZone refuses a create for its name, and when the recorded rule is gone (`-32002`). A rule whose id is bound to another rule in deployment state never counts. Exactly one rule held it, so deploy updated it (or disabled or deleted it, as the status says) instead of creating another, and recorded its id as a create's. The listing is read once per tenant per run.

Every opentide release that deployed to Bitdefender (0.25.0 on) wrote the tag, so a copy an earlier run created without keeping its id is found too. A rule whose tag was removed in the console is not.

## Example

```text
bitdefender_rule_adopted: rule_id 6372b7a3897aaa77ee021650
```

## How to fix

Nothing to fix. Commit the updated deployment state where the run keeps it.
