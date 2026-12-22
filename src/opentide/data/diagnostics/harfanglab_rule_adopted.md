# harfanglab_rule_adopted

A HarfangLab YARA file that carries the rule's marker was found and adopted: its id is recorded.

Severity: warning. Logged by `opentide deploy` on a `harfanglab` block with a `yara` rule (harfanglab-1.0). HarfangLab gives a YARA file its own id and ignores the one sent, so `.opentide/states/deployment/` records the id of each file. For a rule with none for the tenant, or whose recorded file is gone, deploy lists the tenant's YARA files (every page, once per tenant per run) and looks for the meta `id = "<uuid>"` of a rule in their `content`, among the files of the tenant's YARA source (`yara_source_id`, else `source_id`). A file whose id is bound to another rule never counts. Exactly one file carried it, so deploy updated it (or disabled or deleted it, as the status says) instead of creating another.

A Sigma rule is addressed by its uuid and never adopted.

## Example

```text
harfanglab_rule_adopted: rule_id 42
```

## How to fix

Nothing to fix. Commit the updated deployment state where the run keeps it.
