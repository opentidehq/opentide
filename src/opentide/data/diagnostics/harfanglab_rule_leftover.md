# harfanglab_rule_leftover

A HarfangLab tenant still holds a Sigma rule under the uuid of a YARA rule that opentide deploys there: a change of kind left the old rule live.

Severity: warning. Reported by `opentide deploy`, and as a finding note by `opentide drift` (harfanglab-1.0 1.20, drift 1.18). A Tide rule is one HarfangLab kind, Sigma or YARA, written at that kind's own endpoint. When a rule's `sigma` block is replaced by a `yara` block, deploy writes the YARA file and HarfangLab keeps the Sigma rule of the same uuid, and the same name, running beside it. After each YARA write that is not a delete, deploy reads `SigmaRule/<uuid>/` once. A Sigma rule of the tenant's Sigma source (`sigma_source_id`, or the deprecated `source_id` where that is not set) is this warning. A Sigma rule of another source, or of none, is logged at information level under the same name and does not raise the run's warnings. Any other answer reports nothing. The read never fails the rule, deletes or writes anything, or changes deployment state, and a dry run does not make it. `opentide drift` makes the same read for each YARA rule it expects on the tenant and adds the note to the rule's finding without changing its state. A YARA file left by a rule switched from YARA to Sigma is not looked for yet.

## Example

```text
harfanglab_rule_leftover: HarfangLab tenant soc still holds the Sigma rule 00000000-0000-4000-8003-000000000018, of this YARA rule's uuid: a change of kind leaves the old rule live. Delete it on the tenant if the YARA file replaces it; opentide never deletes it
```

## How to fix

If the YARA rule replaces the Sigma rule, delete the Sigma rule of that uuid in the HarfangLab console (Threat Intelligence, Sigma rules). If both should run, give them separate Tide rules: one uuid deploys one kind.
