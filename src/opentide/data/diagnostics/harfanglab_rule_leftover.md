# harfanglab_rule_leftover

A HarfangLab tenant still holds a rule of the other kind under the uuid of a rule that opentide deploys there: a change of kind left the old rule live, a Sigma rule beside a YARA rule or a YARA file beside a Sigma rule.

Severity: warning. Reported by `opentide deploy`, and as a finding note by `opentide drift` (harfanglab-1.0 1.20, drift 1.18). A Tide rule is one HarfangLab kind, Sigma or YARA, written at that kind's own endpoint. When a rule's `sigma` block is replaced by a `yara` block, deploy writes the YARA file and HarfangLab keeps the Sigma rule of the same uuid, and the same name, running beside it. After each YARA write or delete, and after a disable or a delete that found no YARA file, deploy reads `SigmaRule/<uuid>/` once. A Sigma rule of the tenant's Sigma source (`sigma_source_id`, or the deprecated `source_id` where that is not set) is this warning. A Sigma rule of another source, or of none, is logged at information level under the same name and does not raise the run's warnings. Any other answer reports nothing. The read never fails the rule, deletes or writes anything, or changes deployment state, and a dry run does not make it. `opentide drift` makes the same read for each YARA rule it expects on the tenant and adds the note to the rule's finding without changing its state. After a Sigma write or delete, deploy looks in the YARA listing the run already made for its YARA rules (harfanglab-1.0 1.23); the Sigma rule never makes one. A file there that carries the rule's marker, meta `id = "<uuid>"`, is this warning, naming the file's id, when it is in the tenant's YARA source (`yara_source_id`, or the deprecated `source_id`), and is logged at information level otherwise. It looks only when the run's YARA rules made a complete listing: a run that deploys no YARA rule, whose listing did not complete, or whose YARA rules are all already bound (each written by `PUT` at its recorded id, with no lookup) does not look.

## Example

```text
harfanglab_rule_leftover: HarfangLab tenant soc still holds the Sigma rule 00000000-0000-4000-8003-000000000018, of this YARA rule's uuid: a change of kind leaves the old rule live. Delete it on the tenant if the YARA file replaces it; deploy never deletes it
```

## How to fix

If the rule is retired or disabled, the warning came with its delete or its disable: delete what the warning names too, or it goes on detecting unless it is already off. If the YARA rule replaces the Sigma rule, delete the Sigma rule of that uuid in the HarfangLab console (Threat Intelligence, Sigma rules). If the Sigma rule replaces the YARA rule, delete the YARA file the warning names (Threat Intelligence, YARA files). If both should run, give them separate Tide rules: one uuid deploys one kind.
