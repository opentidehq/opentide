# sysdig_rule_write_dropped

Sysdig answered a rule update without applying it.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.0`). Deploy reads the rule and sends the update with the version it read. Sysdig answers `200` to an update whose version is no longer the rule's and keeps the rule as it was, so deploy checks the answer: it must carry a higher version and the rule sent, compared as sysdig-1.1 normalises it: text with trailing white space ignored, `tags` as a set, a missing `source` as `syscall`, `priority` without case, exceptions with Falco's defaults, and Sysdig's own additions left out. An answer without them, or a `409`, fails the rule rather than report it updated. Sysdig also keeps a rule's name on update, so a renamed rule is never updated: deploy replaces it ([`sysdig_deploy_partial`](#sysdig_deploy_partial)).

## Example

```text
sysdig_rule_write_dropped: update rule 10188574: the tenant answered HTTP 200 without the update (its details.output is not the one sent): the rule changed on the tenant since it was read; deploy again
```

## How to fix

Deploy again: the next deploy reads the rule's current version. If it keeps failing, something else changes the rule between the read and the write (the console, Terraform, another deploy); stop it first.
