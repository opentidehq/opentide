# sysdig_rule_invalid

Sysdig's server-side validation refused the rule.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Failure handling) when a create or an update answers `400`. Sysdig compiles a custom rule with the engine of its source before it takes it: the Linux agent's Falco for `syscall`, the Windows agent for `windows`, falcocloud for the agentless sources. The message is Sysdig's, as given. Nothing is recorded for a refused create; a refused update leaves the rule as it was.

## Example

```text
sysdig_rule_invalid: create rule: Sysdig refused the rule (HTTP 400): Error parsing condition: unexpected token at position 12
```

## How to fix

Read Sysdig's message and fix the block's condition, exceptions, macros or lists; `opentide validate` checks most of what Sysdig does offline. A field or syntax newer than the agent the tenant runs is refused here even when Falco upstream takes it.
