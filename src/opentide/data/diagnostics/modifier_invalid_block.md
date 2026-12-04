# modifier_invalid_block

A rule's block is invalid as a tenant receives it: a `[[modifiers]]` entry of the platform's file changes it into a block its model refuses, though the rule as written and the modifier on its own are both valid. The message ends with the tenants and the modifiers.

Severity: error. Reported by `opentide validate` (check `schema`) and the language server, on the field the model refuses. `opentide validate` reads each rule's block as each tenant of an enabled platform receives it (a `manual` tenant only when the block names it), so the error is found before `opentide deploy` sends the block.

What a modifier writes is checked against its field when the configuration loads ([`modifier_invalid`](#modifier_invalid)). This code is what only the rule and the modifier make together: a value that contradicts another field of the rule, a `prefix` or `suffix` that makes a value too long or malformed, or an `unset` the rest of the block needs.

## Example

```toml
# .opentide/configurations/platforms/sentinel.toml
[[modifiers]]
name = "slow lab"
[modifiers.conditions]
tenants = ["lab"]
[modifiers.set]
scheduling.frequency = "2h"   # the rule's lookback is 1h
```

## How to fix

Change the rule or the modifier so the block is valid on that tenant: here, set the lookback in the same modifier (`scheduling.lookback = "2h"`), or narrow its `conditions` to the rules it suits.
