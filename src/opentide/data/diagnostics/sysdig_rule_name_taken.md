# sysdig_rule_name_taken

Another Sysdig rule already has the name a renamed rule needs.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.1`) whose Falco rule name differs from the name of the rule deployment state records. Sysdig keeps a rule's name on update, so deploy replaces a renamed rule: it creates a rule under the new name before it retires the old one. Before any write it asks Sysdig for the rules that have the new name (`GET /api/secure/rules/groups?name=`). A rule there that is not a tuning (`append_to_rule`, which shares its base rule's name) and is not the rule deployment state binds to the block fails the rule, and nothing is changed: Sysdig would refuse a second rule of that name, or the two would run as one.

## Example

```text
sysdig_rule_name_taken: tenant production already has a rule named 'Terminal shell in container' (id 10188574) that deployment state does not bind to this block; rename the block, or delete that rule in Sysdig Secure; nothing was changed
```

## How to fix

Give the block a name no other rule on the tenant has, or delete the other rule in Sysdig Secure if it is a leftover (for example a rule an earlier, unconfirmed create made). Then deploy again.
