# sysdig_rule_name_taken

Another rule on the Sysdig tenant already has the name of the rule deploy would create.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (sysdig-1.1, Preflight) before a create, a recreate, or the create of a replacement. Sysdig keeps rule names unique (a create of a taken name fails), and has no dry run, so deploy asks first: `GET /api/secure/rules/groups?name=<name>`, matched as written. A tuning (`append_to_rule`) shares its base rule's name, which is no clash, and the rule bound in deployment state does not count; a rule that carries the rule's own `opentide_uuid` tag is adopted (`sysdig_rule_adopted`) rather than refused, the new name of a renamed rule included. A rule the same run created holds its name against every other rule. A tuning with no binding is refused when a custom tuning of its name exists that no deployment state binds, since a tuning carries no tag and by name alone deploy cannot tell its own earlier tuning from a hand-made one; the message names their ids. Sysdig's own rules count: a custom rule cannot take the name of one of them.

Every retire makes the same check before a rule that is not a tuning leaves the policies that hold its name (sysdig-1.23, Retire one rule): a delete (`DELETION`, `--prune`), the old rule of a replacement, and `opentide deploy retire-staging`'s staging copies. Policies hold rules by name, so another rule of the name, custom or Sysdig's own and not a tuning, would leave them too. The rule fails, its message naming the other ids, and nothing is written. Its id stays in deployment state, or, for a replacement, the old rule stays pending (`replaces`). In `retire-staging` the entry fails with `staging_retire_failed`, and the record keeps the entry. Delete or rename the other rule in Sysdig, then deploy again.

## Example

```text
sysdig_rule_name_taken: preflight on tenant sysdig-eu3: the rule name 'Terminal shell in container' is taken by rule 10187330 (Sysdig's own); nothing was written. Rename the block's rule, or, if that rule is this one, record its id in deployment state
```

## How to fix

Give the block's rule another `name`. If the rule that holds it is this one (created by an earlier deploy whose answer never came, `sysdig_create_unconfirmed`, or made in the console), record its id in the rule's deployment state instead, so deploy updates it. To change a Sysdig rule, tune it with `append_to_rule`.
