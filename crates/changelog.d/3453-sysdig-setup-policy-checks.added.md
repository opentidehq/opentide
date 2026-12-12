#### `opentide-analysis`
- **`sysdig_setup`: the tenant policies of `sysdig.toml` against the tenants' snapshots** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)). `issues` gives configuration findings by field path (`sysdig_policy_missing`, `_managed`, `_disabled`, `_renamed`), and `hover` and `completions` answer in `[[tenants.setup.policies]]`, a flat list written as tables or as an inline array. `is_sysdig_configuration` names the file; `listed_policy_ids` reads the ids each tenant lists.
#### `opentide-lsp`
- **`sysdig.toml`'s tenant policies are checked, hovered and completed from the snapshots** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)), as a rule's `configurations.sysdig.policies` already is.
