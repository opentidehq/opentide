#### `opentide-analysis`
- **`sysdig_setup`: the tenant policies of `sysdig.toml` against the tenants' snapshots** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)). `issues` gives configuration findings by field path (`sysdig_policy_missing`, `_type_mismatch`, `_managed`, `_disabled`, `_renamed`), and `hover` and `completions` answer in `[tenants.setup.policies]`. `is_sysdig_configuration` names the file.
#### `opentide-lsp`
- **`sysdig.toml`'s tenant policies are checked, hovered and completed from the snapshots** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)), as a rule's `configurations.sysdig.policies` already is.
