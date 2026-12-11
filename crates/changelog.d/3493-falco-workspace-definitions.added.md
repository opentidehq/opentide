#### `opentide-falco`
- **Workspace entries in name resolution** ([#3493](https://github.com/opentidehq/opentide/issues/3493)). `Context::definitions` (`opentide_core::sysdig::Definition`, one per entry of `platforms/sysdig-falco.toml`, with the `tenants` it is for), `Context::block_tenants` and `Context::configured_tenants` give the tenants a rule reaches; a bare name resolves for each of them against the block, then its entries, then its snapshot or the defaults. `Context::workspace_macro` and `Context::workspace_list` give the verdict (`WorkspaceName`); a name the entries define for other tenants only is `sysdig_falco_not_deployed`.
#### `opentide-schema`
- **`configuration::falco::read`** ([#3493](https://github.com/opentidehq/opentide/issues/3493)) reads `platforms/sysdig-falco.toml`: the entries that read, and a finding at the key of each way the file is wrong (`sysdig_falco_config`, `sysdig_falco_tenant`, `sysdig_falco_duplicate`, `falco_definition_name`, `falco_append_condition`, `falco_definition_cycle`); `falco::locate` gives a finding's span.
#### `opentide-workspace`
- **`catalogs::falco::workspace`** ([#3493](https://github.com/opentidehq/opentide/issues/3493)) reads the entries and the configured Sysdig tenants as `opentide_core::sysdig::FalcoWorkspace`.
#### `opentide-analysis`
- **`sysdig_falco::falco_entry_diagnostics`** ([#3493](https://github.com/opentidehq/opentide/issues/3493)) checks each macro's condition and reports an append without a base (`sysdig_falco_base_missing`); `WorkspaceHost::falco_definitions` carries the entries to the analysis.
