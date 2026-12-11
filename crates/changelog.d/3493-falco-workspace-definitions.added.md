#### `opentide-falco`
- **Workspace definitions in name resolution** ([#3493](https://github.com/opentidehq/opentide/issues/3493)). `Context::definitions` (`opentide_core::sysdig::Definition`) and `Context::block_tenants`: a bare name resolves against the block, then the definitions that deploy to the rule's tenants, then the snapshot. `Context::workspace_macro` and `Context::workspace_list` give the verdict (`WorkspaceName`); a name defined but not deployed to a reached tenant is `sysdig_falco_not_deployed`.
#### `opentide-workspace`
- **`catalogs::falco::definitions`** ([#3493](https://github.com/opentidehq/opentide/issues/3493)) reads every `falco::1.0` definition of the workspace, with the tenants it deploys to from its `enabled`, status strategy and `tenants`.
