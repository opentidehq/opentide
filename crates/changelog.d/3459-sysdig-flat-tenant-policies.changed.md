#### `opentide-analysis`
- **`sysdig_setup` reads a tenant's policies as a flat list** ([opentide#3459](https://github.com/opentidehq/opentide/issues/3459)), `[[tenants.setup.policies]]` tables or an inline array. It no longer reports `sysdig_policy_type_mismatch` there; completion offers every type's custom policies, and on a table's `id = ` it inserts the id and a `name` line.
- **`SysdigTenantPolicies::listed`** holds the ids the tenant's `sysdig.toml` lists (`None` when the host read none), and a rule whose block names no `policies` on a tenant whose snapshot gives none of its source's type among them is `sysdig_policy_required` at the block's `status`.
#### `opentide-connectors`
- **Sysdig resolves a rule's policies by type from the run's listing** ([opentide#3459](https://github.com/opentidehq/opentide/issues/3459)): `RuleDeploy::by_type` names the tenant's listed ids and the rule's policy type; `Prober::audit` takes the event sources of the workspace's rules and reports `sysdig_policy_required`.
#### `opentide-compile`
- **`Context::sysdig_policy_types`** carries each Sysdig tenant's policy types from its snapshot (`Owned::with_sysdig_policy_types`), which `compile_deployment` and `policies_required` resolve a rule's policies against; without them, they say nothing.
#### `opentide-workspace`
- **`catalogs::sysdig::policy_types`** reads each tenant's policy types from its snapshot.
