#### `opentide-lsp`
- **Sysdig policy completion, hover, diagnostics and stale-name inlay hints in `configurations.sysdig.policies`** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)). They come from the tenants' snapshots under `.opentide/catalogs/sysdig/`.
  - The server reads each tenant's `policies.json` once per environment epoch.
  - It watches `**/.opentide/catalogs/sysdig/**` and the folders above it.
#### `opentide-analysis`
- **`WorkspaceHost::sysdig_policies`** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)): the host hands over each Sysdig tenant's policies (`SysdigTenantPolicies`, `SysdigPolicy`). The default is none.
  - With policies, `analyze` adds the snapshot findings to a Tide rule's diagnostics, and `completions` and `hover` answer in `configurations.sysdig.policies`.
  - `tide::sysdig_policies::inlay_hints` gives the stale-name hints (`PolicyHint`).
#### `opentide-core`
- **`CompletionItem::insert_text`** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)): the text accepting an item inserts when it is not the label (`with_insert_text`).
- **New codes:** `sysdig_policy_missing`, `sysdig_policy_type_mismatch` and `sysdig_policy_managed`, the codes sysdig-1.1 names, which the Sysdig connector's preflight now takes from here too.
#### `opentide-workspace`
- **`catalogs::sysdig::policies`** ([opentide#3453](https://github.com/opentidehq/opentide/issues/3453)) reads a tenant's `policies.json` alone.
