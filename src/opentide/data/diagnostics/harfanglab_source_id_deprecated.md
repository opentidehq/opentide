# harfanglab_source_id_deprecated

A HarfangLab tenant's `[tenants.setup]` still sets `source_id`, which `sigma_source_id` and `yara_source_id` replace.

Severity: warning. Reported by `opentide validate` (check `configuration`) at the tenant's `source_id` key. A HarfangLab source takes one kind of rule: HarfangLab answers 404 for a Sigma rule sent to a YARA source's id, and for a YARA file sent to a Sigma source's id. While `source_id` is set, deploy sends it for both kinds in place of a kind's own key, so it can serve only one of them.

## Example

```toml
[[tenants]]
name = "Production"
[tenants.setup]
url = "https://harfanglab.example.com"
api_token = "$HARFANGLAB_API_TOKEN"
source_id = "3f1c2a54"   # deprecated
```

## How to fix

Set `sigma_source_id` to the id of the source that takes Sigma rules and `yara_source_id` to the id of the source that takes YARA files (either one alone, if the tenant deploys one kind), then delete `source_id`:

```toml
sigma_source_id = "3f1c2a54"
yara_source_id = "9b07d6e1"
```
