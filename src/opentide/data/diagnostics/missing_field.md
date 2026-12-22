# missing_field

A configuration file is missing a required key, once it is merged with the bundled file and the parent instance.

Severity: error. Reported by `opentide validate` (check `configuration`) for the files under `.opentide/configurations/`, and by `opentide validate --check sharing-config` and `opentide share` for a `sharing.toml` block. A file that only overrides some keys is not reported for the keys it inherits. A HarfangLab tenant needs a source for each kind of rule it receives: one that sets none of `sigma_source_id`, `yara_source_id` and `source_id` is reported at `sigma_source_id`, and one that sets a source of one kind only is reported at the other kind's key while a rule of the workspace deploys that kind (its status not mapped to `DELETION` or `INERT`), naming those rules; the deploy would fail each with `compile_missing_field`. `context.tenant` names the tenant.

## Example

```toml
[[misp]]
name = "misp-prod"
# url, max_tlp and api_key are required
```

## How to fix

Add the key the message names. `context.file` names the file and `field_path` the table it belongs to.
