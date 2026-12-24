# tenant_duplicate_name

Two `[[tenants]]` of one platform file have the same `name`.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the second table's `name`. Every command that reads the platform files refuses the configuration with this code before it sends a request, also when the platform is disabled: a name is how a run, a rule's `tenants` list and deployment state pick a tenant, so it must name one.

Names are compared exactly, white space at either end aside (see [`tenant_name_padded`](#tenant_name_padded)). One name on two platforms is two tenants.

## Example

```toml
[[tenants]]
name = "lab"
[tenants.setup]
url = "$SPLUNK_EU_URL"

[[tenants]]
name = "lab"
[tenants.setup]
url = "$SPLUNK_US_URL"
```

## How to fix

Give each tenant its own `name`, and name the renamed one wherever it is meant: rules' `tenants` lists and `[[modifiers]]` conditions.
