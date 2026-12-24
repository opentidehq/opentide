# tenant_name_padded

A tenant `name` has white space at the start or the end.

Severity: error. Reported by `opentide validate` (its `configuration` check) and in an editor running `opentide lsp start`, at the table's `name`. Every command that reads the platform files refuses the configuration with this code before it sends a request, also when the platform is disabled: deployment state is kept under the name without that white space, while a tenant is looked up by the name as written.

## Example

```toml
[[tenants]]
name = "lab "
```

## How to fix

Remove the white space, here and wherever the tenant is named: rules' `tenants` lists and `[[modifiers]]` conditions. What opentide recorded of the tenant is already under the name without it.
