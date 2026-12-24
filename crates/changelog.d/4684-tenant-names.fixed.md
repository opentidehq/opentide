#### `opentide-schema`
- **A platform file with a duplicate or padded tenant name is a finding** ([#4684](https://github.com/opentidehq/opentide/issues/4684)). The language server reports `tenant_duplicate_name` at the second `[[tenants]]` table's `name`, and `tenant_name_padded` at a name with white space at either end.
