# sysdig_falco_config

A `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` has a shape the entry does not allow.

Severity: error. Reported by `opentide validate` (its `configuration` check) and every command that loads the configuration, at the key or table it concerns: an unknown key, a missing or mistyped `name`, `tenants`, `condition` or `items`, an empty `tenants`, a macro with `items`, a list with `condition`, an appended list with no item, a flag that is no boolean, or a `macros` or `lists` that is no array of tables. The rest of the file is its model's to check (`unknown_key`, `missing_field`). Deploy sends nothing for Sysdig while one stands.

## Example

```text
sysdig_falco_config: unknown key `status` in [[lists]]; it takes name, tenants, items, description, append, enabled
```

## How to fix

Give each `[[macros]]` entry a `name`, its `tenants` and a `condition`, and each `[[lists]]` entry a `name`, its `tenants` and `items`; remove the key the message names. `append` and `enabled` are `true` or `false`.
