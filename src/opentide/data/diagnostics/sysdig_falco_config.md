# sysdig_falco_config

`platforms/sysdig-falco.toml` has a shape the file does not allow.

Severity: error. Reported by `opentide validate` (its `configuration` check) and every command that loads the configuration, at the key or table it concerns: an unknown key, a missing or mistyped `name`, `tenants`, `condition` or `items`, an empty `tenants`, a macro with `items`, a list with `condition`, an appended list with no item, a flag that is no boolean, or a file that is not TOML. Deploy sends nothing for Sysdig while one stands.

## Example

```text
sysdig_falco_config: .opentide/configurations/platforms/sysdig-falco.toml: unknown field `status`
```

## How to fix

Give each `[[macros]]` entry a `name`, its `tenants` and a `condition`, and each `[[lists]]` entry a `name`, its `tenants` and `items`; remove the key the message names. `append` and `enabled` are `true` or `false`.
