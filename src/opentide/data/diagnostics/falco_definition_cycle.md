# falco_definition_cycle

The `[[macros]]` and `[[lists]]` entries of `platforms/sysdig.toml` name each other in a cycle on a tenant.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the first entry of the cycle: on one tenant, a macro's condition names another entry whose text names it back (a list through its items), so no order deploys them.

## Example

```text
falco_definition_cycle: the macro 'ci_shell' names itself through the entries of tenant 'sysdig-eu3'
```

## How to fix

Break the cycle: remove the name from one entry's text, or define the name for another tenant only.
