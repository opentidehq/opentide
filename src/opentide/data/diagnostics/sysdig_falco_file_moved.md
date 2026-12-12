# sysdig_falco_file_moved

The workspace still has `platforms/sysdig-falco.toml`, whose Falco macros and lists now belong in `platforms/sysdig.toml`.

Severity: error. Reported by `opentide validate` (its `configuration` check), by `opentide deploy` and in an editor running `opentide lsp start`, at the start of `.opentide/configurations/platforms/sysdig-falco.toml`. opentide 1.3.0 kept an organisation's Falco macros and lists for Sysdig in that file; since 1.3.1 they are the top-level `[[macros]]` and `[[lists]]` of `platforms/sysdig.toml`, beside the `[[tenants]]` they name. The old file is never read, whatever it holds, so its entries are not deployed, and deploy sends nothing for Sysdig while it stands. The deploy state of the entries, in `.opentide/states/sysdig-falco/`, stays where it is.

## Example

```text
sysdig_falco_file_moved: `platforms/sysdig-falco.toml` is no longer read: move its `[[macros]]` and `[[lists]]` into `platforms/sysdig.toml`, then delete it
```

## How to fix

Copy every `[[macros]]` and `[[lists]]` table of `.opentide/configurations/platforms/sysdig-falco.toml`, unchanged, to the end of `.opentide/configurations/platforms/sysdig.toml`, then delete `sysdig-falco.toml`. Each entry keeps its keys (`name`, `tenants`, `condition` or `items`, `description`, `append`, `enabled`); `opentide validate --check configuration` then checks them where they are.
