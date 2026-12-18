# splunk_macro_arity

A Splunk rule calls a macro with an argument count that no macro of that name has.

Severity: an error; a warning when only the bundled catalogue knows the name. Splunk treats `name(1)` and `name(2)` as different macros, so this is an unknown macro that names its likely cause. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check), by `opentide validate query` and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

## Example

```text
splunk_macro_arity: `corp_hosts` takes 1 argument(s) on tenant 'prod', not 0: `corp_hosts` is not defined there
```

## How to fix

Call the macro with the arguments its `args` lists, or define the macro with this many.
