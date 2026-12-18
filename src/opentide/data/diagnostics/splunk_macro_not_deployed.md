# splunk_macro_not_deployed

A Splunk rule calls a macro that `platforms/splunk.toml` defines for other tenants, not for one the rule reaches.

Severity: error. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

## Example

```text
splunk_macro_not_deployed: `corp_hosts(1)` is a macro that `platforms/splunk.toml` defines for other tenants, not for tenant 'dr'
```

## How to fix

Add the tenant to the entry's `tenants`, or limit the rule's `tenants` to those that have the macro.
