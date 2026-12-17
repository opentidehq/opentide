# splunk_macro_depth

Expanding a Splunk rule's macro call nests deeper than 16 macros.

Severity: error, at the outermost call. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

## Example

```text
splunk_macro_depth: the expansion of `a` on tenant 'prod' nests deeper than 16 macros
```

## How to fix

Flatten the macros: inline the innermost definitions into their callers.
