# splunk_macro_expansion

With its macro calls expanded, a Splunk rule's search does not parse.

Severity: error, at the outermost call in the rule, naming the macro chain and the SPL engine's own code and message. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written. Each call is replaced by its definition with every `$arg$` substituted (an `iseval` macro by a placeholder string), recursively, and the SPL engine checks the whole search.

## Example

```text
splunk_macro_expansion: with `corp_piped` expanded on tenant 'prod', the search does not parse: spl_parse_error: SPL syntax error: expected a command before '|'
```

## How to fix

Fix the definition so that it fits where it is called, or call the macro where its definition is valid.
