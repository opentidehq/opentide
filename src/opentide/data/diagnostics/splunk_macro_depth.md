# splunk_macro_depth

Expanding a Splunk rule's macro call nests deeper than 16 macros, or grows past the search's budget of 10000 expanded calls or 1048576 added bytes.

Severity: error, at the outermost call. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The budget holds for the whole search on a tenant, the calls of an expansion that was stopped included: a macro that calls another several times multiplies the calls at every level, so a fan-out a few levels deep reaches it well within the 16 levels; the call that reaches it, and every outermost call after it, stays as written. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

## Example

```text
splunk_macro_depth: the expansion of `a` on tenant 'prod' nests deeper than 16 macros
splunk_macro_depth: the expansion of `b` on tenant 'prod' grows past 10000 calls or 1048576 bytes
```

## How to fix

Flatten the macros: inline the innermost definitions into their callers. For the budget, call a macro once where it is called many times (a subsearch or an `eval` over its result), or split the search.
