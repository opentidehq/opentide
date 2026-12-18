# splunk_macro_not_visible

A Splunk rule calls a macro that exists only in another app, shared with that app alone.

Severity: error. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written. A macro with `sharing = "app"` is visible to searches of its own app; the rule's saved search runs in the tenant's `app`.

## Example

```text
splunk_macro_not_visible: `corp_hosts(1)` is shared only in another app on tenant 'prod': a search in app 'search' cannot see it
```

## How to fix

Share the macro globally (`sharing = "global"`), or define it in the rule's app.
