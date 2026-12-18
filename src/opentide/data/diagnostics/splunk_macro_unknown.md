# splunk_macro_unknown

A Splunk rule calls a macro that no step of the resolution holds.

Severity: an error when the tenant has a snapshot, a warning without one (the tenant may hold the macro). Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check), by `opentide validate query` and in an editor running `opentide lsp start`. The warning is shown in every `--queries` mode but `off`, with no note, and fails the run only under `--strict`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written.

## Example

```text
splunk_macro_unknown: `corp_nope` is not a known macro on tenant 'prod': the file does not define it and the tenant has no snapshot (`opentide sync splunk`)
```

## How to fix

Define the macro in a `[[macros]]` entry of `platforms/splunk.toml`, fix the name, or refresh the tenant's snapshot.
