# splunk_macro_call

A backtick in a Splunk search starts a macro call that is not `name` or `name(arguments)`.

Severity: error. Reported by the analysis engine on a Splunk rule's query (`configurations.splunk.query`), by `opentide validate` (its `queries` check) and in an editor running `opentide lsp start`. A call resolves for each tenant the rule deploys to (its `tenants`, else every Splunk tenant of `platforms/splunk.toml`), in the tenant's `app`: the file's enabled `[[macros]]` entries (app-local, then global), then the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), then, only without a snapshot, the bundled catalogue of macros that Splunk apps ship. The checks run only when the workspace defines a macro or holds a snapshot; otherwise calls are left as they are written. The arguments are split at the commas outside double quotes and nested parentheses; an empty argument, `name()`, unbalanced parentheses or quotes, or a backtick that is never closed is refused.

## Example

```text
splunk_macro_call: the call's parentheses are not balanced
```

## How to fix

Close the call with a backtick, balance its parentheses and quotes, and give every argument a value.
