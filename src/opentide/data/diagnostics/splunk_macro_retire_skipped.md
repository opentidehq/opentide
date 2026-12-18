# splunk_macro_retire_skipped

A Splunk search macro was not retired because a saved search of the run failed on the tenant.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). A run with `--retire-definitions` retires macros only on a tenant where every saved search of the run deployed: a saved search that failed or was held back may still call the macro.

## Example

```text
splunk_macro_retire_skipped: a saved search of the run failed on tenant prod, so the macro 'corp_old' in app search is not retired
```

## How to fix

Fix the failed saved search and deploy again.
