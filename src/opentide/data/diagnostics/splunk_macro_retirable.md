# splunk_macro_retirable

A Splunk search macro the state file records is no longer in the file for the tenant, and is kept until a run retires definitions.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). A full run (with `RELEASE`, not narrowed by `--uuid` or `--file`) reconciles each tenant with the file. A recorded macro whose entry is gone, disabled, renamed, moved to another app or given another argument count is not deleted: Splunk does not refuse to delete a macro a saved search calls, and opentide cannot see every caller. The `--json` row (`action` `retirable`) lists the callers the workspace and the snapshot show.

## Example

```text
splunk_macro_retirable: the macro 'corp_old' in app search left platforms/splunk.toml; it is kept on tenant prod until a run retires definitions
```

## How to fix

When nothing calls it any more, run `opentide sync splunk`, commit the snapshot, and deploy with `--strategy RELEASE --retire-definitions`.
