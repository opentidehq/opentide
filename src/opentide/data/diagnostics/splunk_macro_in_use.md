# splunk_macro_in_use

A Splunk search macro to retire is still called.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). Before it deletes a macro, deploy checks that nothing calls its name and arity where it is visible: no workspace rule that deploys to the tenant, no entry of the file for the tenant, no macro of the snapshot, and, read live just before the delete, no saved search and no macro of the tenant. The message names each caller. Nothing is deleted.

## Example

```text
splunk_macro_in_use: the macro 'corp_old' in app search is still called by: saved search 'Corp - Old' (app search)
```

## How to fix

Change or remove each caller, deploy, then retire the macro.
