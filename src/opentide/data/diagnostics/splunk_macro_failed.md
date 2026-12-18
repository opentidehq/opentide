# splunk_macro_failed

Splunk refused a search macro's write, so the saved searches that call it are held back.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). A create, update or sharing call was refused (`400`, with Splunk's message), or the state file could not be written. For the rest of the run, every saved search that calls the macro on that tenant, directly or through another macro, is not sent, and fails with this code too.

## Example

```text
splunk_macro_failed: create macro 'corp_hosts' in app search: Splunk answered HTTP 400 Bad Request: Bad definition
```

## How to fix

Read Splunk's message, fix the entry, and deploy again. `opentide validate` checks each definition with the SPL engine first (`splunk_macro_definition`).
