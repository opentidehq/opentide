# splunk_macro_changed

A Splunk search macro was written on the tenant since the last deploy, and deploy overwrites it.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). Splunk's configuration endpoints have no optimistic concurrency. Deploy reads the stanza just before its update: an `updated` other than the one the state file recorded, with content other than the file's, means someone changed it in Splunk Web or another tool. Deploy writes the file's content all the same: the file is the source of truth.

## Example

```text
splunk_macro_changed: the macro 'corp_hosts' in app search was changed on tenant prod since the last deploy; it is overwritten with the file's
```

## How to fix

If the change on the tenant was wanted, copy it into the entry of `platforms/splunk.toml` (`opentide drift` shows it) and deploy again.
