# splunk_macro_recreated

A Splunk search macro the state file records was gone from the tenant, and deploy created it again.

Severity: warning. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). The stanza of a recorded identity answered Splunk's not-found (`404`, `Could not find object id=<stanza>`): someone deleted it. Deploy creates it again from the file and records the new one.

## Example

```text
splunk_macro_recreated: the macro 'corp_hosts' in app search is gone from the tenant, so it is created again
```

## How to fix

Nothing, if the macro should exist. If it should not, remove its entry from `platforms/splunk.toml` (or set `enabled = false`).
