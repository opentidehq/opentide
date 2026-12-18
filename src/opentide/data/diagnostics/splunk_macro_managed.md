# splunk_macro_managed

A Splunk search macro to retire is shipped by an app, so it is not deleted.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). The stanza answers `acl.removable` false: an app ships it in its `default/macros.conf`, and a delete would only revert it to the app's default. Such a macro, adopted into the state file, is updated but never deleted.

## Example

```text
splunk_macro_managed: the macro 'security_content_ctime' in app DA-ESS-ContentUpdate is shipped by its app and cannot be retired
```

## How to fix

Remove its entry from `.opentide/states/splunk-macros/<tenant>.json` to stop managing it, or keep an entry for it in `platforms/splunk.toml`.
