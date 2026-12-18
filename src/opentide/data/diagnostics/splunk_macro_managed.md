# splunk_macro_managed

A Splunk search macro to retire is shipped by an app, so it is not deleted.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). The stanza answers `acl.removable` false: an app ships it in its `default/macros.conf`, and Splunk refuses to delete it (`400` `cannot be deleted in config=macros`), even once a deploy has written the app's `local/` copy over the default. Such a macro, adopted into the state file, is updated but never deleted.

## Example

```text
splunk_macro_managed: the macro 'security_content_ctime' in app DA-ESS-ContentUpdate is shipped by its app and cannot be retired
```

## How to fix

Remove its entry from `.opentide/states/splunk-macros/<tenant>.json` to stop managing it (the tenant keeps the definition deploy last wrote), or keep an entry for it in `platforms/splunk.toml`. To return it to the app's own definition, set the entry's `definition` (and `description`) back to the app's and deploy.
