# splunk_macro_overwritten

A Splunk search macro read back after deploy's write is not what deploy sent.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). After each write deploy reads the stanza back and compares it with what it sent, as its unchanged check does (the definition with trailing white space ignored, `args`, `iseval`, `validation`, `errormsg`, `description`, the sharing, the owner `nobody`, enabled). Another writer won the race, or Splunk changed the value.

## Example

```text
splunk_macro_overwritten: the macro 'corp_hosts' in app search read back with another definition than deploy sent
```

## How to fix

Find who else writes the macro, stop them, and deploy again.
