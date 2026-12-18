# splunk_macro_unverified

A Splunk search macro to retire is on a tenant with no committed snapshot.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). Retiring a macro reads the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/`) to find the macros that call it. Without one, nothing is retired on the tenant.

## Example

```text
splunk_macro_unverified: tenant prod has no committed snapshot, so deploy cannot check what calls the macro 'corp_old' in app search; run opentide sync splunk and commit it
```

## How to fix

Run `opentide sync splunk --tenant <tenant>`, commit the snapshot, and deploy again.
