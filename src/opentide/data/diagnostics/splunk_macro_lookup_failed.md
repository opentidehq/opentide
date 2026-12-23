# splunk_macro_lookup_failed

A pull-request run could not read the stanza of a Splunk search macro it would create, so it did not create it.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml`, in a pull or merge request run (splunk-macros 1.2, "Pull-request staging"), for a macro that neither the tenant's state file nor its inflight record lists. The read of its stanza in its app, which tells whether the tenant already holds it, failed with an answer other than not-found. A create sent without it could take a stanza that is someone else's, so none is sent and nothing is written.

## Example

```text
splunk_macro_lookup_failed: the read of the macro 'corp_hosts' in app search on tenant prod failed (HTTP 500); nothing was created
```

## How to fix

Rerun once the tenant answers. A refused token or an unreachable tenant is reported by its own code on the tenant's other calls too.
