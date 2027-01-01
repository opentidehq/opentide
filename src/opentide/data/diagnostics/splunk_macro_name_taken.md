# splunk_macro_name_taken

A Splunk search macro deploy would create is already on the tenant, and the state file does not record it.

Severity: error; offline, only on a tenant with a committed snapshot. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). Before its first write of an entry on a tenant, deploy reads the stanza of its identity (app, name, arity) in its app. A stanza of that app that `.opentide/states/splunk-macros/<tenant>.json` does not record is someone else's: an app's own (ES, ESCU, the CIM add-on) or one made in Splunk Web. Nothing is written for the entry. A `409` to the create says the same. In a repository with several workspaces, an inflight record does not make the stanza this workspace's when another workspace's state file names it on the same backend, or cannot be read: the message says which. The dry run, and a run before it sends anything, report it from the tenant's snapshot (`.opentide/catalogs/splunk/<tenant>/macros.json`), and then nothing is sent for Splunk.

## Example

```text
splunk_macro_name_taken: the macro 'corp_hosts' in app search is on tenant prod (its snapshot holds it) and the state file does not record it
```

## How to fix

Rename the entry, or adopt the macro: record it by hand in `.opentide/states/splunk-macros/<tenant>.json` as `{app, name, arity, owner, sharing}`. The next deploy then updates it like any macro it wrote.

In a pull or merge request run, a macro the tenant's inflight record lists is the workspace's, not this code (`splunk_macro_adopted`). A stanza neither file names is still this code, and the message names the tenant and says what to do: it may be one an earlier run of this change created without publishing its record, from a fork's pipeline for example. Rerun from a branch of the repository instead of a fork, or delete the macro on the staging tenant and rerun.
