# splunk_macro_adopted

A pull-request run bound a Splunk search macro the tenant's inflight record lists.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml`, in a pull or merge request run (splunk-macros 1.2, "Pull-request staging"). The tenant's state file does not record the macro's identity (app, name, arity), and its inflight record (`.opentide/inflight/splunk-macros/<tenant>.json`) does, whatever change put it there. Deploy read the stanza in its app, updated it when it differed, and added this run's change to the record's entry. The state file was not written.

## Example

```text
splunk_macro_adopted: the macro 'corp_hosts' in app search on tenant prod is bound by the inflight record; this run's change is listed on it
```

## How to fix

Nothing: this is how a staging run finds what an earlier run staged. The macro is folded into the state file after the merge, and `opentide deploy retire-staging` deletes it once no open or merged change holds it.
