# sysdig_falco_entry_adopted

A pull-request run bound a Falco macro or list by the id the tenant's inflight record names.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml`, in a pull or merge request run (sysdig-falco 1.3, "Pull-request staging"). The tenant's state file does not bind the entry, and its inflight record (`.opentide/inflight/sysdig-falco/<tenant>.json`) does, whatever change put it there: a rerun of this change, or another open change that staged the same entry. Deploy read the entry by that id, checked it is the same kind, name and append flag and not managed by Sysdig, updated it when it differed, and added this run's change to the entry's `changes`. The state file was not written.

## Example

```text
sysdig_falco_entry_adopted: the macro 'noisy_shell' on tenant eu3 is bound by the inflight record (id 7); this run's change is listed on it
```

## How to fix

Nothing: this is how a staging run finds what an earlier run staged. The entry is folded into the state file after the merge, and `opentide deploy retire-staging` deletes it once no open or merged change holds it.
