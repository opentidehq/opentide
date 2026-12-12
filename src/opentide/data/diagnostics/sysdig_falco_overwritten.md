# sysdig_falco_overwritten

A Falco entry was written by someone else right after deploy's update.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). After a `PUT`, deploy read the entry back: its `version` is above the one the `PUT` answered, or its content differs from what was sent. Sysdig does not check a definition's `version`, so the last writer wins, and this is the only way a later write is seen. The state entry is left as it was, so the next deploy warns `sysdig_falco_changed` and writes the workspace's content again.

## Example

```text
sysdig_falco_overwritten: the list 'ci_runners' (id 5120) was written by someone else right after the update: it is at version 5, above the 4 the update answered
```

## How to fix

Find who edits the entry in the console, and make the workspace its only writer; then deploy again.
