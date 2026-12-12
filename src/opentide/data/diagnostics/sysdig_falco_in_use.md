# sysdig_falco_in_use

A Falco base to delete is still named, or Sysdig refused the delete.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` or `[[lists]]` entry of `.opentide/configurations/platforms/sysdig.toml` (sysdig-falco-1.0, Deploy to Sysdig). On `--retire-definitions`, a base the file dropped is deleted only when nothing names it: no workspace rule, no entry of the file, no macro of the snapshot, and, read live just before the `DELETE`, no append someone else made. The message lists each referrer. Separately, Sysdig refuses to delete a macro a rule names (`400`, `Undefined macro`), also reported with this code: the state entry stays, and the next deploy tries again.

## Example

```text
sysdig_falco_in_use: the base list 'old_images' (id 5004) is still named by rule 00000000-0000-4000-8099-000000000310 (Shell), append 7312 (not made by this workspace); it is not deleted
```

## How to fix

Remove the references, or leave the base where it is. A rule only the console holds is not seen by these checks: retiring a base is the operator's decision.
