# sysdig_policy_renamed

A runtime policy has another name on the tenant than its label in the tenant setup.

Severity: warning. Reported by `opentide deploy`, once a tenant run, for a rule that joins the tenant setup's listed policies (its block names none), when the run read the tenant's policies; and by `opentide doctor --live` (its `tenant_setup` check) on a `sysdig` tenant (sysdig-1.1, Tenant setup). A tenant setup names each policy by its `id`; the `name` beside it is only a label for readers of the file (its `description` is never compared). Deploy addresses the policy by id, so a rename in the Sysdig Secure console changes nothing it does; the warning only says the label is out of date, or was written wrong. An editor running `opentide lsp start` shows it too, at the entry's `name` in `sysdig.toml`, from the tenant's snapshot (`opentide sync sysdig`).

## Example

```toml
[[tenants.setup.policies]]
id = 101
name = "opentide runtime detections"   # Sysdig now calls 101 "Runtime detections"
```

## How to fix

Change the label in the tenant setup to the policy's name on the tenant, or leave it: nothing depends on it. Check that `101` is still the policy you meant: Sysdig Secure shows each policy's id in its URL.
