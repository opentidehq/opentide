# sysdig_policy_renamed

The tenant's name for a Sysdig policy is not the label the tenant setup gives it.

Severity: warning. Reported by `opentide deploy` for a rule that joins the tenant setup's policies (its block names none), when the run read the tenant's policies. A tenant setup names each policy by its `id`; its `name` is only a label for readers of the file, so deploy still joins the policy by id and carries on. An editor running `opentide lsp start` shows it too, at the entry's `name` in `sysdig.toml`, from the tenant's snapshot (`opentide sync sysdig`). The warning says the label is out of date: someone renamed the policy in Sysdig Secure, or the label was written wrong.

## Example

```toml
[tenants.setup.policies]
falco = [{ id = 101, name = "opentide runtime detections" }]   # Sysdig now calls 101 "runtime detections (opentide)"
```

## How to fix

Write the tenant's name as the label, or check that `101` is still the policy you meant: Sysdig Secure shows each policy's id in its URL.
