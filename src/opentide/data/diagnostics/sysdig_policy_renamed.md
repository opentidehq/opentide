# sysdig_policy_renamed

A runtime policy has another name on the tenant than its label in the tenant setup.

Severity: warning. Reported by `opentide doctor --live` (its `tenant_setup` check) on a `sysdig` tenant (sysdig-1.1, Tenant setup), once the setup gives its policies labels (`{ id = 101, name = "…" }`, keyed by policy type); a setup that lists its policies has no label to compare. A tenant setup names each policy by its `id`; the `name` beside it is only a label for readers of the file. Deploy addresses the policy by id, so a rename in the Sysdig Secure console changes nothing it does; the warning only says the label is out of date.

## Example

```text
sysdig_policy_renamed: policy 101 is named 'Runtime detections' on the tenant, labelled 'opentide runtime detections' in the tenant setup
```

## How to fix

Change the label in the tenant setup to the policy's name on the tenant, or leave it: nothing depends on it.
