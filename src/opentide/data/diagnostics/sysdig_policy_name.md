# sysdig_policy_name

A Sysdig policy is given by its name, where sysdig-1.1 names a policy by its integer id.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`), at the item of `configurations.sysdig.policies` that is a name, and shown by an editor running `opentide lsp start`; and by the `configuration` check on a Sysdig tenant whose `[tenants.setup]` `policies` is still the 1.0 list of names. Sysdig policy names are unique only per policy type, and deploy matched them by name alone, so sysdig-1.1 names each policy by its Sysdig id. A block that still declares `platform::sysdig::1.0` is read under 1.1's rules, so it reports this too. `opentide deploy`, and the SDKs' `deploy` with `policies`, also refuse before any write a policy given as text that is not plain decimal digits of at least 1: a name, `0`, `-1`, `007`, ` 7`.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies: [opentide runtime detections]   # a name
```

## How to fix

Run `opentide migrate sysdig --live --apply`: it resolves each name to its id on the block's tenants, by name and by the policy type of the block's source, and keeps the name as a comment (`- 101  # opentide runtime detections`). It also rewrites a tenant's `policies = ["Name", ...]` into `[tenants.setup.policies]`, keyed by each policy's type. Or write the id yourself: Sysdig Secure shows it in the policy's URL.
