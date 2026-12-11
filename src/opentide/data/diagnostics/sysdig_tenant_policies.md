# sysdig_tenant_policies

A Sysdig tenant's `policies` is not a table of policy types, each an array of `{ id, name }`.

Severity: error. Reported by `opentide validate` (its `configuration` check) on `.opentide/configurations/platforms/sysdig.toml`, at the value it concerns. sysdig-1.1 keys a tenant's policies by the policy type a rule's source joins (`falco` for `syscall`), because Sysdig names are unique only per type. Each key is one of the ten types a custom rule may join (`falco`, `awscloudtrail`, `azure_platformlogs`, `azure_entra`, `gcp_auditlog`, `github`, `guardduty`, `k8s_audit`, `okta`, `windows`); each policy is a table with an integer `id` of at least 1, distinct within its type, and an optional `name`, a label for readers. A list of policy names, the sysdig-1.0 form, is this error too.

## Example

```toml
[tenants.setup.policies]
falco = [{ id = 101 }, { id = 101 }]      # an id twice
# policies = ["opentide runtime detections"] (names, the 1.0 form) is refused too
malware = [{ id = 7 }]                    # no custom rule joins a malware policy
```

## How to fix

Name each policy once, under the type of the sources whose rules should join it:

```toml
[tenants.setup.policies]
falco = [{ id = 101, name = "opentide runtime detections" }]
awscloudtrail = [{ id = 102, name = "opentide AWS detections" }]
```
