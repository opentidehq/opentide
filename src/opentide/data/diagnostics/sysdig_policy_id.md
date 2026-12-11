# sysdig_policy_id

An item of a Sysdig block's `policies` is not a Sysdig policy id, or an id is named twice.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`), at the item of `configurations.sysdig.policies`, and shown by an editor running `opentide lsp start`. A Sysdig policy id is an integer of at least 1; a policy name, a quoted number (`'101'`), a boolean, a fraction, zero or a negative number is none, and an id named twice joins the rule to the policy once.

## Example

```yaml
configurations:
  sysdig:
    status: STAGING
    condition: spawned_process and container and proc.name = sh
    policies: [101, 101, 0, opentide managed detections]
```

## How to fix

Name each policy once, by its Sysdig id: `policies: [101]`. The Sysdig Secure console and API show each policy's id.
