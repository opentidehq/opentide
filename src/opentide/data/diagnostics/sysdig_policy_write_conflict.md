# sysdig_policy_write_conflict

A runtime policy changed on the tenant while deploy added the rule to it or took it out, and the retry did not land either.

Severity: error. Reported by `opentide deploy` on a `sysdig` block (`platform::sysdig::1.0`). Sysdig applies a policy update that names a version older than the policy's (a lost update), so deploy reads each policy by id just before it writes it, with the version it read, and reads it back after. When the read-back lacks the rule's join or leave, or Sysdig answers `409`, deploy reads, writes and reads back once more, then fails the rule. The read-back confirms only deploy's own edit: an edit someone else made between deploy's read and its write can still be lost, and the short gap between the two is what keeps that unlikely. A rule created before the failure keeps its id in deployment state.

## Example

```text
sysdig_policy_write_conflict: update policy 'opentide managed detections': adding rule 'Shell in container' did not hold after a retry (the policy read back without it): the policy is being changed on the tenant meanwhile; deploy again
```

## How to fix

Something else is editing the policy at the same time: someone in the Sysdig Secure console, Terraform, or another deploy. Wait for it to finish, then deploy again; the next deploy joins or leaves the policy where this one did not.
