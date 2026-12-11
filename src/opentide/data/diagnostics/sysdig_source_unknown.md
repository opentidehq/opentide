# sysdig_source_unknown

The Sysdig block's `source` is not an event source Sysdig runs.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`), at `configurations.sysdig.source`, and shown by an editor running `opentide lsp start`. Sysdig runs these sources: `syscall` (the default), `awscloudtrail`, `azure_platformlogs`, `azure_entra`, `gcp_auditlog`, `k8s_audit`, `okta`, `github`, `guardduty` and `windows`. The commonest case is `aws_cloudtrail`, the upstream Falco plugin's name: Sysdig accepts a rule of that source with `200`, but never validates nor runs it, hides it from its rule summaries, and refuses to join it to an `awscloudtrail` policy, so the deploy that follows fails too. A malformed name (`K8s-Audit`) is the same finding: since sysdig-1.1 it replaces `sysdig_source`, which only checked the name's shape. When the name is that alias or a near miss of a source, the finding suggests the source; `opentide validate --fix` applies a suggestion that spells the same name in another case or with other separators (`aws_cloudtrail` to `awscloudtrail`, `AzureEntra` to `azure_entra`); one with a digit in it (`K8s-Audit` to `k8s_audit`), or a near miss with other letters (`gcp_auditlogs`), is offered as a fix to review, not applied.

## Example

```yaml
configurations:
  sysdig:
    source: aws_cloudtrail   # the upstream plugin's name; Sysdig never runs it
    condition: ct.name = "DeleteTrail"
```

## How to fix

Write the source as Sysdig names it, or run `opentide validate --fix`:

```yaml
configurations:
  sysdig:
    source: awscloudtrail
    condition: ct.name = "DeleteTrail"
```
