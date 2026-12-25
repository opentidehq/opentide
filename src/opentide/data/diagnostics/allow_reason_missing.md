# allow_reason_missing

A `# opentide:allow` comment names no code or gives no reason, so it allows nothing.

Severity: warning. Reported by `opentide lint` (rules check), at the comment. The finding the comment was meant for is still reported.

## Example

```yaml
query: |  # opentide:allow kql_unscoped_search
  search "HOST-0042" | where TimeGenerated > ago(1h)
```

## How to fix

End the comment with two dashes and why the finding is fine here: `# opentide:allow kql_unscoped_search -- the host can appear in any table`. If there is no reason, change the rule and delete the comment.
