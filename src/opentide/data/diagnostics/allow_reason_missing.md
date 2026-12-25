# allow_reason_missing

A `# opentide:allow` comment names no code or gives no reason, so it allows nothing.

Severity: warning. Reported by `opentide lint` (rules check), at the comment. The finding the comment was meant for is still reported.

## Example

```yaml
query: |  # opentide:allow kql_wildcard_table
  Sign* | where ResultType == 0
```

## How to fix

End the comment with two dashes and why the finding is fine here: `# opentide:allow kql_wildcard_table -- every sign-in table is wanted`. If there is no reason, change the rule and delete the comment.
