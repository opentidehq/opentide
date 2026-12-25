# allow_code_unknown

A `# opentide:allow` comment names something that is no code of a lint.

Severity: warning. Reported by `opentide lint` (rules check), at the comment. The name is misspelt, is a group (`performance`), is retired, or is a code that only `opentide validate` reports: no comment allows an error. The comment's other codes still count.

## Example

```yaml
query: |  # opentide:allow kql_unscoped_serach -- the host can appear in any table
  search "HOST-0042" | where TimeGenerated > ago(1h)
```

## How to fix

Write the code as the finding shows it, one for each lint: `# opentide:allow kql_unscoped_search, kql_leading_wildcard -- <reason>`.
