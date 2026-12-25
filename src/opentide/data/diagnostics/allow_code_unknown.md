# allow_code_unknown

A `# opentide:allow` comment names something that is no code of a lint.

Severity: warning. Reported by `opentide lint` (rules check), at the comment. The name is misspelt, is a group (`performance`), is retired, or is a code that only `opentide validate` reports: no comment allows an error. The comment's other codes still count.

## Example

```yaml
query: |  # opentide:allow kql_wildcard_tabel -- every sign-in table is wanted
  Sign* | where ResultType == 0
```

## How to fix

Write the code as the finding shows it, one for each lint: `# opentide:allow kql_wildcard_table, kql_leading_wildcard -- <reason>`.
