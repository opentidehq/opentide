# exclusion_not_a_filter

The `raw` text of an exclusion does more than remove rows from the query.

Severity: error. Reported by `opentide validate` (check `schema`).

Each stage must be `where`, `filter`, `search` or `join kind=leftanti`, and the text starts with `|`. No `let`, control command or second statement.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    raw: |
      | project-away Account
```

## How to fix

Write the exclusion as a filter stage, such as `| where Account != "scanner"`, or use `match`.
