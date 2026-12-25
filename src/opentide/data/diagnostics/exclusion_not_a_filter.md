# exclusion_not_a_filter

The `raw` text of an exclusion does more than remove rows from the query.

Severity: error. Reported by `opentide validate` (check `schema`).

On a language of stages the text starts with `|`, and each stage only removes rows: `where`, `filter`, `search` or `join kind=leftanti` in KQL, `search`, `where` or `regex` in SPL, `WHERE` in ES|QL. No `let`, control command or second statement. On the other languages that take `raw`, it is one expression with no pipe.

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
