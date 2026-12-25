# exclusion_query

The query compiled with an exclusion fails the KQL check, and the query without it passes.

Severity: error. Reported by `opentide validate` (check `schema`).

The message names the entry, the tenants and the first error of the compiled query.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    raw: "| where Account =="
```

## How to fix

Fix the `raw` text so the query followed by it is valid KQL.
