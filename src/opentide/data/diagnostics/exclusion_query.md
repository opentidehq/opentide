# exclusion_query

The query compiled with an exclusion fails the platform's offline check, and the query without it passes.

Severity: error. Reported by `opentide validate` (check `schema`).

The message names the entry, the tenants and the first error of the compiled query.

On HarfangLab, a Sigma condition that asks for every selection, such as `all of them`, takes no exclusion either: it would ask for the exclusion's own selection too. Name the selections instead (`all of selection_*`).

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    raw: "| where Account =="
```

## How to fix

Fix the `raw` text, or the field or value the message names, so that the query with the exclusion passes the check of the platform's language.
