# rapid7_assess_expires

A `rapid7` rule with `action: assess` does not stay on.

Severity: warning. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). Rapid7 switches an assessing rule off after 7 days.

## Example

```yaml
configurations:
  rapid7:
    action: assess
```

## How to fix

Use `assess` to try a query, then change `action` to `alert`, `investigation` or `notable`.
