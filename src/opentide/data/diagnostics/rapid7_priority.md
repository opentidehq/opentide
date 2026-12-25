# rapid7_priority

The priority of a `rapid7` rule, written or derived, is one Rapid7 does not take.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `priority` is `info`, `low`, `medium`, `high` or `critical`. `notable` and `assess` take no priority. An investigation is never `info`, also when the priority is derived from `response.alert_severity` (`Informational`, the default).

## Example

```yaml
configurations:
  rapid7:
    action: notable
    priority: high
```

## How to fix

Remove `priority` from a `notable` or `assess` rule. For an investigation, write `priority: low` or higher, or raise `response.alert_severity`.
