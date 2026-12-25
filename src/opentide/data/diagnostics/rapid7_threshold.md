# rapid7_threshold

The counts of a `rapid7` threshold are not ones Rapid7 takes.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). A threshold has `min`, `max` or both, each a whole number from 1 to 5000, with `min` not above `max`.

## Example

```yaml
configurations:
  rapid7:
    threshold:
      min: 20
      max: 10
      within: 10m
```

## How to fix

Set `min`, `max` or both, from 1 to 5000, `min` first.
