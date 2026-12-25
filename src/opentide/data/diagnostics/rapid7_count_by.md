# rapid7_count_by

A `rapid7` threshold counts distinct values of more than one key.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `count_by` lists at most 1 key.

## Example

```yaml
configurations:
  rapid7:
    threshold:
      min: 20
      within: 10m
      count_by: [account, service]
```

## How to fix

Keep one key.
