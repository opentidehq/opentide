# rapid7_group_by

A `rapid7` threshold groups by too many keys.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `group_by` lists at most 3 keys.

## Example

```yaml
configurations:
  rapid7:
    threshold:
      min: 20
      within: 10m
      group_by: [source_ip, account, service, asset]
```

## How to fix

Keep at most 3 keys.
