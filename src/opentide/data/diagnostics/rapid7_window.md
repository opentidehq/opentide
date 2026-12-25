# rapid7_window

The window of a `rapid7` threshold is not one Rapid7 takes.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `within` is required: a whole number of minutes or hours (`5m`, `2h`), at most `24h` (`1440m`).

## Example

```yaml
configurations:
  rapid7:
    threshold:
      min: 20
      within: 2d
```

## How to fix

Write the window in minutes or hours, at most 24 hours.
