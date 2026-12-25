# rapid7_action

The `action` of a `rapid7` block is not one Rapid7 takes.

Severity: error. Reported by `opentide validate` on a `rapid7` block (rapid7-1.0, beta). `action` is `alert` (the default), `investigation`, `notable` or `assess`.

## Example

```yaml
configurations:
  rapid7:
    action: block
```

## How to fix

Write one of `alert`, `investigation`, `notable` or `assess`, or leave `action` out.
