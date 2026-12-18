# invalid_uuid

An object's `metadata.uuid` is not a UUID v4.

Severity: error. Reported by `opentide validate` (uuid-format check). On an `objective::1.1`, a signal binding's `reuse`, and a signal definition's `uuid`, that is not a UUID v4 is reported as well, at `objective.signals[i].reuse` or `objective.signals[i].uuid` (schema check).

## Example

```yaml
metadata:
  uuid: 1234-abcd
```

```yaml
objective:
  signals:
    - reuse: not-a-uuid       # objective::1.1 binding
```

## How to fix

Replace it with a UUID v4 (`objective::1.0` does not check a definition's `uuid`); a binding's `reuse` is the UUID of the signal it reuses. If other objects already point at the old value, update those references in the same change.
