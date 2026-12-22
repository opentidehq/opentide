# invalid_uuid

An object's `metadata.uuid` is not a UUID v4, or, for a rule, not a UUID of a version from 1 to 8.

Severity: error. Reported by `opentide validate` (uuid-format check). A rule may keep the id it was imported with, such as a Sigma rule's `id` (HarfangLab's stock rules include version 1 UUIDs): its `metadata.uuid` is any UUID of version 1 to 8 written `8-4-4-4-12`, never the nil or the max UUID. Every other object's is a UUID v4. On an `objective::1.1`, a signal binding's `reuse`, and a signal definition's `uuid`, that is not a UUID v4 is reported by the same check, at `objective.signals[i].reuse` or `objective.signals[i].uuid`. A binding that already has another error (`binding_requires_1_1`, `signal_entry_mixed` or an unknown key) is reported for that error only.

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

Replace it with a UUID v4, or, for a rule, any UUID of version 1 to 8, such as the id it was imported with (`objective::1.0` does not check a definition's `uuid`); a binding's `reuse` is the UUID of the signal it reuses. If other objects already point at the old value, update those references in the same change.
