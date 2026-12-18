# self_signal

An entry of `objective.signals` on an `objective::1.1` document binds a signal (`reuse`) that the same objective defines: the UUID is the `uuid` of one of its own definition entries.

Severity: error. Reported by `opentide validate` (schema check), at `objective.signals[i].reuse`, on the binding.

## Example

```yaml
metadata:
  schema: objective::1.1
objective:
  signals:
    - name: Delta
      uuid: 00000000-0000-4000-8099-000000000204
      # ...
    - reuse: 00000000-0000-4000-8099-000000000204   # this objective defines it
```

## How to fix

An objective lists a signal once. Remove the binding: the definition above it already counts. UUIDs compare without regard to case, so a `reuse` that differs from the definition's `uuid` only in case is the same signal.
