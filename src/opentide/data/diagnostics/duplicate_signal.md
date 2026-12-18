# duplicate_signal

An entry of `objective.signals` on an `objective::1.1` document binds a signal (`reuse`) that an earlier binding of the same objective already names.

Severity: error. Reported by `opentide validate` (schema check), at `objective.signals[i].reuse`, on the later binding; the context holds `entry`, the position of the earlier one.

## Example

```yaml
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-00000000020a
    - reuse: 00000000-0000-4000-8099-00000000020A   # the same signal: case is ignored
```

## How to fix

Remove the second binding. A signal counts once toward an objective however often it is written.
