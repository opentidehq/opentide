# signal_entry_mixed

An entry of `objective.signals` on an `objective::1.1` document is not exactly one of a binding and a definition: it has `reuse` and a definition field, or it has neither.

Severity: error. Reported by `opentide validate` (schema check).

## Example

```yaml
metadata:
  schema: objective::1.1
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-000000000001
      name: Suspicious logon        # a definition field beside `reuse`
```

## How to fix

An entry is one or the other. A binding is `reuse` alone: the name, description, severity and data come from the signal it names. To define a signal here, remove `reuse` and write the definition in full; to reuse one, remove every other key. An entry with no keys, or with none of the definition fields and no `reuse`, is neither: write the definition or the binding it was meant to be.
