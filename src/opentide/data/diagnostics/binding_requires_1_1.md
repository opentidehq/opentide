# binding_requires_1_1

A signal binding (`reuse`) is written on an `objective::1.0` document, which only takes signal definitions.

Severity: error. Reported by `opentide validate` (schema check).

## Example

```yaml
metadata:
  schema: objective::1.0
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-000000000001   # a binding: only objective::1.1 has it
```

## How to fix

Set `metadata.schema` to `objective::1.1`, the revision that takes bindings; its definitions are the ones `objective::1.0` has, so no other line changes. Or write the signal out as a definition (`name`, `uuid`, `description`, `severity`, `methodology`, `entities`, `data`) and keep `objective::1.0`.
