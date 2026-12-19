# chaining_relation_deprecated

A threat's chaining relation is a spelling its schema revision still accepts and a later one removes: `preceeds`, a misspelling of `precedes`, on `threat::1.0`.

Severity: warning. Reported by `opentide validate` (schema check); fails `--strict`.

## Example

```yaml
metadata:
  schema: threat::1.0
threat:
  chaining:
    - relation: sequence::preceeds   # deprecated: write sequence::precedes
      vector: 00000000-0000-4000-8001-000000000002
```

## How to fix

Write the relation `<stage>::<relation>` the warning's `suggestion` names (`sequence::precedes`). `threat::1.0` pins `chaining_relations::1.0`, which has only `preceeds`; `precedes` is a relation of `chaining_relations::2.0`, which `threat::1.1` pins. To move a threat to `threat::1.1`, set `metadata.schema: threat::1.1` and rewrite each `preceeds` to `precedes`: on `threat::1.1` the misspelling is [`chaining_relation_unknown`](#chaining_relation_unknown) with `sequence::precedes` as its suggestion.
