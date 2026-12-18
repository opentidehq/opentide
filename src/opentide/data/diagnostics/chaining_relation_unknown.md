# chaining_relation_unknown

A threat's chaining relation is not a relation of the `chaining_relations` contract its schema revision pins.

Severity: error. Reported by `opentide validate` (schema check).

## Example

```yaml
threat:
  chaining:
    - relation: sequence::succeds
      vector: 00000000-0000-4000-8001-000000000002
```

## How to fix

Write the relation as `<stage>::<relation>` (`sequence::succeeds`), a relation of the `chaining_relations` vocabulary; the bare relation (`succeeds`) is accepted as a shorthand. `help` names the closest relation, scoped. A relation of another stage (`support::precedes`) is not a relation.

Two relations depend on the schema revision: `threat::1.0` pins `chaining_relations::1.0`, where `preceeds` is valid (with [`chaining_relation_deprecated`](#chaining_relation_deprecated)) and `precedes` is not; `threat::1.1` pins `chaining_relations::2.0`, where `precedes` replaces the misspelling and `sequence::preceeds` is this error, with `sequence::precedes` as its suggestion.
