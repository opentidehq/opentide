# duplicate_id

Two object files carry the same UUID.

Severity: error. Reported by `opentide validate` (id-uniqueness check).

## Example

```text
objects/rules/a.yaml     metadata.uuid: 00000000-0000-4000-8003-000000000001
objects/rules/a-copy.yaml metadata.uuid: 00000000-0000-4000-8003-000000000001
```

A signal definition's `uuid` is an identifier like `metadata.uuid`: it may not repeat another definition's or an object's. UUIDs compare without regard to case. The finding is on every use after the first in index order (the families `threat`, `objective`, `rule`, the files of a family by path, then an object's `metadata.uuid` before its signals in list order), at `metadata.uuid` or `objective.signals[i].uuid`. A later definition is not in the signal library, so a binding of the UUID resolves to the first use, or is `invalid_ref` when that is not a definition.

## How to fix

Give the copy a fresh UUID v4. A copied file is the usual cause. Keep the UUID on the object that is already deployed or referenced, since references and deployment state follow the UUID.
