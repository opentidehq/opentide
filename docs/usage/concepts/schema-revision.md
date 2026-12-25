---
title: Schema revision
description: Know which version field to change, and how to move objects to a new schema revision.
---

# Schema revision

Every opentide object has two version fields. Mixing them up is the most common authoring mistake.

```yaml
metadata:
  schema: rule::1.0
  version: 1
```

| Field | Answers | Change it when |
|-------|---------|----------------|
| `metadata.schema` | Which structure does this object follow? | You move it to a new revision |
| `metadata.version` | Which revision of this content is it? | You meaningfully change the detection logic |

`metadata.schema` selects the model and schema that check the object. `metadata.version` is your own marker, and Git holds the real history.

<Callout type="warn">
The two are independent. A rule at `version: 4` can still be `schema: rule::1.0`. Never use `version` to pick a schema file.
</Callout>

## What to do when

| Situation | Action |
|-----------|--------|
| You changed a rule's logic | Bump `metadata.version` |
| You upgraded opentide | Run `opentide generate` to refresh schema files |
| A new revision is available | Change `metadata.schema` when you are ready |
| Your editor stopped validating YAML | Run `opentide generate schemas` |

## Move to a new revision

New revisions only add to the old ones. Both work in the same repository, so you move objects one at a time:

1. Run `opentide generate schemas`. It writes a schema for each revision.
2. Set `metadata.schema` on the object you move.
3. Leave the others: they keep validating against their own revision.

### What each revision adds

| Revision | What changes |
|----------|--------------|
| `rule::1.1` | Adds optional `metadata.reviewed`, which `rule::1.0` rejects |
| `objective::1.1` | Adds `reuse: <signal uuid>`, a signal that reuses another objective's. `objective::1.0` rejects it |
| `threat::1.1` | Renames the chaining relation `preceeds` to `precedes` |

An `objective::1.0` document that only defines signals is valid `objective::1.1` once you change the schema.

To list rules that need a review, run [`opentide rules unreviewed`](../../cli/rules.md). `generate templates` leaves `reviewed` commented out, so a new file has no invented date.

### Move a threat to threat::1.1

Set `metadata.schema: threat::1.1` and rewrite each `preceeds` to `precedes`, keeping the stage. Nothing else changes. `opentide new threat` already writes `threat::1.1`.

| On | `preceeds` or `sequence::preceeds` |
|----|------------------------------------|
| `threat::1.0` | Valid, with the warning [`chaining_relation_deprecated`](../../cli/diagnostics.md#chaining_relation_deprecated) |
| `threat::1.1` | Error [`chaining_relation_unknown`](../../cli/diagnostics.md#chaining_relation_unknown), suggesting `sequence::precedes` |

## Files and names

| Thing | Format | Example |
|-------|--------|---------|
| Schema identifier | `{family}::{major}.{minor}` | `rule::1.0` |
| Specification | `specs/objects/{family}-{major}.{minor}.md` | `rule-1.0.md` |
| JSON Schema | `.opentide/schemas/{family}.{major}.{minor}.schema.json` | `rule.1.0.schema.json` |
| Template | `.opentide/templates/{family}.{major}.{minor}.template.yaml` | `rule.1.0.template.yaml` |
| Editor router | `.opentide/schemas/opentide.schema.json` | Picks a schema by `metadata.schema` |

### Point your editor at the router

The opentide VS Code extension needs no setup. For another JSON Schema tool, map `objects/**/*.yaml` to `opentide.schema.json`.

The router applies the schema each object names, and lists the valid identifiers. An unknown one is reported on `metadata.schema`.

Do not map a revision schema to a folder. `rule.1.0.schema.json` on `objects/rules/**` flags valid `rule::1.1` rules.

## Related

- [Versioning spec](/docs/specifications/specs/versioning/)
- [Metadata spec](/docs/specifications/specs/metadata/)
- [`opentide rules`](../../cli/rules.md)
