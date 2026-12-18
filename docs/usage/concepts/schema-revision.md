---
title: Schema revision
description: Why every object has two version fields, what each one controls, and how schema revisions coexist.
---

# Schema revision

Every opentide object carries **two** version-like fields, and mixing them up is the single most common authoring mistake. This page explains what each controls and why they are separate.

## Two fields, two jobs

| Field | Example | Answers | Authoritative history |
|-------|---------|---------|-----------------------|
| `metadata.schema` | `rule::1.0` | *Which structure does this object follow?* | The specification |
| `metadata.version` | `1.2.0` | *Which revision of this object's content?* | Git |

- **`metadata.schema`** — the **structural schema revision**. It selects the validation model and the generated `rule.1.0.schema.json` your editor and CLI check against. It changes only when the *shape* of the object changes (new required fields, renamed structures), which is rare and governed by the [specifications](/docs/specifications/specs/versioning/).
- **`metadata.version`** — the **instance content version**. It is your semver-style marker for how a specific detection has evolved. Bump it when you meaningfully change the rule's logic. The real, line-by-line history lives in git.

<Callout type="warn">
Never use `metadata.version` to select a schema file. Content revisions and structural revisions are independent — a rule at content `version: 4` can still be `schema: rule::1.0`.
</Callout>

## Naming conventions

The schema identifier maps predictably to files and specs:

| Layer | Format | Example |
|-------|--------|---------|
| Schema identifier | `{family}::{major}.{minor}` | `rule::1.0` |
| Specification file | `specs/objects/{family}-{major}.{minor}.md` | `rule-1.0.md` |
| JSON Schema artifact | `.opentide/schemas/{family}.{major}.{minor}.schema.json` | `rule.1.0.schema.json` |
| Template artifact | `.opentide/templates/{family}.{major}.{minor}.template.yaml` | `rule.1.0.template.yaml` |
| IDE router | `.opentide/schemas/opentide.schema.json` | `objects/**/*.yaml`, routed by `metadata.schema` |

The router `opentide.schema.json` is the entry point for a JSON Schema tool (an editor's YAML extension, a CI linter) that you map `objects/**/*.yaml` to: the router applies the revision schema named in each object's `metadata.schema`. `opentide setup vscode` no longer maps it, because the opentide VS Code extension checks objects with the language server. The router:

- `metadata.schema` completes to the registered object identifiers (`objective::1.0`, `objective::1.1`, `rule::1.0`, `rule::1.1`, `threat::1.0`, `threat::1.1`). An unknown identifier is reported on that field with the valid values.
- Each identifier has one `if`/`then` branch, combined with `allOf`. Only the branch whose identifier matches applies, so a `rule::1.1` object is checked against `rule.1.1.schema.json` and nothing else.
- Branches reference the revision schemas by relative file name, so they resolve to the files next to the router in `.opentide/schemas/`.

Map the router, not a revision schema. A folder mapping such as `objects/rules/**/*.yaml` → `rule.1.0.schema.json` checks every rule against `rule::1.0` and flags valid `rule::1.1` objects.

## How revisions coexist

Schema revisions are additive. When a new revision such as `rule::1.1` ships, both revisions can exist in the same repo at once:

1. `opentide generate schemas` emits **both** `rule.1.0.schema.json` and `rule.1.1.schema.json`.
2. The IDE router adds a branch and a `metadata.schema` value for each identifier, and routes objects by their declared `metadata.schema`.
3. Objects opt in individually by setting `metadata.schema: rule::1.1`. Objects that still declare `rule::1.0` keep validating against `1.0` until you migrate them.

This means a schema upgrade never forces a big-bang migration — you move objects over at your own pace.

`rule::1.1` is that kind of revision. It adds optional `metadata.reviewed` and changes nothing else. `rule::1.0` stays valid and rejects the field. `opentide generate schemas` writes both `rule.1.0.schema.json` and `rule.1.1.schema.json`. `opentide generate templates` writes both templates and leaves `reviewed` commented out, so a new file does not invent a review date. List stale rules with [`opentide rules unreviewed`](../../cli/rules.md).

`objective::1.1` is another. It adds one shape of `objective.signals` entry, a binding (`reuse: <signal uuid>`) that reuses a signal another objective defines, and changes nothing else: a definition-only `objective::1.0` is a valid `objective::1.1` once `metadata.schema` says so, and `objective::1.0` stays valid and rejects `reuse`. `opentide generate schemas` writes both `objective.1.0.schema.json` and `objective.1.1.schema.json`, so an editor offers `reuse` on `objective::1.1` documents only.

`threat::1.1` is the same kind of revision, for a vocabulary rename. `preceeds`, the chaining relation of `sequence`, was a misspelling of `precedes`; `chaining_relations::2.0` renames it, and a published revision never moves its pins, so `threat::1.1` pins `chaining_relations::2.0` and `threat::1.0` keeps `chaining_relations::1.0`. On `threat::1.0` `preceeds` and `sequence::preceeds` stay valid and [`chaining_relation_deprecated`](../../cli/diagnostics.md#chaining_relation_deprecated) warns, naming `sequence::precedes`; on `threat::1.1` they are [`chaining_relation_unknown`](../../cli/diagnostics.md#chaining_relation_unknown), with `sequence::precedes` as the suggestion. To move a threat over, set `metadata.schema: threat::1.1` and rewrite each `preceeds` to `precedes` (keep the stage as written); nothing else changes. `opentide new threat` writes `threat::1.1`.

## What to do when

| Situation | Action |
|-----------|--------|
| You changed a rule's detection logic | Bump `metadata.version` |
| You upgraded the opentide package | Run `opentide generate` to refresh schema artifacts |
| A new schema revision is available | Migrate objects to the new `metadata.schema` when ready |
| Your editor stopped validating YAML | Regenerate: `opentide generate schemas` |

<Callout type="info">
Implementation detail: how opentide resolves identifiers to models and runs migrations is internal to its Rust core (`crates/opentide-schema`). Authors only need the `metadata.schema` value.
</Callout>

## Normative reference

- [Versioning spec](/docs/specifications/specs/versioning/) — the rules for how revisions are numbered and deprecated.
- [Metadata spec](/docs/specifications/specs/metadata/) — the full `metadata` field contract.
