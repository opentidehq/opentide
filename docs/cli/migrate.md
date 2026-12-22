---
title: opentide migrate
description: Rewrite objects authored for an earlier opentide model so they validate under the current one.
---

# opentide migrate

Rewrites objects that an earlier opentide release accepted into the form the current one validates. Each subcommand is a dry run unless you pass `--apply`.

```bash
opentide migrate vocab-scope                   # report what would change (default)
opentide migrate vocab-scope --apply           # rewrite the objects
opentide migrate carbon-black-report --apply   # drop the Carbon Black Cloud block's report key
```

A schema revision (`objective::1.1`, `threat::1.1`) is not a subcommand: a document on the earlier revision keeps validating against the contracts that revision pins. To move a threat to `threat::1.1`, change `metadata.schema` and write `sequence::precedes` where it says `preceeds` (`opentide validate` warns `chaining_relation_deprecated` on `threat::1.0` and names the replacement). The Rust SDK does the same in memory (`TideObject::step`). See [schema revisions](../usage/concepts/schema-revision.md).

For vendor rule ids that 0.14 and earlier kept on rules, see [`deploy migrate-state`](./deploy.md#deploy-migrate-state).

## migrate vocab-scope

Re-prefixes the values of stage-scoped vocabulary fields: `Process` becomes `Host::Process`. Since 0.14.0, `threat.surface` and `objective.signals[].entities` author `<stage>::<key>`, so an object written before then stops validating until its values carry the stage.

It applies only mechanical outcomes:

- a key defined under exactly one stage takes that stage;
- a stage whose casing drifted (`host::Process`) takes the vocabulary's casing.

A key defined under several stages (`Account` is both `Host::Account` and `Cloud::Account`) is reported with its candidates and left untouched: choose the stage by hand, then run the command again.

Values are found by their path through the document, never by key name, so a Sentinel block's own `entities` key is never touched. Each value is replaced over the exact characters its scalar occupies, so comments, quoting, key order and line endings survive. Of a block scalar (`|`, `>`), only the text is replaced: its header, a comment there and the line breaks around the text stay. Every rewritten file is parsed again and compared with the intended result; a file that does not match is left unchanged and reported.

### Flags

| Flag | Purpose |
|------|---------|
| `--apply` | Rewrite the objects (default: dry run) |
| `--field <name>` | Limit to one scoped field (`surface`, `entities`); repeatable. Default: every scoped field |
| `--force` | Exit `0` even when values need a human decision |

### Exit codes

| Code | When |
|------|------|
| `0` | Nothing left to do, or `--force` |
| `1` | A file could not be rewritten safely and was left unchanged, `--field` names no scoped field, or there is no workspace: neither `.opentide/` nor `objects/` is in the folder or above it (`failure.code` `workspace_not_found`) |
| `2` | Values are defined under several stages and need a person to choose (`failure.code` `needs_human_decision`) |

## migrate carbon-black-report

Removes the `report` key from every rule's `carbon_black_cloud` block, in the workspace's rule folder (`paths.toml`'s, else `objects/rules`), and from every `[[modifiers]]` entry of `.opentide/configurations/platforms/carbon_black_cloud.toml` that writes it (an operation table left empty goes too). Since 1.4 each rule deploys as its own report, titled with its `name` and holding its IOC alone, so the block has no `report`; a block that still sets one fails `opentide validate` with [`carbon_black_report_removed`](./diagnostics.md#carbon_black_report_removed) ([Carbon Black Cloud reports](./deploy.md#carbon-black-cloud-reports)).

In a rule, the key's lines, and every line of its value, are deleted; nothing else is rewritten, so comments, key order and line endings survive. In the platform file, the key is removed from its table and the rest of the file is kept as written. Every edited file is parsed again and must read back as the file without the key (a rule as the rule without it, the platform file as the file without it in any modifier); a file that does not match (a block written in flow style, `{query: …, report: …}`, or a CRLF platform file with a string that breaks a line with a lone LF) is left unchanged and reported. A `report` key of another platform's block is left alone.

### Flags

| Flag | Purpose |
|------|---------|
| `--apply` | Rewrite the rules and the platform file (default: dry run) |

### Exit codes

| Code | When |
|------|------|
| `0` | Nothing left to do, or every file was rewritten (or would be, in a dry run) |
| `1` | A file could not be rewritten safely and was left unchanged (`failure.code` `issues_found`), or there is no workspace (`failure.code` `workspace_not_found`) |

## Source

`crates/opentide-cli/src/commands/migrate.rs`, `crates/opentide-cli/src/commands/migrate_carbon_black.rs`
