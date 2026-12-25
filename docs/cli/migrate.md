---
title: opentide migrate
description: Rewrite objects authored for an earlier opentide model so they validate under the current one.
---

# opentide migrate

Rewrites objects that an earlier opentide release accepted into the form the current one validates. Without a subcommand it rewrites [the old exclusion entries](#old-sentinel-and-defender-exclusions). Every form is a dry run unless you pass `--apply`.

```bash
opentide migrate --exclusions-owner soc --exclusions-expire-in 90d          # report what would change
opentide migrate --exclusions-owner soc --exclusions-expire-in 90d --apply  # rewrite the rules
opentide migrate vocab-scope                   # report what would change (default)
opentide migrate vocab-scope --apply           # rewrite the objects
opentide migrate carbon-black-report --apply   # drop the Carbon Black Cloud block's report key
```

A schema revision (`objective::1.1`, `threat::1.1`) is not a subcommand: a document on the earlier revision keeps validating against the contracts that revision pins. To move a threat to `threat::1.1`, change `metadata.schema` and write `sequence::precedes` where it says `preceeds` (`opentide validate` warns `chaining_relation_deprecated` on `threat::1.0` and names the replacement). The Rust SDK does the same in memory (`TideObject::step`). See [schema revisions](../usage/concepts/schema-revision.md).

For vendor rule ids that 0.14 and earlier kept on rules, see [`deploy migrate-state`](./deploy-state.md#deploy-migrate-state).

## Old Sentinel and Defender exclusions

A Sentinel or Microsoft Defender `exclusions` entry written with `query` or `tenant` is not read: `opentide validate` fails it with [`exclusion_invalid`](./diagnostics.md#exclusion_invalid) and the rule does not deploy. `opentide migrate` rewrites every such entry of the rules in the workspace's rule folder (`paths.toml`'s, else `objects/rules`):

| Before | After |
|--------|-------|
| `query` | `raw`, the same text |
| `tenant: a` | `tenants: [a]`; an empty or `null` tenant stays every tenant |
| `let` | `let`, unchanged |
| no `name` | `name: legacy-<n>`, `<n>` the entry's position in the list from 1, zero-padded to the width of the count (`legacy-01` to `legacy-12`) so that name order, the order entries compile in, is the list's order, with `-2`, `-3` when the list or `exclusions.toml` has that name |
| no `owner` | `owner`, from `--exclusions-owner` |
| no `expires`, with a tenant | `expires`, today (UTC) plus `--exclusions-expire-in` |

An owner and an end are never invented. While an entry needs an option you did not give, nothing is written, in any file, and the command exits `2`. An entry with no tenant gets no `expires`. What an entry already holds is kept.

The new keys go in before the entry's first key and the renamed ones are replaced where they stand, so comments, key order and line endings survive. A file with no old entry is not touched. Every rewritten file is read again, and is left unchanged and reported when it does not read back as planned or an entry still cannot be read: no `reason`, both `query` and `raw`, a `tenant` that is not a name, or an entry written through a merge key (`<<`).

After the rewrite, run `opentide validate`. It reports what only you can fix: a tenant that the platform does not have (`exclusion_unknown_tenant`), a `let` value that is a list or a mapping (`exclusion_let`), and a `query` that was more than a filter (`exclusion_not_a_filter`: move it into the rule's `query`).

### Flags

| Flag | Purpose |
|------|---------|
| `--exclusions-owner <team>` | The `owner` of each old entry that has none |
| `--exclusions-expire-in <n>d` | The last day of each old entry of a tenant: `<n>` days from today. No more than `max_lifetime` of [`exclusions.toml`](../usage/configuration.md#exclusions) (`365d` by default) |
| `--apply` | Rewrite the rules (default: dry run) |

These flags belong to `opentide migrate` alone: given before a subcommand, they are refused.

### Exit codes

| Code | When |
|------|------|
| `0` | Nothing left to do, or every file was rewritten (or would be, in a dry run) |
| `1` | A file could not be rewritten safely and was left unchanged (`failure.code` `issues_found`), or there is no workspace (`failure.code` `workspace_not_found`) |
| `2` | An entry needs `--exclusions-owner` or `--exclusions-expire-in` (`failure.code` `needs_human_decision`, `missing_options` names them), or `--exclusions-expire-in` is past `max_lifetime` |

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

Removes the `report` key from every rule's `carbon_black_cloud` block, in the workspace's rule folder (`paths.toml`'s, else `objects/rules`), and from every `[[modifiers]]` entry of `.opentide/configurations/platforms/carbon_black_cloud.toml` that writes it (an operation table left empty goes too). Since 1.4 each rule deploys as its own report, titled with its `name` and holding its IOC alone, so the block has no `report`; a block that still sets one fails `opentide validate` with [`carbon_black_report_removed`](./diagnostics.md#carbon_black_report_removed) ([Carbon Black Cloud reports](../usage/platforms/carbon-black-cloud.md#carbon-black-cloud-reports)).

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

`crates/opentide-cli/src/commands/migrate.rs`, `crates/opentide-cli/src/commands/migrate_carbon_black.rs`, `crates/opentide-cli/src/commands/migrate_exclusions.rs`
