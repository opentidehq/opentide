---
title: opentide migrate
description: Rewrite objects written for an earlier opentide so that they validate again.
---

# opentide migrate

`opentide migrate` rewrites old forms that validation no longer accepts. Every form is a dry run until you pass `--apply`.

## Pick the migration

| You see | Run |
|---------|-----|
| `exclusion_invalid` on a Sentinel or Defender entry with `query` or `tenant` | [`opentide migrate`](#old-sentinel-and-defender-exclusions) |
| Vocabulary values without a stage, such as `Process` | [`opentide migrate vocab-scope`](#migrate-vocab-scope) |
| `carbon_black_report_removed` | [`opentide migrate carbon-black-report`](#migrate-carbon-black-report) |
| Vendor rule ids written on rules | [`opentide deploy migrate-state`](./deploy-state.md#deploy-migrate-state) |

A new [schema revision](../usage/concepts/schema-revision.md), such as `threat::1.1`, needs no command. Change `metadata.schema` when you are ready.

```bash
# report what would change
opentide migrate --exclusions-owner soc --exclusions-expire-in 90d
# rewrite the rules
opentide migrate --exclusions-owner soc --exclusions-expire-in 90d --apply
opentide migrate vocab-scope --apply
opentide migrate carbon-black-report --apply
```

## Old Sentinel and Defender exclusions

A Sentinel or Microsoft Defender `exclusions` entry written with `query` or `tenant` is not read. `opentide validate` fails it with [`exclusion_invalid`](./diagnostics.md#exclusion_invalid), and the rule does not deploy.

`opentide migrate` rewrites those entries in every rule in your rules folder (from `paths.toml`, else `objects/rules`):

| Before | After |
|--------|-------|
| `query` | `raw`, with the same text |
| `tenant: a` | `tenants: [a]`. An empty or `null` tenant stays every tenant |
| `let` | `let`, unchanged |
| No `name` | `name: legacy-<n>`, see below |
| No `owner` | `owner`, from `--exclusions-owner` |
| No `expires`, with a tenant | `expires`: today (UTC) plus `--exclusions-expire-in` |

`<n>` is the entry's position in its list, from 1, zero-padded (`legacy-01` to `legacy-12`). Name order then matches list order. A taken name gets `-2` or `-3`.

opentide never invents an owner or an end date. If an entry needs an option you did not give, nothing is written in any file, and it exits `2`.

Values an entry already has are kept. Comments, key order and line endings survive, and files with no old entry are not touched.

### After you apply

Run `opentide validate`. It reports what only you can fix:

| Code | Fix |
|------|-----|
| `exclusion_unknown_tenant` | Name a tenant the platform has |
| `exclusion_let` | A `let` value is a list or a mapping |
| `exclusion_not_a_filter` | `query` did more than filter. Move it into the rule's `query` |

### Flags

| Flag | What it does |
|------|--------------|
| `--exclusions-owner <team>` | `owner` for each old entry that has none |
| `--exclusions-expire-in <n>d` | Last day of each tenant entry: `<n>` days from today |
| `--apply` | Rewrite the rules |

`--exclusions-expire-in` cannot exceed `max_lifetime` in [`exclusions.toml`](../usage/configuration.md#exclusions) (default `365d`). These flags belong to `opentide migrate` itself: before a subcommand, they are refused.

### Exit codes

| Code | When |
|------|------|
| `0` | Nothing to do, or every file was rewritten (or would be) |
| `1` | A file could not be rewritten safely (`issues_found`), or there is no workspace (`workspace_not_found`) |
| `2` | A missing or too long option (`needs_human_decision`, `missing_options`) |

<details>
<summary>Files left unchanged</summary>

opentide reads each rewritten file again. It leaves it unchanged, and reports it, if the result is not as planned or an entry still cannot be read:

- no `reason`,
- both `query` and `raw`,
- a `tenant` that is not a name,
- an entry written through a merge key (`<<`).

</details>

## migrate vocab-scope

Values in `threat.surface` and `objective.signals[].entities` are written `<stage>::<key>`. This adds the stage: `Process` becomes `Host::Process`.

```bash
opentide migrate vocab-scope
opentide migrate vocab-scope --apply
```

It applies only changes that need no choice:

- A key defined under exactly one stage takes that stage.
- A stage with the wrong casing (`host::Process`) takes the vocabulary's casing.

A key under several stages, such as `Account` (`Host::Account` or `Cloud::Account`), is reported and left alone. Choose by hand, then run again.

| Flag | What it does |
|------|--------------|
| `--apply` | Rewrite the objects |
| `--field <name>` | Only `surface` or `entities`. Repeatable |
| `--force` | Exit `0` even when values need your decision |

Comments, quoting, key order and line endings survive. A Sentinel block's own `entities` key is never touched. A file that does not read back as intended is left unchanged and reported.

| Code | When |
|------|------|
| `0` | Nothing left to do, or `--force` |
| `1` | A file could not be rewritten safely, `--field` names no scoped field, or there is no workspace (`workspace_not_found`) |
| `2` | Some values need you to choose (`needs_human_decision`) |

## migrate carbon-black-report

Removes the `report` key from every rule's `carbon_black_cloud` block, and from the `[[modifiers]]` in `carbon_black_cloud.toml`. Each rule now deploys as its own [report](../usage/platforms/carbon-black-cloud.md#carbon-black-cloud-reports), titled with its `name`, so the key is refused.

```bash
opentide migrate carbon-black-report
opentide migrate carbon-black-report --apply
```

- Only the key and its value are deleted. Comments, key order and line endings survive.
- A modifier table left empty is removed too.
- A `report` key in another platform's block is left alone.

`--apply` rewrites the files. It exits `0` when done, and `1` when a file cannot be edited safely (`issues_found`) or there is no workspace (`workspace_not_found`).

<details>
<summary>Files that cannot be edited safely</summary>

A block written in flow style (`{query: …, report: …}`) is left unchanged and reported. So is a CRLF platform file that has a string broken by a lone LF.

</details>

## Related

- [Exclusions](../usage/concepts/exclusions.md)
- [`opentide validate`](./validate.md)
- [Schema revision](../usage/concepts/schema-revision.md)
