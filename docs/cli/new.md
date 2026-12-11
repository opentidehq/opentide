---
title: opentide new
description: Scaffold a threat, objective, rule or Falco definition from the generated template, named the way lint expects and valid as soon as it is written.
---

# opentide new

Scaffold one object from the workspace's generated template. The new file validates as soon as it is written: required values nobody has chosen yet are filled with placeholders, and the command lists them so you replace them before review.

```bash
opentide new threat --name "Credential Dumping"
opentide new objective --name "Detect Credential Dumping" --threat 00000000-0000-4000-8001-000000000001
opentide new rule --name "Suspicious LSASS Access" --platform sentinel --objective 00000000-0000-4000-8002-000000000001
opentide validate --file objects/rules/suspicious-lsass-access.yaml
```

## Subcommands and options

| Subcommand | Options |
|------------|---------|
| `threat` | `--name`, `--path` |
| `objective` | `--name`, `--threat UUID` (repeatable: fills `objective.threats`), `--path` |
| `rule` | `--name`, `--platform` (repeatable: one configuration block each), `--objective UUID` (an objective or a signal UUID: fills `detection_model`), `--path` |
| `falco` | `--name`, `--path`. An organisation's Falco macro or list (`falco::1.0`, draft), under `objects/falco-definitions/`: set `falco.macro` or `falco.list` and its `condition` or `items` |

| Option | Purpose |
|--------|---------|
| `--name` | The object's `name`. The filename is its slug, or follows the `style` set in `lint.toml` (see below) |
| `--path` | A file to write, or a folder to write it in. A file name without `.yaml` or `.yml` gets `.yaml`, the only files the catalogue loads. Default: the family's folder from the workspace configuration (`objects/threats/`, `objects/objectives/`, `objects/rules/`, `objects/falco-definitions/`). opentide reads a family's objects from that folder only: a file written anywhere else (a folder below it, or outside the workspace) gets a warning that opentide will not index, validate, share, document or deploy it, and no `opentide validate --file` next step |
| `--platform` | `sentinel`, `microsoft_defender`, `splunk`, `sentinel_one`, `crowdstrike`, `harfanglab`, `carbon_black_cloud`, `elastic`, `sysdig`, `bitdefender`, `graylog`, `exabeam`, `google_secops` or `datadog` |
| `--objective`, `--threat` | The UUID of an object already in the catalogue; `--objective` also takes the UUID of a signal an objective defines (`objective.signals[].uuid`), which `detection_model` then names as written. A malformed UUID exits `2` with `usage_invalid_value`; one no object carries exits `2` with `reference_not_found` |

## What the new file holds

`new` starts from `.opentide/templates/<family>.<major>.<minor>.template.yaml` for the family's latest revision (`rule.1.1`), the template `opentide generate templates` writes, so the comments that list every optional key stay in the file. A rule keeps the commented blocks of the platforms it was given only; a comment under `configurations:` points at the template for the others. The editor's default revision in the workspace configuration can be older; a new object never starts on it, so `opentide rules unreviewed` does not list it for its schema. When the template or the family's JSON schema is missing, `new` runs `opentide generate templates schemas` first; its steps print, and `generated` in the JSON names them.

| Key | Value |
|-----|-------|
| `name` | `--name` |
| `metadata.uuid` | A fresh UUID v4. Signal UUIDs in an objective are fresh too |
| `metadata.created`, `modified` | Today, unquoted (`2026-10-23`) |
| `metadata.version` | `1` |
| `metadata.tlp` | `amber`, so a new object is never cleared for sharing by accident |
| `metadata.author` | Git's `user.name`, as `git config user.name` prints it from the workspace, read from the configuration files without the `git` program (conditional includes are not followed). Left out, with a warning, when it is not set |
| `metadata.organisation` | The `{uuid, name}` in `.opentide/configurations/organisation.toml`, which `opentide setup --org` writes ([setup](./setup.md#default-callback-flags)). It is configured once per repository: `new` never takes it from objects already written. Left out, with a warning, when no organisation is configured (run `opentide setup --org "<name>"`) or the file has no usable `uuid` and `name` (the warning says which is wrong) |
| Each `--platform` block | `enabled: true` and the first deployment status whose strategy is `INERT` (`DESIGN` by default), so the block deploys nothing until you move its status on. When no status has strategy `INERT`, the block is `enabled: false` and its status is a placeholder, with a warning |
| Detection logic in each block | Placeholders for what the platform needs to deploy: the `query`, Defender's `schedule.frequency` (`1H`), SentinelOne's `condition.single_event.query`, HarfangLab's `sigma` block, Sentinel's `scheduling.frequency` and `lookback` (`1h`), Datadog's first case `condition` (`a > 0`: `a` is the first query's default name) |
| Sentinel grouping | `grouping.event: SingleAlert` and `grouping.alert.enabled: false`, Sentinel's own defaults, which its deploy requires |
| `response` | The template's defaults (`alert_severity: Informational`), so a deploy never reads an empty block |
| CrowdStrike's `details.trigger` and `details.outcome` | Placeholders: `verbose` and `detection`, the first value each takes (`validate` holds both to a closed set, which the generated schema does not list) |
| Any other required value | A placeholder: the first value the generated schema allows, or `...` for free text. A required block whose keys are all optional keeps the defaults the template shows, or else gets its first key as a placeholder, so uncommenting another key keeps the YAML valid |

The filename follows the convention [`opentide lint`](./lint.md#filename-convention) checks, set by `style` under `[filenames]` in `lint.toml`, or under the object kind's own table (`[filenames.rules]`, for instance) when it sets one: `slugify(name)` by default (and under `style = "none"`), or the name itself, less the characters a file name cannot hold, under `style = "name"`. A stem Windows reserves for a device (`CON`, `PRN`, `AUX`, `NUL`, `CONIN$`, `CONOUT$`, `COM0`-`COM9`, `LPT0`-`LPT9`, `COM¹`-`COM³`, `LPT¹`-`LPT³`, in any case and with any extension) gets a `_` before it: `--name CON` writes `_con.yaml`. `-{uuid[:8]}` is appended when that stem is already taken in the folder. A file that misses its kind's `pattern` is still written, with a warning, since no name derives from a pattern. An invalid `lint.toml` exits `2` before anything is written. `new` never overwrites a file: a `--path` that exists, or a file that appears there while `new` runs, exits `1` with `path_exists`. A folder or file it cannot write (a read-only checkout, another user's folder) exits `1` with `path_not_writable`, naming the file and the system's reason, then `→ opentide explain path_not_writable`.

### Placeholders

Every line holding a placeholder ends in `# opentide:placeholder`. The file validates, so `validate` and the commit hook pass, but [`opentide lint`](./lint.md#placeholders) reports each marked line as a `placeholder` warning, and `lint --strict` in CI fails until you replace the value and delete the marker. An ATT&CK technique or a category picked to make the file valid is never mistaken for one somebody chose.

### Outside a workspace

`new` writes only into a workspace. When neither `.opentide/` nor `objects/` is in the directory `--repo` names, or the one discovery finds, it exits `1` with `workspace_not_found` and suggests `opentide setup`, the same test as `doctor`'s `workspace` check. Otherwise a stray `new` in your home directory would make it the workspace every folder below it discovers.

## Prompts

At an interactive terminal in `human` mode, `new` asks for a missing `--name` (`Threat name`, `Objective name`, `Rule name`), and for `new rule`, which enabled platforms to add blocks for (`Platform blocks`; space selects, enter for none). An empty answer is refused and the question asked again; Ctrl-C at a question stops the run (exit `130`). Everywhere else it never prompts: with `--json`, without a terminal, or under a coding agent, a missing `--name` exits `2` with `failure.code` `usage_needs_input` and `failure.argument` `--name`. A `--name` that is empty or only spaces is never asked for again: it exits `2` with `usage_invalid_value` (`--name cannot be empty`). `--platform`, `--objective` and `--threat` are optional and never block.

## Output

The outcome line names the file and how many placeholders it holds, a note says how to find them, and the next step validates the file. When the workspace has no template or schema for the family yet, `new` runs `opentide generate templates schemas` first, and its steps print above. This is a tutorial workspace:

```text illustrative
✓ Created objects/rules/suspicious-lsass-access.yaml · 4 placeholders to replace
  note: each ends in '# opentide:placeholder'; opentide lint lists them
→ opentide validate --file objects/rules/suspicious-lsass-access.yaml · check it
```

A rule block for a platform the workspace has not enabled is written anyway, with a warning: [`validate`](./validate.md) reports it the same way, and deploy skips it.

### JSON

`--json` adds these keys to the [envelope](./json-output.md):

| Key | Value |
|-----|-------|
| `path` | The new file, relative to the current directory when it is inside it, otherwise to the workspace |
| `file_path` | The same file, absolute |
| `uuid` | `metadata.uuid` |
| `type`, `schema` | The family and its schema identifier (`rule`, `rule::1.1`) |
| `name`, `author`, `organisation`, `platforms` | What was written; `author` and `organisation` are `null` when left out |
| `placeholders` | Dotted keys whose value is a placeholder to replace |
| `detail` | The note human output prints under the outcome line; absent when there is no placeholder. `placeholders` lists the keys |
| `generated` | The generation phases that ran first; absent when none did |

`summary` holds `created` and `placeholders`; `next_actions` holds the `opentide validate --file` command.

## Source

`crates/opentide-cli/src/commands/new.rs`, `crates/opentide-cli/src/commands/new/`
