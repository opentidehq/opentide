---
title: opentide new
description: Create a new threat, objective or rule file that already validates.
---

# opentide new

`new` writes one object file from your workspace's template. It is valid as soon as it is written: values you have not chosen yet are placeholders to replace.

## Create your objects

Create the threat first, then the objective that covers it, then the rule. Use the `metadata.uuid` of one object in the next command.

```bash
opentide new threat --name "Credential Dumping"
opentide new objective --name "Detect Credential Dumping" --threat <threat-uuid>
opentide new rule --name "Suspicious LSASS Access" --platform sentinel --objective <objective-uuid>
opentide validate --file objects/rules/suspicious-lsass-access.yaml
```

The last line of `new` tells you what to do next. An illustrative run:

```text illustrative
✓ Created objects/rules/suspicious-lsass-access.yaml · 4 placeholders to replace
  note: each ends in '# opentide:placeholder'; opentide lint lists them
→ opentide validate --file objects/rules/suspicious-lsass-access.yaml · check it
```

## Replace the placeholders

Each placeholder line ends in `# opentide:placeholder`. `validate` and the commit hook pass with them, but [`lint --strict`](./lint.md#placeholders) fails in CI until you replace the value and delete the comment.

## Options

| Subcommand | Options |
|------------|---------|
| `threat` | `--name`, `--path` |
| `objective` | `--name`, `--threat` (repeatable), `--path` |
| `rule` | `--name`, `--platform` (repeatable), `--objective`, `--path` |

| Option | What it does |
|--------|--------------|
| `--name` | The object's name. The file name comes from it |
| `--platform` | `sentinel`, `microsoft_defender`, `splunk`, `sentinel_one`, `crowdstrike`, `harfanglab`, `carbon_black_cloud`, `elastic`, `sysdig`, `bitdefender`, `graylog`, `exabeam`, `google_secops`, `datadog` or `rapid7` |
| `--objective` | UUID of an objective or one of its signals. Fills `detection_model` |
| `--threat` | UUID of a threat. Fills `objective.threats` |
| `--path` | A file or folder to write to. Default: the folder for that kind of object |

A `--path` file name without `.yaml` or `.yml` gets `.yaml`. A file written outside the object folders is not read by opentide, and you get a warning.

A malformed UUID exits `2` (`usage_invalid_value`). One that no object has exits `2` (`reference_not_found`).

## When it asks and when it fails

At a terminal, `new` asks for a missing `--name`, and for a rule, which platforms to add. Press space to select and enter to confirm. Ctrl-C exits `130`.

With `--json`, without a terminal or under a coding agent, it never asks. A missing `--name` exits `2` (`usage_needs_input`), and an empty one exits `2` (`usage_invalid_value`).

| Failure | Exit | Code |
|---------|:----:|------|
| Not in a workspace | `1` | `workspace_not_found` |
| The file already exists (`new` never overwrites) | `1` | `path_exists` |
| The folder or file cannot be written | `1` | `path_not_writable` |
| `lint.toml` is invalid | `2` | |

## What the new file holds

The template keeps comments that list every optional key. A rule keeps the commented block of the platforms you named; the template has the others. If templates or schemas are missing, `new` generates them first.

| Value | What you get |
|-------|--------------|
| `metadata.uuid` | A new UUID, also for each signal |
| `created`, `modified`, `version` | Today, and version `1` |
| `tlp` | `amber`, so nothing is cleared for sharing by accident |
| `author` | Your git `user.name`, else left out with a warning |
| `organisation` | From `organisation.toml`, else left out with a warning |
| Platform blocks | `enabled: true` in a status that deploys nothing (`DESIGN`) |
| Required values | Placeholders |

Set the organisation once with `opentide setup --org "<name>"` ([setup](./setup.md#default-callback-flags)).

<details>
<summary>Defaults and placeholders per platform</summary>

- `author` is read from git's configuration files. Conditional includes are not followed.
- With no status that deploys nothing, the block is `enabled: false` with a placeholder status, and a warning.
- Detection logic the platform needs is a placeholder: `query`, Defender's `schedule.frequency` (`1H`), SentinelOne's `condition.single_event.query` and HarfangLab's `sigma` block.
- Also Sentinel's `scheduling.frequency` and `lookback` (`1h`) and Datadog's first case `condition` (`a > 0`).
- Sentinel also gets `grouping.event: SingleAlert` and `grouping.alert.enabled: false`, which its deploy requires.
- `response` keeps the template's defaults (`alert_severity: Informational`).
- CrowdStrike's `details.trigger` and `details.outcome` start as `verbose` and `detection`.
- Other required values are the first value the schema allows, or `...` for text.

</details>

A rule block for a platform you have not enabled is written with a warning. [`validate`](./validate.md) reports it, and `deploy` skips it.

### File names

The name follows your [`lint` filename convention](./lint.md#filename-convention), `slugify(name)` by default. If that name is taken, `-{uuid[:8]}` is added. A file that misses your `pattern` is still written, with a warning.

A Windows device name such as `CON` gets a `_` in front (`_con.yaml`).

## JSON

`--json` adds these keys to the [envelope](./json-output.md):

| Key | Value |
|-----|-------|
| `path`, `file_path` | The new file, relative and absolute |
| `uuid`, `type`, `schema` | Such as `rule` and `rule::1.1` |
| `name`, `author`, `organisation`, `platforms` | What was written; `null` when left out |
| `placeholders` | Dotted keys to replace |
| `detail` | The note shown to people, if there are placeholders |
| `generated` | What was generated first, if anything |

`summary` holds `created` and `placeholders`. `next_actions` holds the `validate` command.

## Related

- [`opentide lint`](./lint.md)
- [`opentide validate`](./validate.md)
- [Object model](../usage/concepts/object-model.md)
- [Tutorial](../usage/tutorial.md)
