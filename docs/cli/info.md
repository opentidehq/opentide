---
title: opentide info
description: See what is in your workspace, what each platform can do and which rules cover an ATT&CK technique.
---

# opentide info

`info` answers questions about your workspace without opening YAML files. It reads only, and needs no credentials.

## Run it

```bash
opentide info
```

You get the version, one line per platform, and a count of your objects. A trimmed, illustrative example:

```text illustrative
  version  1.5.2
platforms  Microsoft Sentinel          enabled · deploy, validate, query, exclusions
           Sysdig Secure               disabled · deploy, exclusions
✓ 1 rule · 1 threat · 1 objective · 0 load errors
```

Here `validate` means the platform can check queries live on a tenant.

If some object files fail to load, the last line starts with `!`. Run [`opentide validate`](./validate.md) to find them. With `--strict` the run exits `1` (`issues_found`).

## Choose what to see

```bash
opentide info rules
opentide info --technique T1555.006 coverage
opentide info catalog
opentide info vocab surface
```

| Section | What you get | JSON keys |
|---------|--------------|-----------|
| none | Version, platforms and counts | `version`, `repo`, `counts`, `parse_error_count`, `platforms` |
| `rules` | UUID, name and platforms of each rule | `rules` (UUIDs) |
| `threats`, `objectives` | UUID and name | `threats`, `objectives` (UUIDs) |
| `coverage` | Rules covering a technique (needs `--technique`) | `coverage` |
| `vocab` | [Vocabulary versions](#vocabulary-versions), optionally for one `[name]` | `vocabularies` or `vocabulary` |
| `catalog` | [Everything and how it relates](#the-catalogue) | `objects`, `edges`, `signals`, `attack` |

| Option | What it does |
|--------|--------------|
| `--platform <id>` | Show one platform. Not with a section (exit `2`) |
| `--technique <id>` | ATT&CK technique, used with `coverage` |
| `--strict` | Exit `1` if any object file failed to load |

`--json` is a [global option](./global-options.md). Put it before `info`.

## Coverage lookup

You need both the `coverage` word and `--technique`, in any order. `--technique` alone shows no coverage.

```bash
opentide --json info --technique T1555.006 coverage
```

```json output-of="opentide --json info --technique T1555.006 coverage"
{
  "coverage": {
    "technique": "T1555.006",
    "rules": ["..."],
    "count": 1,
    "own": ["..."],
    "inherited": [],
    "matched_techniques": ["T1555.006"],
    "rule_coverage": ["..."]
  }
}
```

A rule covers a technique in one of two ways:

- **Own:** the rule lists it in `techniques`. This is the stronger claim.
- **Inherited:** it comes from the objective or signal in `detection_model`. If that objective lists none, it comes from the objective's threats.

A technique also matches its sub-techniques: `T1555` finds rules on `T1555.006`. A sub-technique does not match its parent. Case does not matter.

The MCP [`coverage`](../mcp/tools.md#coverage) tool, the [TUI](./tui.md), generated docs and exports count the same way.

### Indirect coverage

A rule can also partly cover other objectives that reuse its signal. See [indirect coverage](../usage/concepts/indirect-coverage.md). It never changes `rules` or `count`.

Without `--json`, a table of these appears under the rules. In JSON, `rule_coverage` has one entry per rule:

```json
{
  "rule": "00000000-0000-4000-8003-000000000104",
  "direct": "00000000-0000-4000-8002-000000000101",
  "scope": null,
  "indirect": [
    {
      "objective": "00000000-0000-4000-8002-000000000104",
      "reason": "shares",
      "partial": true,
      "via": ["00000000-0000-4000-8099-000000000101"],
      "threats": ["00000000-0000-4000-8001-000000000101", "00000000-0000-4000-8001-000000000104"]
    }
  ]
}
```

<details>
<summary>What each key means</summary>

| Key | Meaning |
|-----|---------|
| `rule` | The rule's UUID |
| `direct` | The objective the rule implements |
| `scope` | The signal, if `detection_model` names one, else `null` |
| `indirect` | Other objectives that include one of the rule's signals |
| `objective` | That objective's UUID |
| `reason` | `owns` if it defines the signal, `shares` if it reuses it |
| `partial` | Always `true` |
| `via` | The signals the rule implements that it includes |
| `threats` | The threats it lists |

UUIDs other than `rule` are lower case. A rule with no valid `detection_model` has no entry.

</details>

## Get JSON

`info` returns the same envelope as other commands: see [JSON output](./json-output.md). Logs go to stderr. In the [tutorial](../usage/tutorial.md) repository:

```bash
opentide --json info --platform sentinel
```

```json output-of="opentide --json info --platform sentinel"
{
  "version": "...",
  "repo": "...",
  "counts": { "rules": 1, "threats": 1, "objectives": 1 },
  "parse_error_count": 0,
  "platforms": [
    { "name": "sentinel", "enabled": true, "can_deploy": true, "can_validate": true, "can_query": true, "backtest": { "state": "available", "fidelity": "replayed" }, "exclusions": { "mode": "inline", "state": "available" }, "maturity": "stable", "tenants": [] }
  ],
  "ok": true,
  "status": "completed",
  "message": "Completed successfully",
  "schema_version": 1,
  "command": "info",
  "duration_ms": "...",
  "exit_code": 0,
  "summary": {},
  "next_actions": [],
  "failure": null
}
```

A section's document replaces `version` to `platforms` with its own keys. `summary` holds the four counts, including `load_errors`.

| Platform key | Values |
|--------------|--------|
| `backtest.state` | `available`, `pending` or `unsupported` ([backtest](./backtest.md)) |
| `backtest.fidelity` | `native`, `replayed`, `estimated` or `null` |
| `exclusions.mode` | `inline`, `native` or `unsupported` |
| `exclusions.state` | `available`, `pending` or `unsupported` |
| `maturity` | `stable`, or `beta` for a platform never checked on a tenant |
| `reason` | What was never checked; only a `beta` platform has it |

`validate` and a deploy also log one `platform_beta` line for each beta platform they work on. It is a log line on stderr, hidden only by `--quiet`: it is not a finding, and changes neither `--strict` nor the exit code.

### Tenants and credentials

Each platform lists its `[[tenants]]`, so a tool can show them without reading TOML:

```json illustrative
{
  "name": "sentinel",
  "tenants": [
    { "name": "prod", "description": "Production workspace", "strategies": ["RELEASE"], "manual": false,
      "variables": [ { "name": "AZURE_CLIENT_ID", "set": true }, { "name": "AZURE_CLIENT_SECRET", "set": false } ] }
  ]
}
```

| Key | Content |
|-----|---------|
| `name`, `description` | From the tenant's table |
| `strategies` | `PREVIEW`, `RELEASE`, or both when the file sets none |
| `manual` | `true` if only rules that name the tenant reach it |
| `variables` | Each `$VAR` or `${VAR}` in `[tenants.setup]`, and whether it is set |

Variable values and other setup values are never printed. A value that only starts with `$` is a literal, not a variable. [`opentide doctor`](./doctor.md) reports the same variables.

## The catalogue

`info catalog` prints every object, the links between them and the ATT&CK Enterprise matrix in one document. Editors use it to draw trees and coverage graphs.

```bash
opentide --json info catalog
```

```json output-of="opentide --json info catalog"
{
  "summary": { "rules": 1, "threats": 1, "objectives": 1, "load_errors": 0, "objects": 3 }
}
```

| Part | Holds |
|------|-------|
| `objects` | One row per threat, objective and rule |
| `edges` | One per reference, with `missing: true` if it points at nothing |
| `signals` | The signals inside objectives |
| `attack` | Tactics and techniques of the matrix |

A file that did not load still has a row, with `load_error`. Key such rows by `path`. A duplicate UUID row has `uuid: null`.

<details>
<summary>Fields of objects, edges, signals and attack</summary>

**`objects`**, threats first, then by path:

| Key | Content |
|-----|---------|
| `uuid`, `type`, `schema`, `name` | Identity |
| `path`, `file_path`, `line` | Relative path, absolute path and line of `name:` |
| `tlp`, `author`, `created`, `modified`, `reviewed` | From `metadata`, or `null` |
| `platforms` | A rule's blocks: `id`, `enabled`, `status`, `strategy` |
| `deployment` | A rule's [recorded ids](../usage/concepts/deployment-state.md): `platform`, `tenant`, `deployed`, `rule_id` |
| `techniques` | `own` and `inherited` ATT&CK ids |
| `tactics` | Tactics of those techniques, in matrix order |
| `actors` | Actors of the related threats |
| `load_error` | `null`, or `code`, `message`, `line` (`yaml_parse`, `missing_uuid`, `duplicate_id`) |

**`edges`** have `from`, `to`, `kind`, `field_path`, `relation` and `missing`:

| `kind` | From and to | Read from |
|--------|-------------|-----------|
| `covers` | objective to threat | `objective.threats` |
| `implements` | rule to objective or signal | `detection_model` |
| `parent` | signal to parent signal | `objective.signals[].parent` |
| `chains` | threat to threat | `threat.chaining` |
| `technique` | object to ATT&CK id | `mitre_attack`, `techniques` |
| `logsource` | signal to log source | `objective.signals[].data.logsources` |

**`signals`** are `uuid`, `name`, `objective` and `parent`.

**`attack`** holds `tactics` (`id`, `shortname`, `name`, `techniques`) and `techniques` keyed by id (`name`, `parent`, `subtechniques`).

</details>

## Vocabulary versions

Each object schema pins a field to one revision of a vocabulary. This view shows which revision a field checks against and how many keys it allows.

```bash
opentide info vocab
opentide --json info vocab surface
```

```json output-of="opentide --json info vocab surface"
{
  "vocabulary": {
    "name": "surface",
    "title": "Threat Surface",
    "entries": "...",
    "removed": "...",
    "latest_revision": "...",
    "staged": true,
    "key": "name",
    "stages": ["OS", "Application", "Authentication", "Cloud", "Infrastructure", "Security", "IoT", "Protocol"],
    "pins": [
      {
        "schema": "threat::1.0",
        "field": "threat.surface",
        "revision": "1.0",
        "defined": true,
        "admitted": "...",
        "scoped": true
      },
      {
        "schema": "threat::1.1",
        "field": "threat.surface",
        "revision": "1.0",
        "defined": true,
        "admitted": "...",
        "scoped": true
      }
    ]
  }
}
```

The name is the vocabulary's file name without `.vocab.toml`, such as `surface` or `att&ck`. An unknown name exits `2` and suggests the closest one, as does a name after another section.

| Table | What it shows |
|-------|---------------|
| Revisions | Each revision, the keys it adds and removes, and how many it allows |
| Pins | Each schema field, its pinned revision and the number of keys allowed |

In Pins, `Scoped: yes` means you write `<stage>::<key>`, such as `OS::Windows`. A revision shown as `(undefined)` has no matching key.

Only vocabularies shipped with opentide are listed, whatever `--data` or `OPENTIDE_DATA_ROOT` say.

## Related

- [`opentide validate`](./validate.md)
- [`opentide tui`](./tui.md): browse coverage interactively
- [JSON output](./json-output.md)
- [Object model](../usage/concepts/object-model.md)
