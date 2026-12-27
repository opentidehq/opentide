---
title: Configuration models
description: "See how each configuration file is checked, and what its error codes mean."
---

# Configuration models

opentide checks the files under `.opentide/configurations/` against a model each. Read this page when a configuration finding appears, or when you need a file's JSON Schema.

## Check the configuration

```bash
opentide validate --check configuration
```

From Python:

```python
from opentide import Workspace

validation = Workspace.open(".").validate(check="configuration")
codes = [issue["code"] for issue in validation.report["issues"]]
```

The language server checks the file you are editing, with the same codes and field paths.

## How files are checked

A file of yours is a partial override. It is merged onto the bundled file first, so required keys apply to the merged result. Unknown keys are rejected.

- A `$NAME` placeholder is valid for any tenant `setup` key. The variable is read when the tenant loads.
- An error never repeats a value from a `setup` table, since it holds credentials.
- In `backtest.toml`, which holds no credential, errors show the value.
- An unknown top-level array in `sharing.toml`, such as `[[opencti]]`, is skipped with `unknown_connector`.

## Codes

| Code | Severity | Raised for |
|------|----------|------------|
| `missing_field` | error | A required key is missing from the merged document |
| `unknown_key` | error | A key the model does not declare |
| `schema_validation` | error | A value of the wrong type or outside its allowed values |
| `promotion_target_unknown` | error | `promotion.promotion_target` is not a `[[statuses]]` name |
| `asset_unknown` | warning | A visibility log source or detector names an undeclared asset |
| `modifier_legacy_syntax` | error | A `[[modifiers]]` entry uses the removed `modifications` table. The message names the rewrite |
| `modifier_invalid` | error | A [modifier](../usage/configuration.md#modifiers) cannot apply: unknown field, wrong value or bad condition |
| `config_parse` | error | The text is not valid TOML |
| `not_a_configuration_file` | warning | The path is not a file opentide reads, or has no model (`resources.toml`) |

A `[[responders]]` entry that does not match its model is a warning. The entry is kept if it has a name, and skipped if not.

A platform plugin's file takes `[platform]`, `[[modifiers]]` (their paths are not checked) and `[[tenants]]` with `name`, `description`, `strategies`, `manual`, `parameters` and `setup`. Any other key is `unknown_key`. `[tenants.setup]` takes any key: only its `ssl` is checked.

### Retired files

`global.toml`, `schema.toml` and a `systems/` folder are not read. Every command refuses them with `retired_configuration_file`, naming the replacement.

A path under `configurations/sharing/` returns `sharing_directory`. A path under `.opentide/schemas/` is not a configuration file.

### Sharing findings

`sharing.toml` returns the codes of the [sharing spec](/docs/specifications/specs/sharing/):

| Severity | Codes |
|----------|-------|
| Error | `missing_field`, `duplicate_name`, `name_invalid`, `unknown_key`, `max_tlp_unknown`, `organisation_uuid_invalid`, `object_type_unknown`, `sharing_directory`, `rule_status_unknown` |
| Warning | `api_key_literal`, `unknown_connector` |

`api_key` must be `${NAME}`, with an uppercase name. A literal key is a warning that names the block, never the key.

A field path points into the file: `("misp", "<index>", "<key>")`, with the block name in `context.block`. A finding about a block that an earlier layer holds has an empty path, and `context.layer` and `context.index` say where it is.

## Declare datasets in visibility.toml

A log source in `visibility.toml` is one dataset, and its `name` is that dataset:

| Platform | `name` is |
|----------|-----------|
| `sentinel`, `microsoft_defender` | The KQL table |
| `splunk` | The sourcetype |
| `elastic` | The index pattern |

It takes `name`, `description`, `system`, `tenants`, `assets`, `references` and `columns`. `columns` maps a column name to a `type` (from the system's types) and an optional `description`.

`*` in a name matches any characters. The query checks of `validate`, `lint`, the TUI and the language server read these datasets.

These are errors on the key at fault:

| Problem | Code |
|---------|------|
| Empty `name`, or a name declared twice for one `system` | `schema_validation` |
| A column type outside the system's set, or `columns` on a system with no types | `schema_validation` |
| An unknown key | `unknown_key` |
| A retired key: `tables`, `indexes`, `sourcetypes`, `macros`, `indices`, `data_views`, `ecs` | `schema_validation`, with what to do instead |

## JSON Schemas

The language server uses these for hover and completion in `.opentide/configurations/*.toml`. There is one per file kind:

| File | Model | Schema file |
|------|-------|-------------|
| `paths.toml` | `PathsConfiguration` | `paths.schema.json` |
| `deployment.toml` | `DeploymentConfiguration` | `deployment.schema.json` |
| `visibility.toml` | `VisibilityConfig` | `visibility.schema.json` |
| `documentation.toml` | `DocumentationConfiguration` | `documentation.schema.json` |
| `sharing.toml` | `SharingConfiguration` | `sharing.schema.json` |
| `backtest.toml` | `BacktestConfiguration` | `backtest.schema.json` |
| `exclusions.toml` | `ExclusionsConfiguration` | `exclusions.schema.json` |
| `platforms/<id>.toml` | `SentinelConfiguration`, `SplunkConfiguration` and so on | `platforms.<id>.schema.json` |
| Other `platforms/*.toml` | `PlatformConfiguration` | `platforms.schema.json` |

`resources.toml` has no model. `lint.toml` has none either, and is checked key by key, with the `lint_*` codes.

`opentide generate schemas` also writes an enriched `visibility.1.0.schema.json` into `.opentide/schemas/`, specific to your workspace.

<details>
<summary>How layers merge in the schemas</summary>

The layers are the bundled file, your workspace file, then the parent instance.

A router schema maps each file name to its schema and says how layers merge:

- `deep`: scalars replace, tables merge, arrays replace.
- `by-name`, for `sharing.toml`, `backtest.toml` and `exclusions.toml`. In `backtest.toml`, a same-named `overrides` or `exceptions` entry of a later layer replaces the earlier one whole. `sharing.toml` merges the two key by key.

</details>

## Related

- [Configuration](../usage/configuration.md)
- [Workspace](./workspace.md#validate)
