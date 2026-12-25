---
title: opentide commands
description: List every command and option as data, for agents and editor tools.
---

# opentide commands

`opentide commands` lists what your installed version accepts. Use `--json` when a script or agent needs each command's options.

## Read the list

```bash
opentide commands
```

```text output-of="opentide commands"
validate               Validate objects and queries
  query                Check rule queries offline, or on the tenants (--live)
query                  Run a read-only query on platform tenants and show rows
```

Each line is a command and its summary, with subcommands indented. The list ends with the count. Hidden commands are not listed.

The command takes no options of its own, only the [global options](./global-options.md), and exits `0`.

## Get the tree as JSON

```bash
opentide --json commands
```

The document holds the whole tree. This sample is illustrative, not captured output:

```json illustrative
{
  "program": "opentide",
  "version": "1.5.2",
  "global_options": [
    {
      "name": "repo",
      "flags": ["--repo"],
      "secondary_flags": [],
      "type": "string",
      "choices": null,
      "default": null,
      "required": false,
      "multiple": false,
      "is_flag": false,
      "envvars": ["OPENTIDE_REPO_ROOT"],
      "help": "Repository root"
    }
  ],
  "commands": [
    {
      "path": "validate query",
      "name": "query",
      "summary": "Check rule queries offline, or on the tenants (--live)",
      "help": "Check rule queries offline with the analysis engine, or on the tenants (--live). …",
      "group": false,
      "runs_alone": true,
      "subcommands": [],
      "deprecated": false,
      "arguments": [],
      "options": [
        {
          "name": "platform",
          "flags": ["--platform"],
          "type": "choice",
          "choices": ["sentinel", "microsoft_defender", "splunk", "…"],
          "required": false,
          "…": "…"
        }
      ],
      "example": "opentide validate query",
      "output_schema": {
        "anyOf": [
          { "$ref": "#/$defs/QueryValidationResult" },
          { "$ref": "#/$defs/CommandError" }
        ]
      }
    }
  ],
  "$defs": { "QueryValidationResult": { "…": "…" }, "CommandError": { "…": "…" } },
  "ok": true,
  "status": "completed",
  "message": "73 commands",
  "summary": { "commands": 73, "groups": 19 },
  "…": "envelope keys"
}
```

### Top-level keys

| Key | What it holds |
|-----|---------------|
| `version` | The installed version. Key a cached copy of the tree on it |
| `global_options` | Options such as `--repo` and `--json` |
| `environment` | `[{name, meaning}]` for every environment variable opentide reads |
| `commands` | A flat list, depth first, in `--help` order |
| `$defs` | The schemas that `output_schema` refers to |

`--json`, `--no-color`, `--debug` and `--quiet` may also follow the command. The [global options](./global-options.md#environment-variables) page lists the variables, including `NO_COLOR` and the agent-detection ones.

### Keys of a command

| Key | What it holds |
|-----|---------------|
| `path` | The words to type. A group's subcommands extend its path |
| `runs_alone` | `false` for a group that only prints help, such as `opentide mcp` |
| `example` | The first example in the command's `--help` |
| `output_schema` | The [JSON Schema](./json-output.md#output-schemas) of the command's `--json` document |

A command with no example in `--help` gets a placeholder. It may not run as is: `opentide deploy` still needs `--strategy`.

`output_schema` also allows `CommandError`, for a run that stops early, such as a usage error. It is `null` for `mcp start`, `lsp start` and `serve`, which speak JSON-RPC.

### Keys of an option

| Key | What it holds |
|-----|---------------|
| `type` | `string`, `integer`, `number`, `boolean`, `choice`, `path` and so on |
| `choices` | The allowed values, also for some `string` options |
| `envvars` | Environment variables that set the option |

Some `string` options that the command checks itself list values in `choices`, such as `validate --type` and `deploy --strategy`. `share --target` takes your configured targets, so it lists none.

## Related

- [JSON output](./json-output.md)
- [CLI reference](./index.md#coding-agents)
