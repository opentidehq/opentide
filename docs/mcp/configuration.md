---
title: MCP configuration
description: Editor MCP config files, environment variables, and multi-host setup with opentide setup mcp.
---

# MCP configuration

## Automated setup

```bash
opentide setup mcp --cursor --yes
opentide setup mcp --vscode --generic --yes
```

| Flag | Config file | `OPENTIDE_REPO_ROOT` |
|------|-------------|----------------------|
| `--vscode` | `.vscode/mcp.json` | `${workspaceFolder}` |
| `--cursor` | `.cursor/mcp.json` | `${workspaceFolder}` |
| `--claude-code` | `.mcp.json` | `${CLAUDE_PROJECT_DIR}` |
| `--claude-desktop` | Claude Desktop's `claude_desktop_config.json` ([below](#claude-desktop)) | the workspace's absolute path |
| `--generic` | `opentide.mcp.json` | omitted (cwd discovery); an [Agent Plugins](#agent-plugins) `mcp.json` |

## Minimal config

VS Code workspace MCP (`.vscode/mcp.json`) uses a top-level `servers` object. Cursor, Claude Code, Claude Desktop and the generic template use `mcpServers`.

Repo-root placeholders are **host-specific**. VS Code and Cursor expand `${workspaceFolder}`. Claude Code expands `${CLAUDE_PROJECT_DIR}`. The generic file is copied into arbitrary hosts, so it does not set `OPENTIDE_REPO_ROOT` — the server walks up from cwd to the nearest detection workspace (`get_repo_root`). Set an absolute path when cwd is not inside the detection workspace.

### VS Code

The opentide VS Code extension (`opentide.opentide-vscode`; `opentidehq.opentide` on Open VSX) provides the opentide MCP server to VS Code agents itself, with no `.vscode/mcp.json`. Write the file for teammates without the extension. When `.vscode/extensions.json` recommends `opentide.opentide-vscode`, `opentide setup mcp --vscode` says so (`extension_mcp`), and `opentide doctor`'s `mcp_config` passes without the file.

```json
{
  "servers": {
    "opentide": {
      "command": "opentide",
      "args": ["mcp", "start"],
      "env": {
        "OPENTIDE_REPO_ROOT": "${workspaceFolder}"
      }
    }
  }
}
```

### Cursor

```json
{
  "mcpServers": {
    "opentide": {
      "command": "opentide",
      "args": ["mcp", "start"],
      "env": {
        "OPENTIDE_REPO_ROOT": "${workspaceFolder}"
      }
    }
  }
}
```

### Claude Code

```json
{
  "mcpServers": {
    "opentide": {
      "command": "opentide",
      "args": ["mcp", "start"],
      "env": {
        "OPENTIDE_REPO_ROOT": "${CLAUDE_PROJECT_DIR}"
      }
    }
  }
}
```

### Claude Desktop

Claude Desktop's chat does not start an installed plugin's local MCP servers, so the [Agent Plugin](#agent-plugins) does not give it opentide. `opentide setup mcp --claude-desktop` adds the server to Claude Desktop's own configuration, keeping every other server and setting there:

```bash
opentide setup mcp --claude-desktop --yes --path ~/detections
```

The file is per user, outside the repository: `~/Library/Application Support/Claude/claude_desktop_config.json` on macOS, `%APPDATA%\Claude\claude_desktop_config.json` on Windows, and `~/.config/Claude/claude_desktop_config.json` (under `XDG_CONFIG_HOME` when it is set) elsewhere. Claude Desktop expands no placeholder and, started from the Dock or the Start menu, does not have the shell's `PATH`, so both paths in the entry are absolute:

```json
{
  "mcpServers": {
    "opentide": {
      "command": "/Users/me/.local/bin/opentide",
      "args": ["mcp", "start"],
      "env": {
        "OPENTIDE_REPO_ROOT": "/Users/me/detections"
      }
    }
  }
}
```

`command` is the `opentide` that ran setup, found as [`setup mcp`](../cli/setup.md#claude-desktop) describes. In an existing `opentide` entry, `command`, `args` and `env.OPENTIDE_REPO_ROOT` are replaced and your other fields stay: run setup again from another workspace to point Claude Desktop at that one. Then quit and reopen Claude Desktop. A file that is not a JSON object is left unchanged, with a warning. Details: [`setup mcp`](../cli/setup.md#claude-desktop).

### Generic

```json
{
  "$schema": "https://agent-plugins.org/schemas/1.0.0/mcp.schema.json",
  "mcpServers": {
    "opentide": {
      "type": "stdio",
      "command": "opentide",
      "args": ["mcp", "start"]
    }
  }
}
```

The generic file validates against the [Agent Plugins 1.0.0](https://agent-plugins.org/specification) `mcp.json` schema, which requires `$schema` and `type` and allows no other top-level key, so a plugin can ship it as it is; hosts that read `mcpServers` accept the two extra keys. When the generic file is imported into a host that does expand placeholders, add that host's variable (or a real path) yourself. Merging into an existing `opentide.mcp.json` keeps its `$schema` and every other server.

Bundled templates: `src/opentide/data/setup/mcp/`.

## Environment variables

Set in the MCP host's server environment block when the catalogue is not discoverable from the process cwd:

| Variable | Required | Purpose |
|----------|----------|---------|
| `OPENTIDE_REPO_ROOT` | When cwd is not the detection repo | Detection content repository root |
| `OPENTIDE_DATA_ROOT` | No | Changes nothing in this release: the vocabularies are compiled in. It must still name a folder: the server refuses to start otherwise (exit `2`, `usage_invalid_value`) |
| `DEBUG` | No | Verbose logging |
| `OPENTIDE_FETCH` | No | `stdio` makes the WASI build's server ask its client to make each tenant request; the native server ignores it ([`opentide mcp`](../cli/mcp.md#tenant-requests-over-stdio-opentide_fetch)) |

If `OPENTIDE_REPO_ROOT` is unset, the server walks up from its working directory to the nearest directory holding `.opentide/` or `objects/`, without leaving the enclosing git checkout, and falls back to the git top level. See [Repository root resolution](../cli/global-options.md#repository-root-resolution). A literal unexpanded token such as `${workspaceFolder}` is treated as a path, not interpolated by the server.

### Cursor example

```json
{
  "mcpServers": {
    "opentide": {
      "command": "opentide",
      "args": ["mcp", "start"],
      "env": {
        "OPENTIDE_REPO_ROOT": "/absolute/path/to/detection-repo"
      }
    }
  }
}
```

## Agent Plugins

The [opentidehq/skills](https://github.com/opentidehq/skills) repository is an [Agent Plugins 1.0](https://agent-plugins.org/specification) package: its root `plugin.json` names it, `skills/` holds the detection skills, and its `mcp.json` starts this server, so one install gives an agent both:

```json
{
  "$schema": "https://agent-plugins.org/schemas/1.0.0/mcp.schema.json",
  "mcpServers": {
    "opentide": { "type": "stdio", "command": "opentide", "args": ["mcp", "start"] }
  }
}
```

Install it from the host, with `opentide` on the host's `PATH` (`pip install opentide`):

| Host | Install |
|------|---------|
| Claude Code | `/plugin marketplace add opentidehq/skills`, then `/plugin install opentide@opentide`; or, for everyone who opens the project, [`opentide setup skills --plugin`](../cli/setup.md#the-agent-plugin) |
| VS Code (GitHub Copilot) | **Chat: Install Plugin from Source**, then `https://github.com/opentidehq/skills` |
| Cursor | **Customize** → Plugins, install from the Git repository |
| GitHub Copilot CLI | Install from the Git repository URL |

An Agent Plugins client starts the server in the plugin's own directory, which is the skills package, not your detection repository. The server never serves the plugin as a catalogue. It serves, in order:

1. `OPENTIDE_REPO_ROOT` or `OPENTIDE_TIDE_WORKSPACE`, when it names a detection workspace;
2. the plugin directory, when it is itself a detection workspace;
3. the host's project directory: `CLAUDE_PROJECT_DIR`, else `PWD` (the directory the host was started in), when it lies in a detection workspace.

Otherwise the catalogue tools and resources (`search`, `validation_report`, `opentide://rules`, ...) fail with `workspace_not_found`, naming the plugin directory. They fail the same way wherever the server finds no workspace: started in a folder with no `.opentide/` or `objects/` there or above it, or with `OPENTIDE_REPO_ROOT` naming a folder that does not exist, rather than answering an empty catalogue (`validation_report` would say `ok: true` having checked nothing). The test runs on each call, so a workspace created while the server runs is served; `explain` and offline `validate_query` still work. Set `OPENTIDE_REPO_ROOT` in the host's settings for the server, or add the server to the detection repository itself with [`opentide setup mcp`](#automated-setup), whose files name the project directory.

## Multi-repo workspaces

When the editor workspace is the **opentide package repo** but content lives elsewhere, always set `OPENTIDE_REPO_ROOT` to the detection content root (an absolute path, not an editor placeholder the host will not expand).

## Query validation policy

Agents must treat `validate_query` responses with `supported: false` as **not validated**: CrowdStrike, Sysdig and Bitdefender with `live: true` (they are checked offline only), and HarfangLab when every rule is YARA. `rules_not_checked` counts the YARA rules a HarfangLab run left out. Never infer a pass.

## Deploy safety

`deploy_rule` defaults to `dry_run=true`. Agents should only set `dry_run=false` with explicit human approval.

## Related

- [Tools](./tools.md)
- [Usage: Agentic setup](../usage/workflows/agentic-setup.md)
