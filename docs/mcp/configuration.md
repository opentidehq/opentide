---
title: MCP configuration
description: Connect your editor or agent to the opentide MCP server, and point it at your detection repository.
---

# MCP configuration

Your editor or agent needs a small config file that starts the server. `opentide setup mcp` writes it for you.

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
| `--claude-desktop` | Claude Desktop's own file ([below](#claude-desktop)) | The workspace's absolute path |
| `--generic` | `opentide.mcp.json` | Not set, so the server looks around |

## Write the file by hand

<Tabs items={['VS Code', 'Cursor', 'Claude Code', 'Generic']} groupId="mcp-host">
<Tab value="VS Code">

VS Code uses a top-level `servers` object:

```json title=".vscode/mcp.json"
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

The opentide VS Code extension (`opentide.opentide-vscode`; `opentidehq.opentide` on Open VSX) provides the server itself, with no file. Write the file for teammates without it.

When `.vscode/extensions.json` recommends the extension, `setup mcp --vscode` says so (`extension_mcp`), and `opentide doctor`'s `mcp_config` passes without the file.

</Tab>
<Tab value="Cursor">

```json title=".cursor/mcp.json"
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

</Tab>
<Tab value="Claude Code">

```json title=".mcp.json"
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

</Tab>
<Tab value="Generic">

```json title="opentide.mcp.json"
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

This file sets no `OPENTIDE_REPO_ROOT`, because hosts expand different placeholders. Add your host's variable, or a real path.

The file matches the [Agent Plugins 1.0.0](https://agent-plugins.org/specification) `mcp.json` schema, so a plugin can ship it as it is. Setup keeps your other servers and `$schema` when it merges into an existing file.

</Tab>
</Tabs>

The templates are in `src/opentide/data/setup/mcp/` in the opentide repository.

## Claude Desktop

Claude Desktop's chat does not start a plugin's local MCP servers. Add opentide to Claude Desktop's own config instead:

```bash
opentide setup mcp --claude-desktop --yes --path ~/detections
```

The file is per user, outside your repository:

| OS | File |
|----|------|
| macOS | `~/Library/Application Support/Claude/claude_desktop_config.json` |
| Windows | `%APPDATA%\Claude\claude_desktop_config.json` |
| Other | `~/.config/Claude/claude_desktop_config.json`, or under `XDG_CONFIG_HOME` |

Claude Desktop expands no placeholders, and may not have your shell's `PATH`. Both paths are therefore absolute:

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

- Setup keeps every other server and setting.
- It replaces only `command`, `args` and `env.OPENTIDE_REPO_ROOT` in an existing `opentide` entry.
- A file that is not a JSON object is left unchanged, with a warning.
- Quit and reopen Claude Desktop afterwards.

To point it at another repository, run setup again from there. See [`setup mcp`](../cli/setup.md#claude-desktop) for how `command` is found.

## Point the server at your repository

Set `OPENTIDE_REPO_ROOT` in your host's server settings when the server does not start inside your detection repository:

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

Use an absolute path. The server does not expand a placeholder such as `${workspaceFolder}`: only your host can. This also applies when your editor has opentide's own repository open and your content is elsewhere.

Without the variable, the server walks up from its working directory to the nearest folder with `.opentide/` or `objects/`. It stays inside the git checkout and falls back to the checkout's top. See [repository root resolution](../cli/global-options.md#repository-root-resolution).

### Environment variables

| Variable | Required | What it does |
|----------|----------|--------------|
| `OPENTIDE_REPO_ROOT` | When not started in the repository | The detection repository |
| `DEBUG`, `OPENTIDE_DEBUG` | No | Debug logging. `DEBUG` takes a boolean such as `1` or `true` |
| `OPENTIDE_DATA_ROOT` | No | Changes nothing here. If set, it must name a folder |
| `OPENTIDE_FETCH` | No | For the WASI build only, see below |

A bad `OPENTIDE_DATA_ROOT` stops the server with exit `2` (`usage_invalid_value`). `OPENTIDE_FETCH=stdio` makes the WASI build [ask its client for tenant requests](../cli/mcp.md#tenant-requests-over-stdio-opentide_fetch). The native server ignores it.

## Agent Plugins

The [opentidehq/skills](https://github.com/opentidehq/skills) repository is an [Agent Plugins 1.0](https://agent-plugins.org/specification) package. One install gives an agent the detection skills and this server.

Install `opentide` first (`pip install opentide`), on the host's `PATH`. Then:

| Host | Install |
|------|---------|
| Claude Code | `/plugin marketplace add opentidehq/skills`, then `/plugin install opentide@opentide` |
| VS Code (GitHub Copilot) | **Chat: Install Plugin from Source**, then `https://github.com/opentidehq/skills` |
| Cursor | **Customize**, then Plugins, install from the Git repository |
| GitHub Copilot CLI | Install from the Git repository URL |

For everyone who opens a project in Claude Code, use [`opentide setup skills --plugin`](../cli/setup.md#the-agent-plugin).

### Which repository the plugin's server reads

A plugin's server starts in the plugin's folder, not in your repository. It takes, in order:

1. `OPENTIDE_REPO_ROOT` or `OPENTIDE_TIDE_WORKSPACE`, when it names a detection workspace.
2. The plugin folder, when that is one.
3. The host's project folder (`CLAUDE_PROJECT_DIR`, else `PWD`), when it is in one.

### When no repository is found

Catalogue tools and resources then fail with `workspace_not_found`, naming the folder. The same happens for a server started outside any workspace, or pointed at a folder that does not exist.

The server never answers with an empty catalogue instead. It checks on every call, so a workspace created later is served. `explain` and offline `validate_query` still work.

To fix it, set `OPENTIDE_REPO_ROOT` in the host, or add the server to your repository with [`opentide setup mcp`](#automated-setup).

## Related

- [Tools](./tools.md)
- [Agentic setup](../usage/workflows/agentic-setup.md)
