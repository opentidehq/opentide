---
title: MCP installation
description: Install opentide, check the MCP server starts, and write your editor's config.
---

# MCP installation

The MCP server is part of the `opentide` package. There is nothing else to install.

## Install

```bash
# the latest release
pip install opentide
# or pin it
pip install 'opentide==1.5.1'
```

## Write your editor config

```bash
opentide setup mcp --cursor --yes
opentide setup mcp --vscode --claude-code --generic --yes
# Claude Desktop's own config file, outside the repository
opentide setup mcp --claude-desktop --yes
```

Your editor starts the server from that file, so you rarely run it yourself. See [Configuration](./configuration.md).

`setup mcp` warns when `opentide` is not on your `PATH`, for instance when a virtual environment is not activated. The written config runs a bare `opentide`, so fix this first.

## Check that it starts

```bash
which opentide
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide mcp --help
opentide mcp start
```

`opentide mcp start` waits for messages until its input closes, so it looks idle. Press Ctrl-C to stop it.

- Logs go to stderr. stdout carries only the protocol.
- Editors stop the server by closing stdin, and reload it by starting it again. There is no `reload` or `stop` command.
- `opentide mcp` without `start` exits `2` ([`opentide mcp`](../cli/mcp.md#mcp)).

## Run it from a checkout

To work on opentide itself:

```bash
uv sync --group dev
uv run opentide mcp start
```

## Related

- [Configuration](./configuration.md)
- [Tools](./tools.md)
