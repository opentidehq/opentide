---
title: Set up an agent
description: Let an AI agent write and check detections, while people keep the merge and the real deploys.
moved:
  install-and-configure-the-server: /docs/usage/workflows/agentic-setup/#connect-the-mcp-server
  what-agents-can-and-cannot-do-today: /docs/mcp/#what-agents-can-do
  a-safe-agent-workflow: /docs/usage/workflows/agentic-setup/#how-an-agent-works
---

# Set up an agent

An agent can write a detection, check it, read what is wrong and fix it, with no person in between. opentide gives it the same checks you have, with answers a program can read.

There are two ways in, and you can use both:

- **An agent with a shell** runs the CLI. Give it instructions.
- **An agent in an editor or a desktop app** calls the MCP server. Connect it.

## Give it instructions

```bash
opentide setup skills --yes --generic
```

This writes an `AGENTS.md` at the root of your repository and skills under `.agents/skills/`: how your objects are laid out, which commands to run, and to check before proposing anything.

| Option | Writes |
|--------|--------|
| `--generic` | `AGENTS.md` and `.agents/skills/` |
| `--claude-code` | `CLAUDE.md` and `.claude/skills/` |
| `--cursor` | `.cursor/skills/` and `.agents/skills/` |
| `--github-copilot` | `.github/copilot-instructions.md`, and what `--generic` writes |

### Add more skills

The [skills catalogue](https://github.com/opentidehq/skills) has more, for each platform and task:

```bash
opentide setup skills discover --query sentinel
opentide setup skills show opentide-detection-rule
opentide setup skills --yes --install opentide-detection-rule --install detection-engineering
```

The skills that write rules, objectives and threats come with opentide, so they match your version. The others are downloaded, and the command says so when it cannot reach them. See [`setup skills`](../../cli/setup.md).

## Connect the MCP server

```bash
opentide setup mcp --cursor --yes
```

| Option | Writes |
|--------|--------|
| `--vscode` | `.vscode/mcp.json` |
| `--cursor` | `.cursor/mcp.json` |
| `--claude-code` | `.mcp.json` |
| `--claude-desktop` | Claude Desktop's own settings, outside the repository |
| `--generic` | `opentide.mcp.json`, for any other program |

Restart the program, and ask it to "validate the detections". [MCP configuration](../../mcp/configuration.md) covers several repositories and servers that do not start.

## How an agent works

```mermaid
flowchart LR
  search["Search"] --> draft["Draft"]
  draft --> check["Check"]
  check -->|"finding"| draft
  check -->|"clean"| preview["Preview"]
  preview --> person["A person merges"]
```

Nothing on the left needs your approval: each step reads the repository, writes a file or shows a plan. You come in once, at the pull request, with every check already answered. [Where people stand](../why-opentide.md#where-people-stand) says where this is going.

### An example

> **You:** Alert us when someone uses the CI key outside the build. We are on Sentinel.
>
> **Agent:** Searches the catalogue for T1555.006. It finds the objective "Stolen CI key in use", with no rule.
>
> Writes `objects/rules/ci-key-used-outside-ci.yaml` and validates it. One finding comes back, with its line, its column and a fix: `tlp: clearr`, did you mean `clear`? It applies the fix and validates again: clean.
>
> Previews the deploy with a dry run, and opens a pull request.
>
> **You:** Read the change and merge it.

## What to leave to a person

| An agent can | A person should |
|--------------|-----------------|
| Search, read and sum up your detections | Approve a call to a tenant (`--live`, `live: true`) |
| Draft objects from the templates | Merge the change |
| Fix what `validate` finds | Run a real deploy |
| Preview a deploy with a dry run | Edit tenants and credentials |

An offline check proves that a query is written correctly. It does not prove that it finds anything: a [backtest](../concepts/alert-budgets.md) or a live query does.

### Add your own rules

`AGENTS.md` is yours to edit. For example:

```md
- Never report a rule as ready because its query parses. Say what was not tested.
- Ask before any call with `live: true`: it uses real credentials.
- Never set a rule to `PRODUCTION`. The merge does that.
```

## Related

- [MCP tools](../../mcp/tools.md)
- [Coding agents and the CLI](../../cli/index.md#coding-agents)
- [Everyday workflow](./detection-as-code.md)
