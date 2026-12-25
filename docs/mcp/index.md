---
title: MCP server
description: "Let your AI agent search, check and preview your detection content through opentide."
icon: Bot
---

# MCP server

MCP (Model Context Protocol) is how AI agents and editors call outside tools. opentide's MCP server gives your agent your detection repository: it can search it, check it and preview a deploy.

## Quick start

```bash
pip install 'opentide==1.5.1'
export OPENTIDE_REPO_ROOT=/path/to/detection-repo
opentide setup mcp --cursor --yes
```

The last command writes your editor's config, and the editor then starts the server. See [Configuration](./configuration.md) for other editors.

## What agents can do

| Task | Tool or resource |
|------|------------------|
| Search the catalogue | [`search`](./tools.md#search) |
| Follow threat, objective and rule links | [`get_chaining`](./tools.md#get_chaining) |
| Find what covers an ATT&CK technique | [`coverage`](./tools.md#coverage) |
| Find gaps, such as threats without rules | [`graph`](./tools.md#graph) |
| Check a rule, with line numbers and fixes | [`validate_rule`](./tools.md#validate_rule), [`validation_report`](./tools.md#validation_report) |
| Explain a diagnostic code | [`explain`](./tools.md#explain) |
| Check a query | [`validate_query`](./tools.md#validate_query) |
| See what a query does, hidden limits included | [`explain_query`](./tools.md#explain_query) |
| Run a read-only query | [`run_query`](./tools.md#run_query) |
| Count the alerts a rule would raise | [`backtest_rule`](./tools.md#backtest_rule) |
| Preview a deploy | [`deploy_rule`](./tools.md#deploy_rule) |
| See where a rule is deployed | [`deployment_status`](./tools.md#deployment_status) |
| List and explain exclusions | [`list_exclusions`](./tools.md#list_exclusions), [`explain_exclusions`](./tools.md#explain_exclusions) |
| Read objects, schemas, templates, vocabularies | [Resources](./resources.md) |

## Stay safe

Search, checks and previews stay on your machine. These calls reach a tenant (one instance of a platform):

| Call | Reaches a tenant when |
|------|-----------------------|
| `validate_query` | `live: true` |
| `run_query` | `live: true`. Without it, the call refuses |
| `backtest_rule` | `live: true` |
| `deploy_rule` | `dry_run: false`. The default is `true` |

<Callout type="warn" title="Ask before live calls">
An agent should contact a tenant only when a person agrees, and deploy with `dry_run: false` only when a person asks. People review and merge changes, and run real deployments.
</Callout>

Two things agents get wrong:

- With `live: true`, `validate_query` checks your catalogue's rules for the platform, not the `query` argument. Without it, `query` is checked offline.
- `supported: false` means **not validated**, never a pass.

### What cannot be checked on a tenant

CrowdStrike, Sysdig and Bitdefender answer `supported: false` for a live check: they are checked offline only. So does HarfangLab when every rule is YARA.

`rules_not_checked` counts the YARA rules a HarfangLab run left out.

## What the agent is told

When it connects, the server sends your agent a short workflow:

1. **Search** what exists.
2. **Draft** a file from a template. The server writes no files; the agent writes them itself.
3. **Validate** after every edit, applying fixes until `ok` is `true`.
4. **Preview** with `deploy_rule` and `dry_run: true`.

It also tells the agent to ask before live calls, and how to read [`next_actions`](./tools.md#next-actions).

## How the server runs

The server is `opentide mcp start`. It talks over stdio: stdin and stdout. Your editor starts it, and stops it by closing stdin.

`opentide mcp` without `start` only names `start`, and exits `2`.

<details>
<summary>Order of calls and cancelling</summary>

Tool calls and resource reads run one at a time, in order. The server still answers `ping`, `tools/list` and the other lists while one runs.

`notifications/cancelled` stops a running call that reaches a tenant. Its tenant requests are dropped, and no answer is sent.

A call that reaches no tenant runs to its end, and its answer is dropped. The next call waits for it. Closing stdin stops a running call the same way.

</details>

## Pages in this section

| Page | Read it to |
|------|------------|
| [Installation](./installation.md) | Install and check the server |
| [Configuration](./configuration.md) | Set up your editor and environment |
| [Tools](./tools.md) | Look up parameters and answers |
| [Resources](./resources.md) | Look up `opentide://` addresses |

## Related

- [Agentic setup](../usage/workflows/agentic-setup.md)
- [`opentide mcp`](../cli/mcp.md)
- [`opentide setup mcp`](../cli/setup.md)
