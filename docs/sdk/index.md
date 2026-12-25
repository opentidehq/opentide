---
title: Python SDK
description: "Use opentide from Python to validate a workspace, read its catalogue and plan a deploy."
icon: Code
---

# Python SDK

The `opentide` package on PyPI is both the command line and a Python library. Use the library when your own code needs to check or read a workspace (your detection repository), or plan a deploy.

## Validate, then plan a deploy

Run this from your workspace. It stops on a validation error, then shows what a deploy of the rules in review would send:

```python
from opentide import Workspace

ws = Workspace.open(".")

validation = ws.validate()
for issue in validation.report["issues"]:
    print(f"{issue['path']}:{issue['line']}: {issue['code']}: {issue['message']}")
if validation.failed:
    raise SystemExit(validation.exit_code)

plan = ws.deploy_plan(strategies=["PREVIEW"])
for platform, rules in plan.document["plan"].items():
    print(platform, len(rules), "rules")
print(plan.summary)
```

Nothing is sent to a tenant (one instance of a platform) and nothing is written.

For a real deploy, run the command from Python: `ws.run_json(["deploy", "--strategy", "RELEASE", "--all"])`. Set your [credentials](../usage/configuration.md#credentials) in the environment first.

## What you get back

The results are the same documents the command line prints with `--json`, with the same keys in the same order. See [JSON output](../cli/json-output.md).

The [Rust](./rust.md) and [TypeScript](./typescript.md) SDKs return the same documents. One difference: JavaScript has one number type, so a float such as `120.0` reads as `120` there.

## What you can call

| Call | What it does |
|------|--------------|
| `Workspace` | Open a workspace, then validate, lint, list, plan a deploy or run a command |
| `run_json` | Run any `opentide` command and return its `--json` document |
| `TenantConfig` | One tenant, from your workspace or written in code |
| `Connection` | One tenant's client: query, check a query, backtest a rule, deploy a rule |
| `Canceller` | Stop a connection's running operations from elsewhere |
| `OpentideError` | Raised when a call cannot run. Its `code` is stable |

All of these import from `opentide`, and so does `__version__`.

<details>
<summary>Result types and other modules</summary>

| Name | What it is |
|------|------------|
| `Validation`, `LintReport`, `DeployPlan` | What `validate`, `lint` and `deploy_plan` return |
| `QueryResult`, `LiveCheck` | What `query` and `validate_query` return |
| `DeployOutcome`, `DeployWarning`, `DeployEvent` | What a connection's `deploy` returns |
| `Capabilities` | What a platform can do: `deploy`, `live_validation`, `query` |
| `opentide.sdk.platforms()` | The built-in platforms |
| `opentide.sdk.capabilities(platform)` | The `Capabilities` of one platform |
| `opentide.models` | [Typed objects](./models.md) for rules, objectives and threats |
| `opentide.plugins` | [Add a platform](./platforms.md) of your own |
| `opentide.analysis.check_query` | [Check one query](./validation.md) offline |
| `opentide.backtest.plan` | [Plan a backtest](./backtest.md) offline |

</details>

The package ships type hints (`py.typed`), so your type checker and editor know the options. The documents are typed `dict[str, Any]`.

## Pages in this section

| Page | Read it to |
|------|------------|
| [Installation](./installation.md) | Install the library |
| [Workspace](./workspace.md) | Open, validate, lint, read, plan, run commands, reach tenants |
| [Query checks](./validation.md) | Check one query |
| [Backtest a rule](./backtest.md) | Count the alerts a rule would raise |
| [Models](./models.md) | Read objects as typed classes |
| [Platforms](./platforms.md) | Deploy bodies per platform, and platform plugins |
| [Configuration models](./configuration.md) | How configuration files are checked |
| [Rust SDK](./rust.md) | Use the `opentide` crate |
| [TypeScript SDK](./typescript.md) | Use the `@opentide/opentide` npm package |
| [Migrating to Workspace](./migration.md) | Replace the 0.x Python calls |

## Related

- [Choosing an interface](../usage/choosing-an-interface.md)
- [CLI reference](../cli/index.md)
- [MCP server](../mcp/index.md)
