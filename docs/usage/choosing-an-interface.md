---
title: CLI, SDK or MCP
description: Three ways to run opentide, and when to pick each one.
---

# CLI, SDK or MCP

All three run the same code on the same files, so they give the same answers. The difference is who is asking.

| You are | Use |
|---------|-----|
| A person, or a pipeline | The [CLI](../cli/index.md) |
| An AI agent with a shell | The [CLI](../cli/index.md) with `--json` |
| An AI agent in an editor or a desktop app | The [MCP server](../mcp/index.md) |
| Writing your own tool, report or test | An [SDK](../sdk/index.md): Python, TypeScript or Rust |

When in doubt, start with the CLI.

## The same check, three ways

<Tabs items={['CLI', 'SDK', 'MCP']}>

<Tab value="CLI">

```bash
opentide validate --uuid 00000000-0000-4000-8003-000000000001 --strict
```

</Tab>

<Tab value="SDK">

```python
from opentide import Workspace
ws = Workspace.open(".")
validation = ws.validate(uuids=["00000000-0000-4000-8003-000000000001"], strict=True)
print(not validation.failed, validation.report["issues"])
```

</Tab>

<Tab value="MCP">

```python
validation_report(uuid="00000000-0000-4000-8003-000000000001")
```

</Tab>

</Tabs>

An agent never needs to reach a tenant to check a rule. Over MCP, `validate_query` and `run_query` contact one only with `live: true`.
