---
title: opentide
description: Write detections as files, check them on your machine, and ship them to every security platform you run.
---

# opentide

opentide turns detections into files you can check, review and deploy, like code. You write a rule once in your repository. opentide checks it before anyone merges it, deploys it to your SIEM or EDR, and tells you when someone changes it there.

Install it and check the version:

```bash
pip install opentide
opentide --version
```

## Start here

<Cards>
  <Card title="Quickstart" href="./usage/quickstart.md" description="One rule, checked and ready to deploy, in five minutes." />
  <Card title="Your first detection" href="./usage/tutorial.md" description="A threat, an objective and a rule for one real attack." />
  <Card title="How opentide works" href="./usage/how-it-works.md" description="From a file in your repository to an alert on your platform." />
  <Card title="Your platform" href="./usage/concepts/platforms.md" description="Connect it, write rules for it, see what opentide checks." />
</Cards>

## Look something up

| I use | Start with |
|-------|------------|
| The command line, or a pipeline | [CLI](./cli/index.md) |
| An AI agent | [MCP server](./mcp/index.md) |
| Python, TypeScript or Rust | [SDK](./sdk/index.md) |
| The exact rules behind each file | [Specifications](/docs/specifications/) |

[Releases](./usage/releases.md) lists what each version changed.
