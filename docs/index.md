---
title: opentide
description: Spec-driven development for agentic detection engineering — validate, generate, deploy, and document detection rules across fourteen security platforms.
---

# opentide

**Spec-driven development for agentic detection engineering.** opentide gives every detection an ontology and a taxonomy, so it stays threat-aligned, maintainable and fast to ship, with or without agents. Install it from PyPI, point it at your content repository, and use the CLI, MCP server, or Python SDK to validate objects, generate schemas, deploy rules, and publish documentation.

## Choose your path

| Section | Audience | Start here |
|---------|----------|------------|
| [Usage](./usage/index.md) | Detection engineers setting up and operating repos | [Installation](./usage/installation.md) |
| [CLI](./cli/index.md) | Operators and CI pipelines | [Global options](./cli/global-options.md) |
| [MCP](./mcp/index.md) | AI agents and editor integrations | [Installation](./mcp/installation.md) |
| [SDK](./sdk/index.md) | Python developers embedding opentide | [Workspace](./sdk/workspace.md) |

## Quick start

The latest release is **[1.3.1](./usage/releases.md)** (12 December 2026). The first public release was **0.1.0**.

```bash
pip install 'opentide==1.3.1'
export OPENTIDE_REPO_ROOT=/path/to/detection-repo

opentide setup --yes --platform sentinel --ci github
opentide generate
opentide validate --strict
opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

## Platform coverage

opentide deploys to **fourteen platforms**, checks queries on the tenant on **ten** of them and offline, with no tenant, on **fourteen**. CrowdStrike, HarfangLab, Sysdig and Bitdefender deploy but have no live query check — opentide never fakes validation for those platforms; the offline engine checks their queries (CQL, YARA and Falco conditions) without a tenant. SentinelOne's rule bodies are checked offline as S1QL 2.0; its hunts are PowerQuery, checked on the tenant only.

See [Platforms](./usage/concepts/platforms.md) for the capability matrix.

## Package surfaces

| Surface | Entry | Ships with |
|---------|-------|------------|
| CLI | `opentide` | `pip install opentide` |
| MCP server | `opentide mcp start` | `pip install opentide` |
| Python SDK | `from opentide import Workspace` | `pip install opentide` |
| Platform plugins | `opentide.plugins`, entry points under `opentide.platforms` | your plugin's package |

## For doc site maintainers

This repository ships **Fumadocs-ready** content under `docs/`. See [docs/README.md](./README.md) and [docs/fumadocs/](./fumadocs/) for integration scaffolding when building the website repository.
