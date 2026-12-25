---
title: Migrating to Workspace
description: "Replace the 0.x Python calls, such as Opentide.initialise() and run_validation, with opentide.Workspace."
---

# Migrating to Workspace

`opentide.Workspace` replaces the Python calls of 0.x releases. Use this page when old code fails with `ModuleNotFoundError` or `AttributeError`.

The old calls are removed, with no shims.

## Find the new call

| Removed | Use |
|---------|-----|
| `from opentide import Opentide`, `Opentide.initialise()` | `ws = Workspace.open(".")` |
| `Opentide.Rules`, `Opentide.Objectives`, `Opentide.Threats` | `ws.rules()`, `ws.objectives()`, `ws.threats()` |
| `Opentide.Index` and the catalogue helpers | `ws.info()`, `ws.catalog()`, `ws.coverage("T1555.006")` |
| `Opentide.Platforms` | `ws.tenants(platform)`, then `Connection.open(tenant).capabilities` |

### Validation

| Removed | Use |
|---------|-----|
| `run_validation(scope=ValidationScope.full())` | `ws.validate()` |
| `ValidationScope.narrow(files=..., uuids=..., types=...)` | `ws.validate(files=[...], uuids=[...], types=[...])` |
| `report.ok` | `not validation.failed` |
| `report.errors`, `report.warnings` | `validation.report["issues"]`, `validation.report["warnings"]` |
| `rule.validate()`, `opentide.models.delegation.validate(rule)` | `ws.validate(uuids=[uuid])` |
| `rule.validate_query(platform)` | `await Connection.open(tenant).validate_query(...)`, or offline [`check_query`](./validation.md) |
| `opentide.analysis.check_queries`, catalog helpers | `ws.validate()`, `ws.lint()`, or `check_query` for one query |

### Query and deploy

| Removed | Use |
|---------|-----|
| `rule.run_query(platform, ...)`, `opentide.query.run_query` | `await Connection.open(tenant).query(...)` |
| `rule.deploy(platform, dry_run=True)` | `ws.deploy_plan(strategies=["PREVIEW"], uuids=[uuid], platform=platform)` |
| `rule.deploy(platform)` | `ws.run_json(["deploy", "--uuid", uuid, "--platform", platform, "--strategy", "RELEASE"])` |

### Documentation writers

| Removed | Use |
|---------|-----|
| `write_all()`, `opentide.documentation.run()` | `ws.run_json(["generate", "docs"])` |
| `write_rules()`, `write_objectives()`, `write_threats()` | `ws.run_json(["generate", "docs", "rules"])`, and so on |
| `render_rule`, `rule.document()` and the like | `ws.run_json(["generate", "docs", "rules"])`, which writes each object's page |

### Modules and models

| Removed | Use |
|---------|-----|
| A command's service function (`opentide.cli.services.*`) | `ws.run_json([...])` |
| `TideModel`, `TideField`, `TideRegistry` and the Pydantic result and configuration models | [`opentide.models`](./models.md) for objects, `Workspace`'s documents for the rest |

These modules were internal and are removed too:

- `opentide.cli`, `opentide.core`, `opentide.platforms`, `opentide.deployment`, `opentide.validation`
- `opentide.loading`, `opentide.registry`, `opentide.generation`, `opentide.documentation`, `opentide.export`
- `opentide.ci`, `opentide.sharing`, `opentide.query`, `opentide.mcp_server`, `opentide.vocabulary`, `opentide.schemas`

## What does not change

The [models](./models.md), [platform plugins](./platforms.md#platform-plugins) (`opentide.plugins`) and the command line stay.

## Fix an old GitLab pipeline

A pipeline written by `opentide setup ci gitlab` in 0.28.1 or earlier calls `python -m opentide.ci.codequality`, which is removed. Write it again:

```bash
opentide setup ci gitlab --yes
```

## Examples

### Validate

```python
from opentide import Workspace

ws = Workspace.open(".")
validation = ws.validate()
print(not validation.failed, len(validation.report["issues"]))
```

The checks, codes and messages are the command line's.

### List and look up objects

Each object is a catalogue row, with its path, techniques and platforms already resolved:

```python
from opentide import Workspace

ws = Workspace.open(".")
names = sorted(rule["name"] for rule in ws.rules())
by_uuid = {rule["uuid"]: rule for rule in ws.rules()}
```

### Write the documentation

```python
from opentide import Workspace

ws = Workspace.open(".")
result = ws.run_json(["generate", "docs", "--output", "docs"])
print(result["ok"])
```

## Related

- [Workspace](./workspace.md)
- [Python SDK](./index.md)
