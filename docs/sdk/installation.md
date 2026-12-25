---
title: SDK installation
description: Install opentide as a library dependency of your Python project.
---

# SDK installation

The library and the command line are one package. Install it with pip:

```bash
# the latest release
pip install opentide
# or pin it
pip install 'opentide==1.5.2'
```

Pin the version in CI:

```python
# pyproject.toml
dependencies = ["opentide==1.5.2"]
```

For uv, pipx, crates.io, npm and the binaries, see [Installation](../usage/installation.md).

## What you get

The package has no Python dependency. It includes:

- the command line,
- the platform connectors (live deploys, queries and query checks, with no vendor SDK),
- the [MCP server](../mcp/installation.md), started with `opentide mcp start`,
- the Python SDK and its type hints.

To write a [platform plugin](./platforms.md#platform-plugins), add the `plugins` extra. It installs `pydantic`:

```bash
pip install 'opentide[plugins]'
```

## Point it at your workspace

`Workspace.open` takes your repository's folder. `run_json` reads the same environment variables as the command line:

```python
import os
os.environ["OPENTIDE_REPO_ROOT"] = "/path/to/detection-repo"

from opentide import run_json
info = run_json(["info"])
```

## Import typed models

```python
from opentide.models.rule import DetectionRule
from opentide.models import ValidationError
```

See [Models](./models.md).

## Work on opentide itself

Clone the repository and sync the development dependencies:

```bash
git clone https://github.com/opentidehq/opentide.git
cd opentide
uv sync --group dev
```

To run against your detection repository, set `OPENTIDE_REPO_ROOT`.

## Related

- [Python SDK](./index.md)
- [Workspace](./workspace.md)
- [Migrating to Workspace](./migration.md)
