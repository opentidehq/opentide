---
title: Set up your repository
description: Create a detection repository, then add your platforms, your pipeline, your editor and your agent.
---

# Set up your repository

`opentide setup` creates a detection repository, or adds what is missing to one you already have. Each part can be added on its own, at any time.

## Answer a few questions

```bash
cd my-detections
opentide setup
```

It asks for a name, your platforms, your CI provider, and the editors and agents you use. It then shows what it will write and asks once before it writes anything. Everything but the name is optional.

## Or say it in one command

```bash
opentide setup --yes \
  --path ./my-detections \
  --name "SOC Detections" \
  --org "Example Corp" \
  --platform sentinel \
  --platform splunk \
  --ci github
```

`--yes` accepts the options you gave and chooses nothing for you.

## Add a part later

| To add | Run |
|--------|-----|
| A platform | `opentide setup platforms --sentinel --yes` |
| A pipeline | `opentide setup ci github --yes` (or `gitlab`, `azure`) |
| An example `.env` file | `opentide setup env --yes` |
| Checks before each commit | `opentide setup hooks --yes` |
| VS Code settings and snippets | `opentide setup vscode --yes` |
| The MCP server, for an agent | `opentide setup mcp --cursor --yes` |
| Instructions for an agent | `opentide setup skills --yes --generic` |

[`opentide setup`](../cli/setup.md) lists every option.

## What is in the repository

```text
my-detections/
├── objects/
│   ├── threats/
│   ├── objectives/
│   └── rules/
├── docs/
├── .opentide/
│   ├── configurations/
│   │   ├── organisation.toml
│   │   └── platforms/
│   ├── schemas/
│   ├── templates/
│   ├── exports/
│   ├── inflight/
│   └── states/
└── .github/workflows/
```

| Folder | What it holds | Who writes it |
|--------|---------------|---------------|
| `objects/` | Your threats, objectives and rules | You |
| `.opentide/configurations/` | Your platforms, tenants and settings. Defaults apply to all you leave out | You |
| `docs/` | A page for each object | `opentide generate` |
| `.opentide/schemas/`, `templates/`, `exports/` | Files for editors and other tools | `opentide generate` |
| `.opentide/inflight/`, `states/deployment/` | The ids your platforms gave to your rules. [Keep them in Git](./concepts/deployment-state.md) | The pipeline |

## Set up your editor

In VS Code, install the [opentide extension](https://marketplace.visualstudio.com/items?itemName=opentide.opentide-vscode). It brings its own copy of opentide and checks your files and queries as you type.

```bash
code --install-extension opentide.opentide-vscode
```

VSCodium, Cursor and others find it on [Open VSX](https://open-vsx.org/extension/opentidehq/opentide). For Neovim, Helix, Zed and other editors, see [`opentide lsp`](../cli/lsp.md).

`opentide setup vscode` recommends the extension to everyone who opens the repository, and adds snippets for new objects.

## Next steps

- [Connect your platform](./concepts/platforms.md)
- [Run opentide in CI](./workflows/ci-cd.md)
- [Set up an agent](./workflows/agentic-setup.md)
