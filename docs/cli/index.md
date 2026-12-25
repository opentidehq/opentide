---
title: CLI reference
description: Find the opentide command for the job, and see how scripts and coding agents drive the command line.
icon: Terminal
---

# CLI reference

`opentide` is the command line you run in your detection repository. Each command has its own page, and `opentide --help` lists them.

```bash
pip install 'opentide==1.5.1'
opentide --help
```

[Installation](../usage/installation.md) covers uv, pipx, crates.io, npm and the binaries.

## Write

| Command | Use it to |
|---------|-----------|
| [`new`](./new.md) | Start a threat, objective or rule from a template |
| [`generate`](./generate.md) | Build schemas, templates, docs and exports, or import a platform's rules |
| [`info`](./info.md) | See what your repository holds, and its ATT&CK coverage |
| [`tui`](./tui.md) | Browse the catalogue and its findings in the terminal |

## Check

| Command | Use it to |
|---------|-----------|
| [`validate`](./validate.md) | Check objects and their queries, offline |
| [`validate query`](./validate-query.md) | Check queries only, offline or on the tenants with `--live` |
| [`lint`](./lint.md) | Check file names and recommended metadata |
| [`explain`](./explain.md) | Understand a [diagnostic code](./diagnostics.md), or what a query does |
| [`rules`](./rules.md) | Find rules that nobody has reviewed lately |
| [`query`](./query.md) | Run a read-only query on your tenants |
| [`backtest`](./backtest.md) | Count the alerts a rule would have raised |

## Ship

A tenant is one instance of a platform.

| Command | Use it to |
|---------|-----------|
| [`deploy`](./deploy.md) | Send rules to your tenants. Preview with `--dry-run` |
| [`drift`](./drift.md) | Find where a tenant's rules differ from your repository |
| [`exclusions`](./exclusions.md) | List and explain exclusions, and clean up expired ones |
| [`share`](./share.md) | Publish objects to a MISP instance |

## Workspace

| Command | Use it to |
|---------|-----------|
| [`setup`](./setup.md) | Create a repository, and set up platforms, CI, editors and agents |
| [`doctor`](./doctor.md) | Find what is wrong with your installation or repository |
| [`migrate`](./migrate.md) | Rewrite objects written for an earlier opentide |
| [`sync`](./sync.md) | Copy a tenant's catalogue into the repository |

## Agents and editors

| Command | Use it to |
|---------|-----------|
| [`commands`](./commands.md) | List every command and option, as JSON with `--json` |
| [`mcp`](./mcp.md) | Run the [MCP server](../mcp/index.md) for agents |
| [`lsp`](./lsp.md) | Run the language server for editors |
| [`serve`](./serve.md) | Keep one process warm for an editor |

`document`, `export` and `extract` are deprecated aliases of `generate docs`, `generate exports` and `generate extract`.

## Options and results

- [Global options](./global-options.md), such as `--repo`, `--json` and `--quiet`, work with every command.
- [Exit codes](./exit-codes.md): `0` success, `1` error, `2` usage error.
- [JSON output](./json-output.md): with `--json`, a command writes one document to stdout.

## Coding agents

An agent in a shell uses the same commands as you. Four rules cover it, and `opentide setup skills` writes them into `AGENTS.md`, `CLAUDE.md` and `.github/copilot-instructions.md`:

1. Run `opentide --json <command>`. stdout is one JSON document and nothing else.
2. Check the exit code first, then read `failure.code`, such as `issues_found` or `no_tenant_reached`. A usage error puts the closest valid value in `failure.suggestion`.
3. Apply each finding's `fix`. A `safe: true` edit only respells a word. Check others against `help`, or run `opentide explain <code>`.
4. Follow `next_actions`, each a `{command, reason}`.

A fix edit replaces the text from (`line`, `column`) up to (`end_line`, `end_column`), counting from 1, with `replacement`.

### The loop for an agent

1. Search what exists: `opentide --json info coverage --technique T1555.006`.
2. Draft from `.opentide/templates/`.
3. Run `opentide --json validate --file <file>` until `ok` is `true`.
4. Preview: `opentide --json deploy --dry-run --strategy PREVIEW --all`.

People review and merge the change, and run real deployments. An agent is never prompted: a command that needs input exits `2` with `usage_needs_input` and names the flags to pass.

## Shell completion

```bash
# the current shell
opentide --install-completion
# print the script for zsh
opentide --show-completion zsh
```

Completion also fills in object UUIDs and files, ATT&CK techniques, platforms and strategies from your repository. See [shell completion](./global-options.md#shell-completion).

## Related

- [Tutorial](../usage/tutorial.md)
- [Choosing an interface](../usage/choosing-an-interface.md)
- [Python SDK](../sdk/index.md)
