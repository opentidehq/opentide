---
title: opentide setup
description: Create a detection repository and add platforms, CI pipelines, Git hooks, editor and agent configuration to it.
---

# opentide setup

`setup` creates a detection repository, or adds to the one you have. Run it when you start a project, and again when you add a platform or a tool.

## Run the wizard

```bash
opentide setup
```

The wizard asks for platforms, CI, editor and agent options with arrow keys and checkboxes. It shows a plan before it writes, and selects nothing for you. For a guided walkthrough, see [Repository setup](../usage/repository-setup.md).

## Script it

Every question has a flag, so the whole wizard fits in one command:

```bash
opentide setup --yes --name "Detections" --platform sentinel --ci github \
  --mcp vscode --skills generic --hooks --env
```

Each run ends with the files it wrote, one result line and any warnings. A new repository also gets next steps. This sample is illustrative, not captured output:

```text illustrative
  objects/{threats,objectives,rules}/                your detection catalogue
  .opentide/configurations/platforms/sentinel.toml   platform configuration
  .github/workflows/opentide.yml                     GitHub Actions pipeline

✓ Created Tutorial Detections in ./tutorial-detections
```

With `--json`, the same facts are in `message`, each step's `files`, and `next_actions`.

- Without a terminal, such as in CI or an agent, pass your choices and `--yes`. The command fails at once rather than wait for input.
- The wizard does not work with `--json`. That exits non-zero with a JSON error listing the flags to use.
- `--yes` never picks a platform, MCP host or skill target for you.
- `--ci`, `--mcp`, `--skills`, `--hooks` and `--env` do not create a repository on their own. Add `--name`, `--org`, `--description` or `--platform` for that.

Steps run in this order: `repo`, `platforms`, `ci`, `env`, `hooks`, `mcp`, `skills`, `vscode`.

## Preview with --plan

`--plan` lists what each step would write and writes nothing. It works on `setup` and every subcommand.

```bash
opentide --json setup --plan --name "Tutorial Detections" --platform sentinel \
  --path ./tutorial-detections
```

This shortened sample is illustrative:

```json illustrative
{
  "plan": true,
  "steps": [
    {
      "step": "repo",
      "files": [{ "path": "README.md", "action": "create" }],
      "warnings": []
    }
  ],
  "summary": { "create": 15, "merge": 0, "skip": 1, "delete": 0, "steps": 2 }
}
```

| `action` | Meaning |
|----------|---------|
| `create` | Writes a new file |
| `merge` | Writes over a file that exists |
| `skip` | Leaves the file as it is |
| `delete` | Removes a file of an older skill version |

A plan never prompts, but needs the same choices as a real run: `setup mcp --plan` without a host exits `2`. Running the same flags with `--yes` then writes exactly the `create` and `merge` files.

<details>
<summary>How the plan is computed, and when it refuses</summary>

setup runs the steps in a temporary copy of your repository and compares the files. The copy leaves out dependency and build folders such as `node_modules` and `.venv`. Nothing is written to your files.

It refuses with exit `2` to copy a home folder, a file system root, or more than 50,000 files or 512 MB. Point `--path` at the repository. A plan with the skills step still downloads the skill catalogue.

</details>

## Subcommands

| Command | Does |
|---------|------|
| [`setup repo`](#setup-repo) | Creates the folders, README and `.gitignore` |
| [`setup platforms`](#setup-platforms) | Creates and enables platform files |
| [`setup ci`](#setup-ci) | Writes the CI pipeline |
| [`setup env`](#setup-env) | Writes `.env.example` |
| [`setup hooks`](#setup-hooks) | Validates on each commit |
| [`setup mcp`](#setup-mcp) | Configures MCP servers for editors |
| [`setup skills`](#setup-skills) | Installs agent skills |
| [`setup vscode`](#setup-vscode) | Recommends the VS Code extension and writes snippets |

All take `--path` / `-C` and `--yes` / `-y`, before or after the subcommand name. Two different paths, or any other `setup` flag before a subcommand, is a usage error.

### setup repo

```bash
opentide setup repo --yes --name SOC --platform sentinel
```

It creates the layout, README and `.gitignore`. `--platform` also enables that platform's file. `--org` writes `.opentide/configurations/organisation.toml`.

On an existing repository it keeps what is there:

- An existing `README.md` is left alone.
- `.gitignore` keeps its content and gains only missing lines: `.opentide/cache/`, `.opentide/exports/*.export.json`, `.opentide/states/sharing.jsonl` and `opentide-reports/`. `--json` lists them under `gitignore_added`.
- A `.gitignore` or `organisation.toml` that cannot be read as UTF-8 or TOML is left alone, with a warning.

Never ignore `.opentide/states/deployment/`: it must be committed.

### setup platforms

```bash
opentide setup platforms --sentinel --microsoft-defender --yes
```

It creates and enables files under `.opentide/configurations/platforms/`.

| Flag | Platform |
|------|----------|
| `--sentinel` | Microsoft Sentinel |
| `--splunk` | Splunk |
| `--crowdstrike` | CrowdStrike |
| `--microsoft-defender` | Microsoft Defender |
| `--sentinel-one` | SentinelOne |
| `--carbon-black-cloud` | Carbon Black Cloud |
| `--harfanglab` | HarfangLab |
| `--elastic` | Elastic Security |
| `--sysdig` | Sysdig Secure (Falco) |
| `--bitdefender` | Bitdefender GravityZone |
| `--graylog` | Graylog |
| `--exabeam` | Exabeam New-Scale SIEM |
| `--google-secops` | Google Security Operations (YARA-L) |
| `--datadog` | Datadog Cloud SIEM (Datadog search syntax) |
| `--rapid7` | Rapid7 SIEM, beta (LEQL; no deploy yet) |

A platform file that exists keeps your values, comments and tenants. Only `enabled` is set to `true`.

If the bundled template has keys your file lacks, or your file has keys the template dropped, a warning names them. Add or delete those keys yourself. `setup repo --platform` warns the same way.

The README's `## Platforms` list is updated if you have not edited it.

### setup ci

```bash
opentide setup platforms --sentinel --splunk --yes
opentide setup ci github --yes
opentide setup ci gitlab --no-staging
opentide setup ci azure --default-branch development --yes
```

The argument is the CI provider: `github`, `gitlab` or `azure`. Platforms come from the enabled platform files, so run `setup platforms` first. See [CI/CD](../usage/workflows/ci-cd.md) for what the pipeline does.

- After you enable another platform, run `setup ci` again, or its deploy fails with `credential_unset`.
- With no enabled platform it still writes the pipeline and warns.
- A platform file (or `sharing.toml` with `--sharing`) that is not readable TOML stops it with `config_parse`.
- A run replaces the file. Read [what a regenerate replaces](../usage/workflows/ci-cd-options.md#what-a-regenerate-replaces) first.

`setup ci` takes the CI flags in [the flag list](#default-callback-flags). `opentide setup --ci github` with the same flags writes the same pipeline.

`--stdout`, only on `setup ci`, prints the pipeline and writes nothing. Warnings go to stderr. It exits `2` with `--json` or `--plan`.

#### Which branch deploys

GitHub and Azure pipelines use `--default-branch`, or else the first of:

1. The remote's default branch (`origin/HEAD`).
2. The checked-out branch.
3. The `init.defaultBranch` Git setting, outside a repository or on a detached `HEAD`.
4. `main`.

GitLab always uses `$CI_DEFAULT_BRANCH` and warns that the flag is ignored. `--json` reports the branch as `default_branch`, and warns when it is a guess: pass the flag then. A name the pipeline cannot hold unquoted, such as `on`, `2024` or one with spaces, exits `2`. Git does not need to be installed, and `includeIf` settings are not followed.

#### Promotion settings

`--promotion`, `--no-promotion` and `--promotion-target` write the `[promotion]` table of `deployment.toml`. Omit them to keep what you have.

```bash
opentide setup ci github --no-promotion --yes
opentide setup ci github --promotion-target ACCEPTANCE --yes
```

- A value equal to the default writes nothing if there is no table.
- The target must be a status in `deployment.toml`, or the run exits `2`.
- If an existing `[promotion]` table disagrees with your flag, the run exits `2` and leaves the file for you to edit.

### setup env

```bash
opentide setup env --yes
```

It writes `.env.example` with `OPENTIDE_REPO_ROOT` and ignores `.env`, so secrets are not committed. opentide does not load `.env`: export the variables, or pass `--repo`.

### setup hooks

```bash
opentide setup hooks --yes
```

Each commit then runs `validate --strict --allow-empty` on the staged files. It writes `.pre-commit-config.yaml` and `.opentide/hooks/pre-commit`, and installs the Git hook unless you pass `--no-install`.

- A broken staged file is refused, even if you fixed it on disk without staging the fix.
- Fix the file and `git add` it. `git diff` shows how the staged and on-disk files differ.
- `OPENTIDE_SKIP_HOOKS=1` skips the hook for one commit (`SKIP=opentide-validate` under pre-commit).
- A `pre-commit` hook that is not opentide's is left in place.
- A `core.hooksPath` outside the repository is left alone, with a warning. Call `.opentide/hooks/pre-commit` from that hook yourself.
- `--allow-empty` lets a repository with no objects yet commit.

After upgrading opentide, run `setup hooks` again. Upgrade everyone who commits before you commit the new hook files: an opentide older than 1.0 refuses `--allow-empty`, which blocks every commit.

<details>
<summary>Monorepos, moved workspaces and several workspaces</summary>

A workspace in a subfolder is pinned by its path below the Git root. pre-commit reads only the root `.pre-commit-config.yaml`; setup warns when that file does not cover your workspace.

The Git hook can hold several workspaces. Run `setup hooks` in each; it validates all of them and blocks if one fails.

If a workspace moved or was renamed, the hook fails and asks you to run `setup hooks` again.

</details>

In the VS Code extension's build of opentide, hooks cannot be made executable. Run `chmod +x .opentide/hooks/pre-commit` once.

### setup mcp

```bash
opentide setup mcp --cursor --vscode --yes
```

It writes the configuration that makes an editor run `opentide mcp start`.

| Flag | File | `OPENTIDE_REPO_ROOT` |
|------|------|----------------------|
| `--vscode` | `.vscode/mcp.json` | `${workspaceFolder}` |
| `--cursor` | `.cursor/mcp.json` | `${workspaceFolder}` |
| `--claude-code` | `.mcp.json` | `${CLAUDE_PROJECT_DIR}` |
| `--claude-desktop` | `claude_desktop_config.json`, outside the repository | Absolute path |
| `--generic` | `opentide.mcp.json` | Not set, found from the working folder |

The editor runs a bare `opentide`, found on its `PATH`. If it is not there, setup warns and `--json` has `"mcp_available": false`. Set the full path as `command`, and check with [`opentide doctor`](./doctor.md).

An existing file is merged. An `opentide` server you already have keeps your `command`, `args` and `env`. A warning names fields that differ: delete the entry and run again to reset it.

The [VS Code extension](#setup-vscode) already provides the server. `--vscode` still writes the file, for teammates without the extension.

#### Claude Desktop

Claude Desktop reads one configuration file per user, not one per project.

```bash
opentide setup mcp --claude-desktop --yes --path ~/detections
```

| OS | File |
|----|------|
| macOS | `~/Library/Application Support/Claude/claude_desktop_config.json` |
| Windows | `%APPDATA%\Claude\claude_desktop_config.json` |
| Linux | `$XDG_CONFIG_HOME/Claude/claude_desktop_config.json` (default `~/.config`) |

- The entry points at your repository (`--path`), so the file serves one workspace at a time.
- Other servers and settings stay. In an existing `opentide` entry, `command`, `args` and the repository path are replaced.
- A file that is not a JSON object is left unchanged, with a warning.
- Quit and reopen Claude Desktop afterwards.

<details>
<summary>Which command path the entry uses</summary>

Claude Desktop does not have your shell's `PATH`, so the command is absolute. In order: the `opentide` binary or script that ran setup, else `opentide` on `PATH`, else that Python with `-m opentide`. An npm install runs Node.js by its path. If nothing is found, the entry runs `opentide` and setup warns.

</details>

### setup skills

This installs detection engineering skills for agents from [opentidehq/skills](https://github.com/opentidehq/skills).

```bash
opentide setup skills discover --query kql
opentide setup skills show opentide-detection-rule
opentide setup skills --yes --generic
opentide setup skills --yes --install opentide-detection-rule --install detection-engineering
opentide setup skills --yes --all --cursor
```

The default install is `opentide-detection-rule` and `detection-engineering`. `discover` always reads the live catalogue. The command takes no positional path: use `--path`.

| Flag | Purpose |
|------|---------|
| `--generic` | Write `AGENTS.md`; skills go to `.agents/skills/` |
| `--claude-code` | Write `CLAUDE.md` and copy skills to `.claude/skills/` |
| `--cursor` | Copy skills to `.cursor/skills/` |
| `--github-copilot` | Write `.github/copilot-instructions.md`, plus what `--generic` writes |
| `--install <slug>` | Choose a skill (repeatable) |
| `--all` | Install every skill |
| `--plugin` | Register the Agent Plugin, below |
| `--name`, `--org`, `--description` | Heading, organisation and intro of the agent files |
| `--query` / `-q` | `discover`: match name, slug or description |
| `--installed` | `discover`: only installed skills |
| `--refresh` | `discover` and `show`: fetch the catalogue again |

Files you added to a skill folder are kept, and links are never written through. A skill that cannot be downloaded in full fails rather than install partly. In the wizard, a catalogue that cannot be reached skips the skills step with a warning.

#### The Agent Plugin

One plugin gives Claude Code the skills and the opentide MCP server:

```bash
opentide setup skills --plugin --yes
```

It adds the marketplace and enables `opentide@opentide` in `.claude/settings.json`. Other settings stay. A file that is not a JSON object is left unchanged, with a warning.

- With `--claude-code`, skills are not copied to `.claude/skills/`, to avoid loading each twice.
- Do not also run `setup mcp --claude-code`, or two servers start.
- For Cursor, VS Code and Copilot CLI, the JSON `advice` names their install commands.

See [Agent Plugins](../mcp/configuration.md#agent-plugins) for how the server finds your repository.

### setup vscode

The recommended way is the opentide VS Code extension, which includes opentide:

```bash
code --install-extension opentide.opentide-vscode
```

It is `opentidehq.opentide` on [Open VSX](https://open-vsx.org/extension/opentidehq/opentide), for VSCodium and Cursor. `setup vscode` is for a repository whose editors do not have it yet: it recommends the extension to your team and writes object snippets.

```bash
opentide setup vscode
opentide setup vscode --mcp
opentide setup vscode --snippets
```

| Flag | Purpose |
|------|---------|
| `--settings` | Recommend the extension and remove old `yaml.schemas` entries opentide wrote to `.vscode/settings.json` |
| `--snippets` | Write object snippets only |
| `--no-merge` | Replace `.vscode/extensions.json` instead of adding to it |
| `--no-generate` | Do not run `opentide generate` first |
| `--mcp` | Also write `.vscode/mcp.json` |

By default it generates templates and schemas first, then writes `.vscode/extensions.json` and the snippets. Your other recommendations and settings stay. A file it cannot edit safely is left unchanged, with a warning. If snippets have no templates, it exits non-zero with `status: failed`.

## Default callback flags

These flags go on `opentide setup` itself. `setup ci` takes the CI and nightly ones.

### Repository and platforms

| Flag | Purpose |
|------|---------|
| `--path` / `-C` | Repository folder. Default `.`, or `--repo` when given |
| `--name`, `--description` | README title and line. Default name: the folder name |
| `--org` | Organisation, in the README and `organisation.toml` |
| `--platform` | Enable a platform (repeatable) |

`opentide new` takes `metadata.organisation` only from `organisation.toml`. Running with another `--org` renames the organisation and keeps its `uuid`; replace the generated `uuid` with your organisation's own. An empty `--name` or `--org` exits `2` (`usage_invalid_value`).

### CI pipeline

| Flag | Default | Purpose |
|------|---------|---------|
| `--ci` | None | `github`, `gitlab`, `azure`, or `none` to write no pipeline |
| `--staging` / `--no-staging` | On | Deploy to staging from pull requests, and clean up closed ones |
| `--inflight` / `--no-inflight` | On | Update pull request preview shards |
| `--sharing` / `--no-sharing` | Off | Share changed objects on the default branch |
| `--backtest` / `--no-backtest` | On | Backtest changed rules on pull requests |
| `--lint-changed` / `--lint-all` | All | Lint only changed files, or all |
| `--prune` / `--no-prune` | Prune | Retire rules whose file you deleted |
| `--promotion` / `--no-promotion` | Keep | [Promotion settings](#promotion-settings) |
| `--promotion-target` | Keep | Status that deploy promotes to |
| `--default-branch` | Detected | [Which branch deploys](#which-branch-deploys) |
| `--python-version` | `3.12` | `3.11` or later |
| `--variable-group` | None | Azure: link a variable group (repeatable) |
| `--app-token` / `--no-app-token` | Off | GitHub: push with a [GitHub App](../usage/workflows/ci-cd-deploys.md#pushing-with-a-github-app) |
| `--explorer-pages` / `--no-explorer-pages` | Off | Publish a catalogue explorer on GitHub Pages |

- `--lint-changed` suits a catalogue with old lint findings. `validate --strict` still checks every file.
- `--python-version` also takes `3.12.4`, or `3.x` on GitHub and Azure. Anything else exits `2`.
- GitHub and GitLab ignore `--variable-group`, and GitLab and Azure ignore `--app-token`, with a warning.
- `--explorer-pages` builds the site from `opentidehq/explorer` release `v0.6.0`. In the repository settings, set the Pages source to **GitHub Actions**. No secret is needed.

A pipeline, drift, exclusions or cleanup file that opentide did not write is never overwritten or removed.

<details>
<summary>Azure variable groups kept on a regenerate</summary>

Without `--variable-group`, groups linked as plain `- group: <name>` entries are kept. Entries inside `${{ if }}` blocks or templates are not: pass them with the flag. An empty name or one with control characters exits `2`.

</details>

### Nightly jobs

See [Backtest and nightly jobs](../usage/workflows/ci-cd-nightly.md) for what these do. Options are kept on a regenerate.

| Flag | Default | Purpose |
|------|---------|---------|
| `--drift` / `--no-drift` | Off | Nightly drift run |
| `--drift-strategy` | `RELEASE` | `RELEASE` or `PREVIEW` tenants; `all` is refused |
| `--drift-platform` | All enabled | Limit platforms (repeatable) |
| `--drift-schedule` | `17 3 * * *` | Cron, five fields, UTC |
| `--drift-issue` / `--no-drift-issue` | On | Keep one issue (not on Azure) |
| `--drift-fix-pr` / `--no-drift-fix-pr` | Off | Pull request with changes made on tenants |
| `--exclusions` / `--no-exclusions` | Off | Nightly exclusions job |
| `--exclusions-schedule` | `30 0 * * *` | Cron, five fields, UTC |
| `--exclusions-rearm` / `--no-exclusions-rearm` | On | Deploy rules whose exclusions changed |
| `--exclusions-pr` / `--no-exclusions-pr` | On | Pull request removing expired entries |
| `--exclusions-issue` / `--no-exclusions-issue` | On | Issue listing what needs a person |
| `--exclusions-unused` | Off | Window from `1d` to `90d`: list exclusions that removed nothing |

A bad cron, strategy or platform is a usage error, even without `--drift`. A valid drift option without `--drift` is ignored with a warning. `--exclusions-unused` with `--no-exclusions-rearm` is a usage error.

### Editor, agents and run control

| Flag | Purpose |
|------|---------|
| `--mcp <host>` | [`setup mcp`](#setup-mcp) for `vscode`, `cursor`, `claude-code`, `claude-desktop` or `generic` |
| `--skills <target>` | [`setup skills`](#setup-skills) for `claude-code`, `cursor`, `github-copilot` or `generic` |
| `--plugin` | Register [the Agent Plugin](#the-agent-plugin) |
| `--vscode-setup` | Run [`setup vscode`](#setup-vscode), without its `--mcp` |
| `--hooks` | [`setup hooks`](#setup-hooks) |
| `--env` | [`setup env`](#setup-env) |
| `--plan` | List changes, write nothing |
| `--yes` / `-y` | Do not ask for confirmation |

## Related

- [Repository setup](../usage/repository-setup.md)
- [CI/CD](../usage/workflows/ci-cd.md)
- [Configuration](../usage/configuration.md)
- [Global options](./global-options.md)
