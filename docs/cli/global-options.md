---
title: Global options
description: Point any command at a workspace or a proxy, control its output and complete it in your shell.
---

# Global options

These options work with every command. Put `--repo`, `--data` and `--proxy` before the command.

```bash
opentide --repo /path/to/repo validate --strict
opentide validate --strict --json
opentide --debug --no-color generate
```

## Options

| Flag | Environment variable | Default | What it does |
|------|---------------------|---------|--------------|
| `--repo` | `OPENTIDE_REPO_ROOT` | [Found from the current folder](#repository-root-resolution) | The detection workspace |
| `--data` | `OPENTIDE_DATA_ROOT` | Data bundled with opentide | Changes only [`--technique` completion](#shell-completion) |
| `--proxy` | `OPENTIDE_PROXY` | None | [HTTP(S) proxy](#proxy) for platform and lookup calls |
| `--json` | `OPENTIDE_OUTPUT=json` | Off | One [JSON document](./json-output.md) on stdout |
| `--quiet` | None | Off | Only the outcome line, errors and result tables |
| `--verbose` | None | Off | Also print notes, such as a missing optional field |
| `--debug` | `OPENTIDE_DEBUG` | Off | [Debug logging](#debug) on stderr |
| `--no-color` | `NO_COLOR`, `FORCE_COLOR=0` | Off | No colour |
| `--version`, `-V` | None | None | Print `opentide <version>` and exit |

`--json`, `--no-color`, `--debug`, `--quiet` and `--verbose` also work after the command. `--quiet` and `--verbose` cannot be combined (exit `2`). `--json` output and reports always include notes.

## How options are read

- A value that starts with `-` needs `=`: write `--query=--json`. A negative number works as is: `--limit -1`.
- The global flags have no short forms. `-q` means `--query`.
- An option given twice keeps its last value.
- `--platform` is the exception on `deploy`, `deploy metadata`, `query`, `info` and `validate query`: giving it twice exits `2`.
- `setup --platform`, `--strategy`, `--tenant` and `--file` can be repeated, and every value counts.

## Version

`opentide --version` reads no file and needs no network, so it works anywhere. It works even when the query engine of a damaged install does not load.

```bash
opentide --version
```

The output is plain text even with `--json`. For the version in a JSON document, read `version` from `opentide --json info`.

## Repository root resolution

Without `--repo`, opentide walks up from the current folder. It stops at the first folder that holds `.opentide/` or `objects/`. The first of these wins:

1. `--repo`.
2. `OPENTIDE_REPO_ROOT`.
3. The nearest `.opentide/` or `objects/` folder, walking up.
4. The top of the git checkout, or the current folder outside git.

The walk never leaves your git checkout. So a workspace in `monorepo/detections/` is found from anywhere inside `detections/`.

`opentide validate` prints the folder it checked when it finds no objects there ([which workspace was checked](./validate.md#which-workspace-was-checked)).

### Read objects from another folder

`OPENTIDE_TIDE_WORKSPACE` selects the folder whose objects are read, when it is not the repository root. A `--repo` you type wins over it.

### A folder that does not exist

`--repo`, `OPENTIDE_REPO_ROOT` and `OPENTIDE_TIDE_WORKSPACE` must name an existing folder. Otherwise the run exits `2` with `usage_invalid_value`.

- `setup` is exempt, since it may create the folder.
- `mcp start`, `lsp start` and `serve` start anyway. The MCP server's catalogue tools then refuse with `workspace_not_found`.
- [`doctor`](./doctor.md) runs and reports it as a failed `workspace` check.

`--data` and `OPENTIDE_DATA_ROOT` must name an existing folder in every command.

### Stop the search early

`GIT_CEILING_DIRECTORIES` lists folders opentide does not walk up into, as it does for git. Set it when a scratch folder in a CI job or test sits inside a checkout.

<details>
<summary>Exact rules for markers and GIT_CEILING_DIRECTORIES</summary>

- Any folder named `objects/` marks a root, whatever it holds. Nothing inside `.git` counts.
- The list is absolute paths, separated as `PATH` is. Relative entries are skipped.
- A listed folder that is also the starting folder is still searched.
- A parent instance's `.opentide/configurations` is not read when the parent is listed.
- It also bounds the git lookups of `--changed`, `deploy replay-state`, `setup` and `doctor`.
- `generate docs --changed` and `generate inflight` report paths from the git top level, such as `detections/objects/rules/…`.
- `setup` honours `--repo` when `--path` is `.`, the default.

</details>

## Proxy

Send platform and lookup calls through an HTTP(S) proxy:

```bash
opentide --proxy http://user:pass@proxy.internal.example:8080 deploy --strategy RELEASE
```

`--proxy` covers the tenants, the CVE lookup and [`doctor --live`](./doctor.md#connectivity). It sets `HTTP_PROXY` and `HTTPS_PROXY` for the opentide process only.

For each request, the first of these wins:

1. `--proxy`.
2. `OPENTIDE_PROXY`.
3. `https_proxy` for an `https://` tenant, `http_proxy` for an `http://` one.
4. `all_proxy`.

The lower-case spelling of each variable is read before the upper-case one, as curl does. A proxy written without a scheme is an HTTP proxy.

### Reach some hosts directly

List them in `NO_PROXY` (or `no_proxy`, which wins), separated by commas. It applies with or without `--proxy`.

```bash
export NO_PROXY=splunk.internal.example,10.0.0.0/8
opentide --proxy http://proxy.internal.example:8080 deploy --strategy RELEASE
```

| Entry | Goes direct |
|-------|-------------|
| `*` | Every host |
| A host name or IP address | That host |
| `10.0.0.0/8` | Addresses in the range |
| `example.com` or `.example.com` | The domain and its subdomains, such as `api.example.com` |
| `splunk.internal:8089`, `[fd00::7]:8089` | That host on that port only. A URL without a port uses 443 or 80 |

### When a proxy breaks a request

| You see | Cause and fix |
|---------|---------------|
| `connection closed before message completed` | The proxy closed a reused connection. opentide retries reads once; a create or update is never sent twice |
| `unexpected transfer-encoding parsed` from `opentide query` on Elasticsearch | The proxy forwards HTTP/1.0 (tinyproxy does). Use an HTTP/1.1 proxy such as Squid, or add the tenant to `NO_PROXY` |

opentide uses HTTP/2 when the server offers it, else HTTP/1.1.

A `proxy` key in `[tenants.setup]`, in `deployment.toml` `[proxy]` or in `[cve]` is retired. The command fails and names `opentide --proxy`. For pipelines, see [behind a proxy or a private CA](../usage/workflows/ci-cd-options.md#behind-a-proxy-or-a-private-ca).

## Debug

`--debug` or `OPENTIDE_DEBUG=1` logs to stderr, with the time on each line. On an unexpected error it also prints the traceback. Without it, the traceback is only in the [crash log](../usage/troubleshooting.md#opentide-stops-with-errorinternal).

`DEBUG` is read too, but only when its value is a boolean (`1`, `true`, `yes`, `on`, `0`, `false`, `no`, `off`). `OPENTIDE_DEBUG` wins over it.

## Environment variables

`opentide --json commands` lists these under `environment`.

| Variable | Effect |
|----------|--------|
| `OPENTIDE_REPO_ROOT` | Repository root, like `--repo` |
| `OPENTIDE_TIDE_WORKSPACE` | [Folder whose objects are read](#read-objects-from-another-folder) |
| `OPENTIDE_DATA_ROOT` | Like `--data` |
| `OPENTIDE_PROXY` | Like `--proxy` |
| `OPENTIDE_OUTPUT` | `human`, `plain`, `agent` or `json` ([output modes](./json-output.md#output-modes)) |
| `OPENTIDE_DEBUG` | `1` for debug logging |
| `NO_COLOR` | Any non-empty value turns colour off |
| `FORCE_COLOR`, `CLICOLOR_FORCE` | [Force or stop colour](#colour) |
| `OPENTIDE_JSON_INDENT` | `0` for one line, `2` to indent `--json` documents |
| `OPENTIDE_LOG_JSON` | `1` for one JSON object per log line on stderr |
| `OPENTIDE_LINKS` | Link scheme of file paths: `file`, `vscode`, `cursor` or `none`. Default `vscode` inside VS Code, else `file` |
| `OPENTIDE_PROGRESS` | [Terminal progress](#progress-in-the-tab-and-taskbar), or `json` for [progress events](./json-output.md#progress-events) |
| `OPENTIDE_QUERY_CHECK_TIMEOUT` | Seconds a `validate query --live` check waits (default 120), like `--check-timeout` ([slow queries](./validate-query.md#slow-queries-and-timeouts)) |
| `OPENTIDE_VALIDATE_WORKERS` | Most threads `validate` uses: a number, or `auto` |
| `OPENTIDE_VALIDATE_PARALLEL_THRESHOLD` | Fewest objects before `validate` runs in parallel (default 32) |
| `CLAUDECODE`, `AI_AGENT`, … | Set by a coding agent: selects `agent` output |

`mcp start` and `serve` pass your `--repo`, `--data`, `--debug` and `--proxy` on to the commands they run.

## Colour

A terminal gets colour. Redirected output, CI logs and coding agents get plain text that is never wrapped.

- `NO_COLOR=1`, `FORCE_COLOR=0` or `--no-color` turns colour off. Bold and dim text stay at a terminal.
- `FORCE_COLOR=1` forces colour on a pipe, in CI and in `--help`. `--no-color` and `NO_COLOR` win over it.
- `FORCE_COLOR` values `0`, `false`, `no` and `off` mean off. `CLICOLOR_FORCE` forces colour unless it is `0`, and `FORCE_COLOR` wins over it.
- `OPENTIDE_OUTPUT=human` keeps colour at a terminal, even with `--no-color` or `NO_COLOR`.

`--json`, MCP and coding-agent output never have colour. [Human output](./json-output.md#human-output) explains the lines a command prints.

## Commands that would prompt

`--json` cannot drive the setup wizard. `opentide --json setup` (also `setup repo`, `mcp` and `skills`) exits `2` with `usage_needs_input`. It names the flags to pass instead, such as `--yes` and your selections. A coding agent gets the same refusal.

## Progress in the tab and taskbar

During `generate`, `deploy`, `validate query --live` and `share`, some terminals show progress in their tab or taskbar (OSC 9;4).

It is sent only in `human` mode, without `--quiet`, when stderr is a terminal. These terminals get it:

- Windows Terminal, WezTerm and kitty.
- Ghostty 1.2 or later.
- iTerm2 3.6.6 or later.

Inside tmux, add `set -g allow-passthrough on` to `tmux.conf`.

| `OPENTIDE_PROGRESS` | Effect |
|---------------------|--------|
| Unset | Sent to the terminals above |
| `0`, `false`, `no`, `off` | Never sent |
| `1`, `true`, `yes`, `on` | Sent to any terminal in `human` mode, for one that reads OSC 9;4 but is not recognised |
| `json` | Sent to the terminals above, and [progress events](./json-output.md#progress-events) go to stderr |

## Shell completion

Install completion for bash, zsh, fish or PowerShell:

```console
$ opentide --install-completion
✓ Installed zsh completion in ~/.zfunc/_opentide
→ source ~/.zshrc · or restart your shell
```

`opentide --show-completion` prints the script instead. Both take a shell name, such as `opentide --show-completion fish`. Run `--install-completion` again after an upgrade.

Besides commands and option names, it completes these values from your workspace:

| Value | Completes with |
|-------|----------------|
| `--uuid` (`validate`, `validate query`, `deploy`, `share`) | Object UUIDs, with name and kind |
| `--file` (the same commands, `lint`, `query`) | Object file paths |
| `--type` | `rule`, `threat`, `objective` |
| `--technique` (`info`) | ATT&CK ids, with titles |
| `--platform` | Platforms, the enabled ones first |
| `--tenant` (`query`) | Tenants of the chosen platform, then `all` |
| `--strategy` (`deploy`, `validate query`) | `PREVIEW`, `RELEASE` |
| `explain <code>` | Diagnostic codes, with their meaning |

`validate query`, `deploy` and `query` complete rules only. A `--type` already typed narrows `--uuid` and `--file`.

<details>
<summary>Where completion writes its script, and what it reads</summary>

| Shell | Installed to |
|-------|--------------|
| bash | `~/.bash_completions/opentide.sh`, loaded from `~/.bashrc` |
| zsh | `~/.zfunc/_opentide`, loaded from `~/.zshrc` |
| fish | `~/.config/fish/completions/opentide.fish` |
| PowerShell | Your `$PROFILE`. The execution policy is not changed |

To load the script at each shell start instead: `source <(_OPENTIDE_COMPLETE=bash opentide)`.

A script that says it is out of date was installed by an older release. Run `opentide --install-completion` again.

`--technique` reads `<data>/vocabulary/att&ck.vocab.toml` when `--data` or `OPENTIDE_DATA_ROOT` is set, else the vocabulary built into opentide. Completion reads only the first lines of each object file, so it stays fast.

</details>

## Related

- [JSON output](./json-output.md)
- [Exit codes](./exit-codes.md)
- [Installation](../usage/installation.md)
