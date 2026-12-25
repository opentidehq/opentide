---
title: Global options
description: Repository root, data root, debug logging, quiet, colour, JSON output, version flags, shell completion and terminal progress shared by all CLI commands.
---

# Global options

Set on the root `opentide` command. The boolean flags (`--json`, `--no-color`, `--debug`, `--quiet`, `--verbose`) are accepted anywhere before `--`, after the command too; options that take a value (`--repo`, `--data`, `--proxy`) go before the command.

```bash
opentide --repo /path/to/repo --json validate --strict
opentide validate --strict --json
opentide --debug --no-color generate
```

A word that starts with `-` is an option, never the value of the option before it: `opentide setup skills discover --query --json` is a usage error (exit `2`, `a value is required for '--query <QUERY>' but none was supplied`). To give a value that starts with `-`, join it with `=`: `--query=--json` searches for `--json`. A negative number is a value (`--limit -1`). There are no short forms of the global flags (`-q` belongs to `--query`).

## Options

| Flag | Environment variable | Default | Description |
|------|---------------------|---------|-------------|
| `--repo` | `OPENTIDE_REPO_ROOT` | Discovered from the current directory | Detection workspace root |
| `--data` | `OPENTIDE_DATA_ROOT` | Package bundled data | Changes only [`--technique` completion](#shell-completion), which reads `<data>/vocabulary/att&ck.vocab.toml` when it is there; it must name an existing directory, else the run exits `2`. The commands read the vocabularies and default configurations compiled into opentide |
| `--debug` | `OPENTIDE_DEBUG`, or `DEBUG` when it is a boolean | off | Enable debug logging, with timestamps |
| `--quiet` | — | off | Print only the outcome line and errors |
| `--verbose` | — | off | Also print notes: findings worth knowing that are not wrong, such as a missing optional field. `validate`, `lint` and `validate query` hide them by default and say how many. Cannot be combined with `--quiet` (exit `2`). `--json` and reports always include notes |
| `--no-color` | `NO_COLOR` / `FORCE_COLOR=0` | off | Disable colour |
| `--json` | `OPENTIDE_OUTPUT=json` | off | Print one JSON document on stdout; see [JSON output](./json-output.md) |
| `--proxy` | `OPENTIDE_PROXY` | none | HTTP(S) proxy for platform and lookup calls; see [Proxy](#proxy) |
| `--version`, `-V` | — | — | Print `opentide <version>` and exit |

An option given twice keeps its last value (`--repo a --repo b` uses `b`), except the single-value `--platform` of `deploy`, `deploy metadata`, `query`, `info` and `validate query`: it chooses where a command acts, so `deploy --platform elastic --platform splunk` exits `2` and names `--platform` rather than plan only `splunk`. `setup --platform` is repeatable. A repeatable option (`--strategy`, `--tenant`, `--file`) collects every value.

## Version

`opentide --version` (or `-V`) prints the installed package version as `opentide <version>` and exits 0. On its own it checks nothing: it reads no file, looks for no workspace and touches no network, so it works anywhere and is cheap enough to log at the start of a pipeline job. Even when the analysis engine of a damaged install does not load, it prints the version (from the package's metadata); the first command reports the engine, and [`opentide doctor`](./doctor.md) checks the install.

```bash
opentide --version
```

The output is plain text even with `--json`. For the version inside a JSON document, read `version` from `opentide --json info`.

## Repository root resolution

When `--repo` is omitted, opentide walks up from the current directory and stops at the first directory holding `.opentide/` or `objects/`. That is the detection workspace, so every command sees the same catalogue whether you start at its root, in `objects/rules`, or in `.opentide/configurations/platforms`.

The walk never leaves the enclosing git checkout. A workspace kept in a subdirectory of a larger repository (`monorepo/detections/`) is found from anywhere inside `detections/`, while markers above the checkout are ignored. When nothing on the way up is marked, the root is the git top level, or the current directory outside git. Only opentide's own markers count: any `objects/` folder is one, whatever it holds, and nothing inside `.git` is (git keeps its object store in `.git/objects`).

`GIT_CEILING_DIRECTORIES` bounds the walk as it bounds git's search for a repository: opentide does not go up into a folder the variable lists, so a workspace or a checkout above it is not found, and a parent instance's configuration (`.opentide/configurations` in the workspace's parent folder) is not read when the parent is a listed folder. A list is absolute paths separated as `PATH` is; a relative entry is skipped, and an entry that is the starting directory itself is searched. Set it in the environment of the run, in a test harness or a CI job whose scratch folder sits inside a checkout, so that a run in a folder of its own never reads or writes the workspace around it. The same variable bounds the git lookups of the commands (`--changed`, `deploy replay-state`, `setup`, `doctor`, the check that git does not ignore `.opentide/states/deployment/`), which read it from the run's environment.

In order, the first of these wins:

1. `--repo`
2. `OPENTIDE_REPO_ROOT`
3. `OPENTIDE_TIDE_WORKSPACE` (selects the objects read; the repository root is still resolved as below)
4. The nearest `.opentide/` or `objects/` walking up from the current directory
5. The git top level, or the current directory outside git

`OPENTIDE_REPO_ROOT` or `OPENTIDE_TIDE_WORKSPACE` set to the empty string counts as unset: it names no folder.

Git commands such as `generate docs --changed` and `generate inflight` still run against the whole checkout when the workspace sits below its top level: changed paths are reported relative to the git top level (`detections/objects/rules/…`).

`opentide validate` prints the directory it checked when it finds no objects there. See [Which workspace was checked](./validate.md#which-workspace-was-checked).

A `--repo` typed on the command line also overrides an exported `OPENTIDE_TIDE_WORKSPACE`. That variable is read before the repository root when locating detection objects, so without this precedence `--repo` resolved the root while the workspace — and therefore the objects actually validated — stayed on the exported path.

Setup commands honour `--repo` when `--path` is `.` (default).

A `--repo` typed on the command line must name an existing directory: anything else exits `2` with `usage_invalid_value` (`--repo ../detections does not exist`, then `→ opentide --help`), so a typo cannot read as an empty catalogue that passes. `OPENTIDE_REPO_ROOT` and `OPENTIDE_TIDE_WORKSPACE` are held to the same test when no `--repo` is typed (`OPENTIDE_REPO_ROOT=/srv/detections does not exist`, `argument` the variable's name), as the MCP server holds them. `setup` is the exception, since it may name the folder it is about to create; the servers a host starts (`mcp start`, `lsp start`, `serve`) start anyway, and the MCP server's catalogue tools refuse with `workspace_not_found`; [`doctor`](./doctor.md) runs and reports the variable's folder as its failed `workspace` check (`Workspace /srv/detections does not exist` for `OPENTIDE_REPO_ROOT`, `OPENTIDE_TIDE_WORKSPACE=/srv/detections does not exist` for the Tide workspace).

A `--data` typed on the command line, or `OPENTIDE_DATA_ROOT` when none is typed, must name an existing directory too, in every command, the servers included: anything else exits `2` with `usage_invalid_value` (`--data ./vocab does not exist`, `OPENTIDE_DATA_ROOT=/srv/data is not a directory`, `argument` the option's or the variable's name). The data root changes only [`--technique` completion](#shell-completion), so a path that names no folder used to be accepted and ignored.

## Proxy

`--proxy http://[user:pass@]host:port`, or `OPENTIDE_PROXY` when the flag is omitted, sets `HTTP_PROXY`, `HTTPS_PROXY` and their lowercase spellings for the `opentide` process only, overriding any value it inherited. Platform clients, the CVE lookup and [`doctor --live`](./doctor.md#connectivity)'s tenant requests then use the proxy. Without either, opentide uses whatever `HTTP_PROXY` and `HTTPS_PROXY` (or their lowercase spellings) the environment already holds.

Hosts listed in `NO_PROXY` (or `no_proxy`) are reached directly, with or without `--proxy`. That is how one command reaches a cloud tenant through the proxy and an internal tenant without it:

```bash
export NO_PROXY=splunk.internal.example
opentide --proxy http://proxy.internal.example:8080 deploy --strategy RELEASE
```

A proxy that closes a keep-alive connection as opentide reuses it fails the request with `connection closed before message completed`. A request that is safe to send twice (a read, a query, a write marked idempotent) is sent once more on a new connection, so the run does not fail on it; a create or an update is never sent twice, and fails with that message.

A proxy that forwards the request to the tenant as HTTP/1.0 (tinyproxy does, whatever the client sent) can break an answer the tenant streams: Elasticsearch answers an HTTP/1.0 `POST /_query` with `HTTP/1.0 200 OK` and `Transfer-Encoding: chunked` together, which HTTP/1.1 forbids, and `opentide query` fails with `unexpected transfer-encoding parsed`. The answer is the tenant's, not opentide's to repair: use a proxy that speaks HTTP/1.1 to the tenant (Squid does), or set `NO_PROXY` for that tenant. Deploy, drift and the live checks are not streamed and work through such a proxy.

A `proxy` key under a tenant's `[tenants.setup]`, in `deployment.toml` `[proxy]` or in `[cve]` is retired: the command fails and names `opentide --proxy`. For pipelines behind a proxy, see [CI/CD → Behind a proxy or a private CA](../usage/workflows/ci-cd-options.md#behind-a-proxy-or-a-private-ca).

## Debug

`--debug` turns on debug logging on stderr, each line with its time. `OPENTIDE_DEBUG=1` does the same for every command. `DEBUG` is read too, but only when its value is a boolean (`1`, `true`, `yes`, `on`, or `0`, `false`, `no`, `off`): `DEBUG='*'`, which Node tooling exports, is ignored instead of failing every command. `OPENTIDE_DEBUG` wins when both are set.

opentide exports `OPENTIDE_DEBUG=1` to the processes it starts when debugging, never `DEBUG`.

When opentide stops on an unexpected error, `--debug` also prints the traceback, above the `error[internal]` line. Without it the traceback is only in the crash log; see [Troubleshooting](../usage/troubleshooting.md#opentide-stops-with-errorinternal).

## Environment variables

`opentide --json commands` lists these under `environment`, and a test fails when the code reads an `OPENTIDE_*` variable the list leaves out.

| Variable | Effect |
|----------|--------|
| `OPENTIDE_OUTPUT` | Output mode: `human`, `plain`, `agent` or `json`; see [Output modes](./json-output.md#output-modes) |
| `OPENTIDE_DEBUG` | `1` for debug logging, like `--debug` |
| `NO_COLOR` | Any non-empty value turns colour off, like `--no-color`; an empty one is ignored |
| `FORCE_COLOR` | `0`, `false`, `no` or `off` turns colour off; any other non-blank value forces it on a pipe, in CI and under `TERM=dumb`, in `human` and `plain` modes and in `--help` (`--json`, MCP and coding-agent output never take colour) |
| `CLICOLOR_FORCE` | Any non-blank value but `0` forces colour, like `FORCE_COLOR=1`: only `0` counts as off, so `false` and `no` force colour too; `FORCE_COLOR` wins over it, so `FORCE_COLOR=0` beats `CLICOLOR_FORCE=1` |
| `OPENTIDE_JSON_INDENT` | `0` prints every `--json` document on one line, `2` indents it; default: indented at a terminal, one line otherwise |
| `OPENTIDE_REPO_ROOT` | Repository root, like `--repo` |
| `OPENTIDE_DATA_ROOT` | Like `--data`: changes only `--technique` completion; a path that is not a directory exits `2` |
| `OPENTIDE_PROXY` | HTTP(S) proxy, like `--proxy` |
| `OPENTIDE_TIDE_WORKSPACE` | Folder whose objects are read, when it is not the repository root; see [Repository root resolution](#repository-root-resolution) |
| `OPENTIDE_LINKS` | Link scheme of code-frame paths: `file`, `vscode`, `cursor` or `none`; default `vscode` inside VS Code, else `file` |
| `OPENTIDE_LOG_JSON` | `1` for one JSON object per log line on stderr |
| `OPENTIDE_VALIDATE_WORKERS` | Most threads `validate` uses: a number, or `auto` |
| `OPENTIDE_VALIDATE_PARALLEL_THRESHOLD` | Fewest objects before `validate` runs in parallel (default 32) |
| `OPENTIDE_QUERY_CHECK_TIMEOUT` | Seconds each `validate query --live` check may wait for a tenant's answer, like `--check-timeout` (default 120); see [Slow queries](./validate-query.md#slow-queries-and-timeouts), and [CI/CD](../usage/workflows/ci-cd-options.md#a-slow-tenant-the-query-check-timeout) for setting it in a pipeline |
| `OPENTIDE_PROGRESS` | `0` turns terminal progress (OSC 9;4) off; `1` sends it to any terminal in `human` mode. See [Progress in the tab and taskbar](#progress-in-the-tab-and-taskbar). `json` writes progress events on stderr instead, in every mode; see [Progress events](./json-output.md#progress-events) |
| `CLAUDECODE`, `AI_AGENT`, … | Set by a coding agent: selects `agent` output mode |

## Environment propagation

The root options apply to the whole run, and reach the runs a long-lived command starts:

- `opentide mcp start` hands them to the commands its tools run as variables: `--repo` as `OPENTIDE_REPO_ROOT` and `OPENTIDE_TIDE_WORKSPACE`, `--data` as `OPENTIDE_DATA_ROOT`, `--proxy` as `HTTP_PROXY`, `HTTPS_PROXY` and their lowercase spellings (as [Proxy](#proxy) sets them for any run), and `--debug` as `OPENTIDE_DEBUG`.
- `opentide serve` hands each run the same `--repo`, `--data` and `--debug` variables, and `--proxy` as `OPENTIDE_PROXY`, which that run reads as its own `--proxy`.

## Terminal output

Interactive terminals receive colour. Redirected or captured streams, CI logs and coding agents get plain text that is never wrapped, so a path stays on one line. Set `NO_COLOR=1`, `FORCE_COLOR=0`, or pass `--no-color` to disable colour explicitly (at a terminal, bold and dim text stay); set `FORCE_COLOR=1` to force it, in `--help` too (`--no-color` and `NO_COLOR` win over it). `OPENTIDE_OUTPUT=human` is explicit and keeps colour at a terminal even with `--no-color` or `NO_COLOR`. `OPENTIDE_OUTPUT` (`human`, `plain`, `agent`, `json`) overrides the choice; see [Output modes](./json-output.md#output-modes).

Routine commands do not print an ASCII banner. The interactive setup wizard uses a compact branded heading.

With `--json`, stdout is one machine-readable JSON document, usage errors included: indented at a terminal, one compact line otherwise, and `OPENTIDE_JSON_INDENT=0` or `2` chooses either way. Logs use stderr, at `WARNING` and above unless `--debug`.

Without `--json`, a result prints its warnings first (`warning: …`), then one outcome line (`✓ message`, `! message` when there are issues, `Skipped: message`), then any `detail` and `advice` from the payload as indented `note:` / `help:` lines, then at most three next steps (`→ command`). A failure prints `error: message` on stderr instead of the outcome line; a command that failed on findings it printed (`validate`, `lint --strict`, `info --strict`) prints its outcome line as `✗ …` on stderr instead. The text is printed as-is: brackets such as `[error]` or `[deploy, validate]` are shown, never read as Rich markup. `--quiet` keeps only the outcome line and errors: it drops section headers, progress lines, warnings, notes and next steps, but keeps the result tables a command prints as its output, such as `info` and `setup skills discover`.

`--json` therefore cannot drive an interactive wizard. `opentide --json setup` (and `setup repo`, `setup mcp`, `setup skills`) refuses to prompt and exits `2` with `failure.code` `usage_needs_input`, naming the flags to pass instead — `--yes` plus the explicit selections. A coding agent gets the same refusal without `--json`, even on a terminal. Otherwise the same commands open the wizard as before.

### Progress in the tab and taskbar

While a long command runs (`generate` and its subcommands, `deploy`, `validate query --live`, `share`), opentide also sends the terminal's progress sequence (OSC 9;4), so the tab or the taskbar shows how far the run is: a percentage for a run of several steps, a busy indicator for a single step. The bar is cleared when the command ends, fails, or is stopped with Ctrl-C.

It is sent only in `human` mode, without `--quiet`, when standard error is itself a terminal (so `2> build.log` gets none, even with `FORCE_COLOR` set), and only to a terminal that reads it: Windows Terminal (`WT_SESSION` set), WezTerm (`TERM_PROGRAM`), Ghostty 1.2 or later and iTerm2 3.6.6 or later (`TERM_PROGRAM` and `TERM_PROGRAM_VERSION`), and kitty (`TERM=xterm-kitty`). Older iTerm2 shows each OSC 9 sequence as a desktop notification, so a version that is older or unknown gets nothing. Inside tmux (`TMUX` set) the sequence goes through tmux passthrough, which needs `set -g allow-passthrough on` in `tmux.conf`; there the outer terminal is recognised from `WT_SESSION`, `KITTY_WINDOW_ID`, `WEZTERM_PANE` or `LC_TERMINAL=iTerm2` with `LC_TERMINAL_VERSION` 3.6.6 or later, because tmux replaces `TERM` and `TERM_PROGRAM`.

| `OPENTIDE_PROGRESS` | Effect |
|---------------------|--------|
| unset | Sent to the terminals above |
| `0`, `false`, `no`, `off` | Never sent |
| `1`, `true`, `yes`, `on` | Sent to any terminal in `human` mode, for one that reads OSC 9;4 but is not recognised (Ghostty inside tmux, or a version opentide cannot read) |
| `json` | Sent to the terminals above, and [progress events](./json-output.md#progress-events) go to stderr |

## Shell completion

`opentide --install-completion` installs completion for the current shell (bash, zsh, fish or PowerShell) and prints where it went and how to load it:

```console
$ opentide --install-completion
✓ Installed zsh completion in ~/.zfunc/_opentide
→ source ~/.zshrc · or restart your shell
```

`opentide --show-completion` prints the script instead, to install it by hand. Both take the shell as the word after them (`opentide --show-completion fish`); a word that is not `bash`, `zsh`, `fish`, `powershell` or `pwsh` is a usage error (exit `2`). Besides commands and option names, it completes these values from the workspace:

| Value | Completes with | Read from |
|-------|----------------|-----------|
| `--uuid` (`validate`, `validate query`, `deploy`, `share` and its subcommands) | Object UUIDs, with the object's name and kind | The `name` and `metadata.uuid` lines at the top of each object file |
| `--file` (the same commands, `lint` and `query`) | Object file paths, relative to the current directory when inside it, otherwise to the workspace; a bare file name when no path matches | The object folders |
| `--type` | `rule`, `threat`, `objective`, with their folders | — |
| `--technique` (`info`) | ATT&CK ids, with their titles | `<data>/vocabulary/att&ck.vocab.toml` when `--data` or `OPENTIDE_DATA_ROOT` is set, else the ATT&CK vocabulary compiled into opentide |
| `--platform` | The platforms enabled in the workspace first, marked `enabled`, then the others | `.opentide/configurations/platforms/*.toml` |
| `--tenant` (`query`) | The tenants of the `--platform` on the command line (else of every enabled platform), with their descriptions, then `all` | `[[tenants]]` in the platform's configuration |
| `--strategy` (`deploy`, `validate query`) | `PREVIEW`, `RELEASE`, with what each deploys | — |
| `explain <code>` | Diagnostic codes, with what each one means | The pages bundled with [`opentide explain`](./explain.md) |

`validate query`, `deploy` and `query` complete rules only, and a `--type` already on the command line narrows `--uuid` and `--file`. The workspace is the one the command would use: `--repo`, then `OPENTIDE_REPO_ROOT`, then the nearest one up from the current directory. Object folders follow `[paths.objects]` in `.opentide/configurations/paths.toml` when it sets them.

The script each option writes is clap's registration for the shell: on each Tab press the shell runs `opentide` with `_OPENTIDE_COMPLETE` set to its name and the command line after `--`, and opentide prints the candidates, nothing else. Commands, option names and the choices an option takes come from the command tree, the values above from the workspace. `_OPENTIDE_COMPLETE=bash opentide` (or `zsh`, `fish`, `powershell`) prints the same script, for a shell start-up file that loads it each time (`source <(_OPENTIDE_COMPLETE=bash opentide)`). The script runs the `opentide` on your `PATH`, so it follows an upgrade; run `--install-completion` again after one all the same, since the way the script and opentide talk may change between releases. `--install-completion` writes it where earlier releases did (`~/.bash_completions/opentide.sh` loaded from `~/.bashrc`, `~/.zfunc/_opentide` loaded from `~/.zshrc`, `~/.config/fish/completions/opentide.fish`, or PowerShell's `$PROFILE`), adds the line that loads one only once, and leaves PowerShell's execution policy as it is. A script an earlier release installed asks the Python command line, which is gone: on a Tab press it prints that it is out of date, and running `opentide --install-completion` again replaces it.

Completing a value never loads the catalogue the way a command does, nor the query engines: it reads the configuration and only the first lines of each object file, and `--file` reads only those of the paths that match. That takes a few milliseconds for a catalogue of hundreds of objects, and well under a second with several thousand. In bash, spaces and shell characters in a completed path or tenant name are escaped with a backslash. When nothing matches `--file`, the shell completes file names itself.

## Strategy

`opentide deploy` takes `--strategy PREVIEW` or `--strategy RELEASE` (repeatable): the status strategy the run deploys. `validate query --live` takes the same option to narrow its check. There is no environment variable for it. See [Statuses, strategies and tenants](../usage/concepts/statuses-and-strategies.md).

- `opentide deploy --strategy PREVIEW`
- `opentide validate query --platform sentinel --live --strategy RELEASE`

`--plan` and `DEPLOYMENT_PLAN` were removed in 0.17.0. Passing `--plan`, or running `deploy` or `validate query --live` with `DEPLOYMENT_PLAN` set, fails with exit `2` and names the `--strategy` to use.

## Related

- [JSON output](./json-output.md)
- [Usage: Installation](../usage/installation.md)
- [CLI validate](./validate.md)
