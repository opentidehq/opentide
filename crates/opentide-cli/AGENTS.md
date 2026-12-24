# opentide-cli — agent guide

The opentide command line, all of it: one `main(argv)` behind the standalone binary and the Python
and npm launchers ([ADR 0003](../../docs/internal/adr/0003-cli-is-opentide-cli.md)). Each module's
`//!` comment says how it works; this page says where to look and what must stay true.

## Place

application (`xtask/layers.toml`), the tier above `opentide-lsp`. This crate owns the terminal, the
process and the filesystem, and hosts the language server (`lsp start`). The bindings sit above it.

## Rules

**What the command line promises.** The envelope's keys and their order, the exit codes (0, 1, 2, 3,
70, 130), every `failure.code`, the document of `opentide --json commands`, and what the renderers
print are a contract. Reviewed snapshots hold it (`tests/cli_snapshots.rs`, `tests/render.rs`): read
a snapshot's diff before you accept it.

**Output**

- stdout carries the command's output or its one JSON document, and nothing else. Logs, usage
  errors in the text modes, the crash report and `error: interrupted` go to stderr. In `mcp` mode
  the framework never writes to stdout.
- A write to stdout or stderr that fails is the run's error: exit 1, or a quiet end when the reader
  closed the pipe. Write through `Run::emit` and return its `io::Result`.
- Everything the command line writes about itself (logs, crash report, crash log) goes through
  `redact::Redactor`. Never print an environment value, a URL or a configuration value without it.
- Redact a value as it was written, before it is escaped or formatted (JSON, `{:?}`, shell
  quoting): an escaped secret no longer matches.
- Library crates log through `tracing` and never print; `logging.rs` writes their events.

**Commands**

- A command takes its arguments and a context, and returns a `Report`. It never prints or exits
  itself: `Run::emit_report` prints it in the run's mode.
- Open the workspace with `commands::open_for`, so that a broken file is reported as `config_parse`
  with its place.
- Read a repository through `opentide_compile::git`. Only `doctor` and the home screen run the `git`
  program, through `Env::steer_git`.
- Fill the user's YAML templates line by line. Never write parsed YAML back.
- Edit the user's JSON through `setup/jsonc.rs`, which keeps comments and every other byte.
- `setup` writes through `setup/stage.rs`: `--plan` lists the writes, a run commits them. Never
  write through a symbolic link.
- A long job polls `Run::interrupted` and stops. The run then exits 130 and prints no document; a
  second Ctrl-C, or five seconds, ends the process.
- WebAssembly has no threads. Ask `threads::AVAILABLE` before a command starts one.

**Arguments**

- Parsing is clap's, set once in `catalog::parse_settings`: the last of a repeated option wins, and
  a negative number is a value. The global flags are read before the line is known to be valid
  (`app::lenient_matches`).
- `tree.rs` is the catalogue. What clap cannot say about an option is a row of `tree_meta.rs`, never
  a special case in `catalog.rs`.
- Edit `data/output-schemas.json` by hand when a command's document changes.
  `tests/output_schemas.rs` checks the documents against it.

**Hosts**

- `mcp/`: the shapes are `data/mcp/manifest.json`, edited by hand. The
  [mcp-server](../../.agents/skills/mcp-server/SKILL.md) skill has the rest.
- `serve/`: one message a line, handled in order, except `$/cancelRequest` and `exit`, which act at
  once. A panic answers `-32603` and the loop goes on. The contract is `docs/cli/serve.md`.
- `completion`: a Tab press reads the root, the configuration and the first lines of each object,
  never the whole catalogue, and prints candidates only.
- `tui/`: deploys are dry runs only, and it holds no credential value.

## Map

| Path | What |
|------|------|
| `tree.rs`, `tree_meta.rs`, `catalog.rs`, `schemas.rs`, `help.rs` | The command tree in clap, and what is printed from it: `opentide commands`, output schemas, `--help` |
| `app.rs`, `app/` | One run, from the arguments to the exit code. `app/dispatch.rs`, then one module a help group: `author`, `ship`, `workspace`, `integrations` |
| `mode.rs`, `env.rs`, `envelope.rs`, `json.rs` | The output mode, the JSON envelope, the exit codes |
| `usage.rs`, `suggest.rs` | clap's errors in the command line's words, and "did you mean" |
| `logging.rs`, `crash.rs`, `redact.rs` | Logs, the crash report, redaction |
| `commands/validate*.rs`, `lint.rs`, `query*.rs`, `backtest/` | Check and run rules |
| `commands/deploy*.rs`, `drift*.rs`, `share/`, `sync*.rs` | Send to tenants, and compare with them |
| `commands/generate.rs`, `extract/`, `new/`, `migrate*.rs` | Write files |
| `commands/setup/` | Set up a repository: the steps, the wizards, the skills' install |
| `commands/result.rs` | `CommandResult`, a command's typed result, and the one place it becomes a `Report` |
| `render/` | Styled text, code frames, tables, progress, SARIF, CI summaries |
| `embed.rs` | What a host that runs opentide in its own process calls |
| `mcp/`, `serve/`, `commands/lsp.rs`, `tui/` | The MCP server, the editor's host, the language server, the terminal UI |
| `explain.rs` | `opentide explain`: the pages of `src/opentide/data/diagnostics/`, compiled in |

The query engines behind `validate` and `lint` are
[`opentide-analysis`](../opentide-analysis/AGENTS.md)'s, re-exported as `queries`.

## Test

```bash
cargo nextest run -p opentide-cli                # everything
cargo nextest run -p opentide-cli render         # the renderers against their snapshots
cargo xtask fuzz run cli --minutes 1             # the argv fuzz target
```

- `tests/cli_snapshots.rs` runs each case of `tests/golden/cases.toml` in process
  ([`tests/golden/README.md`](../../tests/golden/README.md)). A new case runs in json mode.
- Tests that need a terminal use a pseudo-terminal (`tests/setup_wizard.rs`, `tests/tui_pty.rs`).
- Tests that need a tenant replay a cassette or talk to a stand-in; none reaches the network.
