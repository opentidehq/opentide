---
name: cli-e2e-testing
description: >-
  Write and debug opentide's console-script end-to-end tests: subprocess smoke tests of the
  installed `opentide`, the MCP server in the package's process, the wheel install tests, the tide_corpus
  fixture workspace, the full_set marker and CI's one Python job. Use when adding
  or changing a test that runs the console script, or when the Python job's E2E tests fail.
---

# CLI E2E Testing

The command line is the Rust core's (UC-6.2, #841): what a command prints and writes is held by
`crates/opentide-cli`'s tests (`tests/cmd/*.toml`, `cli_snapshots.rs`,
[golden](../golden/SKILL.md)). The binary's own
behaviour at a terminal, on stdio and on real folders and git repositories is held by Rust tests
that run it as a subprocess (#1139): `setup_wizard.rs` and `tui_pty.rs` (a pseudo-terminal,
through portable-pty), `lsp_start.rs` (the language server over stdio), `interrupt.rs`, and
`workspace_e2e.rs` (workspace discovery, `generate --changed` against git). Add a test there,
not here, for what the binary does. The Python E2E tests
cover what only the installed package can show: the console script and `python -m opentide`,
signals through them, the MCP server in the package's process (stdout kept to JSON-RPC whatever
else the process writes), a wheel installed in a fresh environment, and platform plugins loaded
from their entry points. The MCP server over stdio as the binary runs it (the handshake, the
frames, the workspace each launch finds) is held in Rust by
`crates/opentide-cli/tests/mcp_stdio.rs` (#1139): add such a test there, not here.

## Terminology

Use **threat**, **objective**, and **rule** in fixture names and test labels. Do **not** use legacy prefixes MDR, DOM, or TVM.

| Object   | Schema id        | Filename pattern                    |
|----------|------------------|-------------------------------------|
| threat   | `threat::1.0`    | `threat-{id}-{slug}.yaml`           |
| objective| `objective::1.0` | `objective-{id}-{slug}.yaml`        |
| rule     | `rule::1.0`      | `rule-{id}-{platform}-{slug}.yaml`  |

## Layout

```
tests/
  corpus_support.py        # tide_corpus fixtures (root conftest registers it as a plugin)
  fixtures/tide_corpus/
    manifest.toml          # slice lifecycle (current active, future reserved)
    current/               # canonical E2E workspace
  fixtures/plugin_platform/  # the sample platform plugin (acme)
  test_cli/
    test_launch.py         # opentide._cli.main, in process
    e2e/                   # @pytest.mark.cli_e2e / cli_smoke: the console script as a subprocess
  test_mcp/e2e/            # `opentide mcp start` in the package's process (stdio: mcp_stdio.rs)
  test_platforms/          # the plugin API, the plugin through `python -m opentide`
```

`tide_corpus_repo` and friends live in `tests/corpus_support.py`, registered from the
root `conftest.py` via `pytest_plugins`: `materialise_corpus(dest)` and `corpus_env(repo)` build
a corpus plus its environment for subprocess tests.

## Running tests

```bash
# E2E only (development) — selected by marker, not by path
uv run pytest tests/ -m "(cli_e2e or cli_smoke) and not full_set" --no-cov

# Unit tests (excludes E2E markers — matches CI matrix)
uv run pytest tests/ -m "not cli_e2e and not cli_smoke"

# The nightly set's E2E: a wheel built and installed per test
uv run pytest tests/ -m full_set --no-cov
```

## CI

- **`python` job** (the PR gate, Python 3.14): ONE pytest run of the unit tests and the E2E
  suite together, `tests/ --ignore=tests/test_ci -m "not full_set and not gitlab_ci_lint" -n 4`,
  with the coverage gate, on the gate build's prebuilt `_native` (no shards). Whole tree, so a
  new E2E directory is picked up by its marker alone. It runs when Python or a crate the binding
  depends on changes.
- **`python-matrix` job** (release pull requests and the nightly): the same run on 3.11, 3.12, 3.13
  and 3.15, one after another, then `tests/ -m full_set` on 3.14 — E2E tests too slow for every
  pull request, such as a wheel built and installed per test (`test_wheel_plugin_platform.py`), and
  the one that reads the live skills catalogue from GitHub
- **`cli-windows-smoke` job** (the nightly, on the release build's windows-x64 wheel):
  `test_console_script_smoke.py -m cli_smoke` — the only coverage of `spawn` platforms;
  `test_launcher_signals_e2e.py`, Ctrl-C (CTRL_BREAK_EVENT) through the console script

E2E does not contribute to coverage metrics.

### `cli_smoke` must stay out-of-process

`cli_smoke` tests run the installed console script (beside `sys.executable`) as a real child
process with `subprocess.run`: only a child process makes it `__main__`, which is what catches
import-time failures. Never call the entry point as a function there.

`test_console_script_smoke.py` takes `tide_corpus_repo` so the console script indexes a
real corpus. Running those smokes against the default empty workspace makes them pass
vacuously, because object parsing never engages.

## tide_corpus extension

1. Add YAML under `tests/fixtures/tide_corpus/current/objects/{threats,objectives,rules}/`; the fixture is in the current workspace layout (`.opentide/configurations/` and `objects/`), so every harness copies it as it is
2. Use deterministic UUIDs (`00000000-0000-4000-8xxx-…`)
3. Include platform `configurations.*` blocks for deploy payload tests
4. Register new forward slices in `manifest.toml` (`status = "reserved"` → `"active"`)

A change to the corpus changes the CLI snapshots that use it: review them with `cargo insta
review` in the same pull request ([golden](../golden/SKILL.md)).

### Author-shaped YAML (do not sanitize timestamps)

`metadata.created` / `modified` in **tutorial fences** and **tide_corpus objects** must be unquoted `YYYY-MM-DD` (the format templates emit and authors write). Issue #178 shipped because every first-user simulation quoted dates.

Guard: `tests/test_cli/test_simulation_yaml_shape.py` (unit matrix). Do not re-quote dates to make a test pass.

## Mocking policy

Mock only the network boundary: a stand-in tenant on loopback (`tests/stand_in_support.py`,
the plugin tests' `StandIn`), never the command line's own parsing, planning or output.
