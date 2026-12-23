---
name: uv
description: >-
  Manage opentide's Python environment with uv: sync the dev group, run tools through uv run,
  change or upgrade dependencies, refresh uv.lock, merge Dependabot PRs, install and run the
  pre-commit/pre-push hooks and scripts/ci-local.sh. Use for any dependency, lockfile, hook or
  local-CI question.
---

# uv — opentide

[uv](https://docs.astral.sh/uv/) is the Python package and project manager for this repo. Use it for all dependency install, test, lint, and script execution.

## When to use

- Installing or syncing dependencies
- Running pytest, ruff, ty, pre-commit, or CLI tools
- Local CI parity before push

## opentide commands

```bash
uv sync --group dev              # install dev deps (pytest, ruff, ty, pre-commit, …)
uv run pytest tests/ -v
uv run ruff check src/opentide tests scripts
uv run ty check src/opentide
uv run pre-commit install --install-hooks   # once per clone
scripts/ci-local.sh --quick      # ruff + ty
scripts/ci-local.sh              # lint + pytest (no coverage gate)
scripts/ci-local.sh --full       # lint + pytest + coverage gate — pre-push parity
```

CI (`.github/workflows/ci.yml`) runs `uv sync --group dev` in its Python jobs (the gate's with `--no-install-project`, then the build's wheel: below).

## The engine workspace member

opentide compiles its analysis engine (`bindings/python/`, PyO3 bindings of the engine crates in `crates/`, one Cargo workspace at the root) into the package: the build backend is maturin (`[build-system]` and `[tool.maturin]` in `pyproject.toml`, a mixed layout: `python-source = "src"`, the extension at `opentide/_native`). The package's version is the Cargo workspace's (`bindings/python/` takes it; `opentide.__version__` reads the installed metadata, `opentide._native.__version__` the compiled one); there is no `_version.py`.

- `uv sync` builds the editable install with the `develop` cargo profile (`[tool.uv] config-settings-package`: `build-args = "--profile develop"`) and puts the module in `src/opentide/`, so rustup must be on `PATH` (cargo runs the release `rust-toolchain.toml` pins; the declared `rust-version`, 1.95, which `yara-x-parser` and `yara-x-fmt` need, is not checked by any job). The root `cache-keys` rebuild it when the workspace's manifests, lock, sources or embedded data (`data/catalogs/`, `highlights/`) change. To force a rebuild: `uv sync --reinstall-package opentide`.
- `maturin develop --uv --profile develop` (with `maturin` from `uvx maturin@1.16.0` or `pipx`) rebuilds the module in place, the same editable install, without a full `uv sync`.
- `uv build` builds the sdist (`maturin sdist`: the workspace's build inputs, not its test data) and a `cp311-abi3-<platform>` wheel in `[tool.maturin]`'s `release` profile: `[tool.uv]`'s `config-settings-package` reaches `uv sync`, not `uv build` (uv 0.13.16: maturin says "Using build options profile … from pyproject.toml" and cargo finishes the `release` profile). `uv build --wheel -C "build-args=--profile develop"` packs the module `uv sync` compiled instead; the wheel E2E tests build theirs so (`--profile dev` under `cargo llvm-cov show-env`, which `maturin develop --profile dev` compiled). The published wheels are `release` builds by `.github/workflows/release-pipeline.yml` (PyO3/maturin-action); `uvx maturin@1.16.0 build --release --locked` builds one locally.
- CI's gate builds the wheel once (`maturin build --profile dev` in `native`); the Python job runs `uv sync --group dev --no-install-project`, `uv pip install` that wheel, copy its `_native` module into `src/opentide/` (the tests import from `src/`) and set `UV_NO_SYNC=1`, so `uv run` never builds the project again, and `OPENTIDE_TEST_WHEELHOUSE`, so the wheel E2E tests install that wheel instead of building one.

## Dependency groups

| Group | Purpose |
|-------|---------|
| `dev` | Tests, ruff, ty, pre-commit |
| `clients` | pytest-lsp for `scripts/engine/clients` (the nightly `clients` job): `uv run --isolated --only-group clients pytest scripts/engine/clients`, after `cargo build -p opentide-lsp`; isolated, so the dev environment stays and no wheel is built |

Docs build/deploy: [opentidehq/website](https://github.com/opentidehq/website). This repo validates with `scripts/validate-docs.sh`.

Add runtime deps with `uv add <package>`. Add dev tools with `uv add --group dev <package>`.

## Dependency upgrades and Dependabot

Dependabot (`.github/dependabot.yml`) opens weekly PRs for five ecosystems (every tracked lock file's directory has an entry; `tests/test_ci/test_dependabot.py` fails otherwise, so a new `Cargo.lock`, `uv.lock` or `package-lock.json` comes with its entry): `npm` (every `package-lock.json`, grouped), and `uv` (the
test toolchain grouped; ruff and ty on their own), `github-actions` (one grouped PR; actions
are pinned by commit SHA with a `# vX.Y.Z` comment) and `pre-commit` (remote hooks only —
ruff and ty run as local hooks from `uv.lock`) and `cargo` (the Rust workspace: minor and
patch bumps grouped, majors on their own; the workspace's own `opentide*` crates and `vstd`,
which moves with `xtask/verus.toml`, are ignored, and so are `signal-hook`, `compact_str` and `walkdir` majors while crossterm, garde and notify/gix-fs pin the old ones (one copy each, for cargo deny); the Datadog oracle's and the placeholder's locks have a second, grouped entry).

To merge one:

1. Green CI is necessary but not sufficient: a Dependabot PR's checks ran on the base it was
   opened against. If `development` has moved, re-check on the current base before merging
   (`git merge-tree --write-tree origin/development origin/<branch>` must be clean; for a
   ruff/ty bump run `uvx ty@<new> check src/opentide` / `uvx ruff@<new> check src/opentide tests`).
2. ty renames rules between patch releases. A ty bump that reds lint is usually a rename:
   compare the reported sites with `[tool.ty.rules]` in `pyproject.toml` before changing code.
3. Squash-merge, matching the repo history.
4. Two Dependabot PRs that both touch `uv.lock` conflict after the first merges. Never
   hand-edit the lockfile: `uv lock` on the branch (or `@dependabot rebase`).

To refresh everything within the declared constraints yourself:

```bash
uv lock --upgrade              # review the "Updated ..." lines
uv sync --group dev
scripts/ci-local.sh            # lint + unit tests at minimum
```

Watch for resolver walk-backs: `boto3>=1.35` exists because python-dateutil 3.0 once sent
the resolver back to boto3 0.0.3. `mcp>=2.3,<3` since the MCPServer migration (#581).
`pre-commit`'s virtualenv takes filelock, whose security fixes (4.2.1) need Python 3.11: a
`requires-python` below 3.11 would make uv lock a vulnerable filelock for that fork. Check
`grep -c '^name = "filelock"' uv.lock` is 1 after a refresh.

## Conventions

- **Always** `uv run …` — do not activate `.venv` manually or call bare `python` / `pip`.
- Lockfile: `uv.lock` — commit when dependencies change.
- Python: `requires-python = ">=3.11"` (3.11 to 3.15); CI runs 3.14 on every pull request, 3.11–3.13 and 3.15 in the nightly set (`.github/AGENTS.md`).
- There are no optional extras: `pip install opentide` ships every platform SDK. Day-to-day dev uses `--group dev`. Never add an extra; a new runtime dependency goes in `[project] dependencies`.

## Hooks

```bash
uv run pre-commit install --install-hooks
```

- **pre-commit:** whitespace, YAML/TOML, ruff check, ruff format, ty (staged). ruff and ty are local hooks that run the versions pinned in `uv.lock`, so a hook never disagrees with CI.
- **pre-push:** `scripts/ci-local.sh --full` when code/CI paths change; `scripts/validate-docs.sh` when `docs/` changes

The pre-push hook runs on `git push`.

- Do **not** run `pre-commit run --all-files`: the whitespace hooks would rewrite dozens of
  untouched data files, golden fixtures and templates (trailing spaces there can be content).
  Hooks are meant for staged files.
- Claude Code cloud sessions run `.claude/hooks/session-start.sh`, which syncs the dev group
  but does not install the git hooks (pre-push takes ~10 min). Run `scripts/ci-local.sh`
  yourself before pushing.

## General uv reference

Scripts, tools, migration from pip/poetry/pyenv:

```bash
uv run script.py
uvx ruff check .                 # ephemeral tool (prefer uv run in this repo)
uv add requests
uv lock
uv python install 3.12
```

Full upstream docs: https://docs.astral.sh/uv/llms.txt
