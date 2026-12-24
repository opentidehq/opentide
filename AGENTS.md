# opentide — Agent Guide

**opentide** (`opentide`) — spec-driven development for agentic detection engineering. A versioned Python package on PyPI for detection-as-code: validate, index, generate schemas, deploy, and document rules across fourteen security platforms, with a Rust engine (query languages, Tide YAML, the language server) compiled in.

**Entry point:** this file is the map; people start at [`CONTRIBUTING.md`](CONTRIBUTING.md). Read the guide of the area you change (below), then the skill that matches the task.

**Repository:** [opentidehq/opentide](https://github.com/opentidehq/opentide). Trunk: `development`. The plan that is moving every implementation into one Rust workspace: [`docs/internal/unified-core.md`](docs/internal/unified-core.md) (epic [#790](https://github.com/opentidehq/opentide/issues/790)).

## Map

| Path | What it is | Read first |
|------|------------|------------|
| `src/opentide/` | The PyPI package: the console script, the SDK, the models, the plugin API, bundled data (`src/opentide/data/`) around the Rust core | [`src/AGENTS.md`](src/AGENTS.md) |
| `tests/` | The Python suite: the SDK, the plugin API, the console script's E2E, MCP and LSP stdio, docs and CI contracts | the testing skills below |
| `tests/golden/` | The command line's snapshot cases (`cases.toml`) and their fixtures, which `crates/opentide-cli/tests/cli_snapshots.rs` runs: the `--json` contract, written files, exit codes and a small rendering set | [`tests/golden/README.md`](tests/golden/README.md) |
| `Cargo.toml`, `Cargo.lock` | One Cargo workspace: lints, shared dependencies, profiles | [`crates/AGENTS.md`](crates/AGENTS.md) |
| `crates/opentide/` | The `opentide` crate: the Rust SDK (the facade), the only crate with a stability promise | [`crates/opentide/AGENTS.md`](crates/opentide/AGENTS.md) |
| `crates/opentide-*/` | The engine and language server crates, one guide each | `crates/<crate>/AGENTS.md` |
| `bindings/python/` | The PyO3 binding compiled into the package as `opentide._native` | [`bindings/python/AGENTS.md`](bindings/python/AGENTS.md) |
| `bindings/node/` | The npm package `@opentide/opentide`: the napi-rs binding of the facade, the SDK and the `opentide` bin for Node.js | [`bindings/node/AGENTS.md`](bindings/node/AGENTS.md) |
| `xtask/` | `cargo xtask`: the layer check (`xtask/layers.toml`), the benchmarks (`bench`, budgets in `tests/bench/`), `codegen`, `cassettes`, `corpus` | [`xtask/AGENTS.md`](xtask/AGENTS.md) |
| `highlights/`, `data/catalogs/`, `editors/`, `packages/`, `crates/testdata/`, `scripts/engine/` | What the engine compiles in, its hosts, fuzzing and tooling | [`crates/AGENTS.md`](crates/AGENTS.md) |
| `docs/` | The site's four tabs (Usage, CLI, MCP, SDK); `docs/internal/` (with the ADRs, `docs/internal/adr/`) and `docs/engine/` for maintainers | [`docs/README.md`](docs/README.md) |
| `.github/` | CI, CodeQL, release and Dependabot workflows | [`.github/AGENTS.md`](.github/AGENTS.md) |
| `scripts/` | `ci-local.sh`, `codeql-local.sh`, `validate-docs.sh`, `ast_equivalence.py`, `build/` | this file, "Checks" |
| `.agents/skills/` | The skills below; `.claude/skills` links to them | the table below |
| `publishing/` | Name placeholders for crates.io and npm, rehearsed by `release-pipeline.yml`'s `sources` job; the binaries' installers the release ships | [`docs/internal/publishing.md`](docs/internal/publishing.md) |

## Skills — when to read which

| Task | Skill |
|------|-------|
| Writing or reviewing any change; definition of done | [`.agents/skills/review-checklist/SKILL.md`](.agents/skills/review-checklist/SKILL.md) |
| Driving a PR to green: CI failures, review threads, merge state | [`.agents/skills/steward/SKILL.md`](.agents/skills/steward/SKILL.md) |
| Several agent sessions at once: branches per PR, the merge steward's loop, review tiers, environment set-up, blocked sessions, briefs and their precedent | [`.agents/skills/orchestration/SKILL.md`](.agents/skills/orchestration/SKILL.md) |
| Dependencies, Dependabot, `uv run`, pre-commit, local CI | [`.agents/skills/uv/SKILL.md`](.agents/skills/uv/SKILL.md) |
| Ruff lint / format failures | [`.agents/skills/ruff/SKILL.md`](.agents/skills/ruff/SKILL.md) |
| ty type-check failures, annotations | [`.agents/skills/python-typing/SKILL.md`](.agents/skills/python-typing/SKILL.md) |
| CodeQL alerts or security workflows | [`.agents/skills/codeql/SKILL.md`](.agents/skills/codeql/SKILL.md) |
| pytest fixtures, mocks, test design | [`.agents/skills/python-testing-patterns/SKILL.md`](.agents/skills/python-testing-patterns/SKILL.md) |
| Coverage gaps, `--cov-fail-under` | [`.agents/skills/pytest-coverage/SKILL.md`](.agents/skills/pytest-coverage/SKILL.md) |
| GitHub Actions workflows | [`.agents/skills/github-actions-templates/SKILL.md`](.agents/skills/github-actions-templates/SKILL.md) |
| CLI E2E tests, tide_corpus, deploy payloads | [`.agents/skills/cli-e2e-testing/SKILL.md`](.agents/skills/cli-e2e-testing/SKILL.md) |
| MCP server tools, resources, stdio | [`.agents/skills/mcp-server/SKILL.md`](.agents/skills/mcp-server/SKILL.md) |
| Documentation pages, Fumadocs structure, doc/code sync | [`.agents/skills/docs-maintenance/SKILL.md`](.agents/skills/docs-maintenance/SKILL.md) |
| Changelog entries and release notes: summary, Upgrade, Breaking, categories | [`.agents/skills/release-notes/SKILL.md`](.agents/skills/release-notes/SKILL.md) |
| Releases (the release train, `publish.yml`: PyPI, crates.io, npm, binaries), release candidates, `v*` tag, install pins, post-release skills review | [`.agents/skills/release-management/SKILL.md`](.agents/skills/release-management/SKILL.md) |
| Building, linting, testing any Rust crate: toolchain, clippy, nextest, insta, command-line cases, xtask, worktrees and target pools | [`.agents/skills/rust/SKILL.md`](.agents/skills/rust/SKILL.md) |
| Changing what a command prints or writes: the snapshot cases, `cases.toml`, `cargo insta review` | [`.agents/skills/golden/SKILL.md`](.agents/skills/golden/SKILL.md) |
| Mutation testing with cargo-mutants: answering a `mutants` issue (kill, equivalent, gone), running it by hand, the nightly's plan, shards and report | [`.agents/skills/mutants/SKILL.md`](.agents/skills/mutants/SKILL.md) |
| Formal verification with Verus: whether a function is in scope, proofs in place, `cargo xtask verify`, reviewing a verified module | [`.agents/skills/verus/SKILL.md`](.agents/skills/verus/SKILL.md) |
| The engine's Rust crates, `Cargo.toml`, `Cargo.lock` | [`.agents/skills/rust-engine/SKILL.md`](.agents/skills/rust-engine/SKILL.md) |
| The query parsers: lexers, grammars on `crates/opentide-parse`, `.ungram`, keyword tables | [`.agents/skills/parser/SKILL.md`](.agents/skills/parser/SKILL.md) |
| The language server host (`crates/opentide-lsp`), `editors/` | [`.agents/skills/lsp-host/SKILL.md`](.agents/skills/lsp-host/SKILL.md) |
| WebAssembly (`crates/opentide-wasm`), npm `packages/` | [`.agents/skills/wasm-hosts/SKILL.md`](.agents/skills/wasm-hosts/SKILL.md) |
| `data/catalogs/`, HighlightSpec, conformance corpora, the vendor-parser oracles | [`.agents/skills/catalogs/SKILL.md`](.agents/skills/catalogs/SKILL.md) |
| A new query language in the engine | [`.agents/skills/add-language/SKILL.md`](.agents/skills/add-language/SKILL.md) |
| `crates/CHANGELOG.md`, the engine crates' release notes | [`.agents/skills/engine-release-notes/SKILL.md`](.agents/skills/engine-release-notes/SKILL.md) |

The engine's skills (the last seven rows) came from opentidehq/language-server; their own index, with
the engine's hard rules, is [`crates/AGENTS.md`](crates/AGENTS.md). Claude Code discovers the skills
through `.claude/skills` (a symlink to `.agents/skills`); cloud sessions run
`.claude/hooks/session-start.sh`, which syncs the dev environment.

## Ground rules

| Rule | Detail |
|------|--------|
| VCS | git, one branch per change, cut from `origin/development` |
| PRs | `gh pr create --base development`; a stacked PR targets the branch below it |
| Trunk | `development` |
| Scope | One concern per change / PR |
| Issues | Every issue is on the milestone of the release that ships it, from the moment it is filed ([orchestration](.agents/skills/orchestration/SKILL.md), section 9) |
| Issues | An assigned issue is taken, unless the user or your orchestrator gave it to you. Before the first edit, claim yours: assign it and comment with the owner ([`orchestration`](.agents/skills/orchestration/SKILL.md) section 9) |
| Commits | Conventional Commits (`feat`, `fix`, `refactor`, `docs`, `chore`, `test`, `ci`) |

Branch naming: `<type>/<short-slug>` (e.g. `feat/sentinel-query-cache`).

Never push to `development` directly, force-push a branch someone else is working on, or rewrite history that is already on `origin`.

## Daily workflow

```bash
uv sync --group dev
uv run pre-commit install --install-hooks   # once per clone

git fetch origin
git switch -c feat/slug origin/development
# … edit files …
git add <paths>
git commit -m "feat(scope): …"
scripts/ci-local.sh --full
git push -u origin feat/slug                  # triggers pre-push hooks
gh pr create --base development --fill
```

| Step | Command |
|------|---------|
| Status | `git status`, `git log --oneline origin/development..` |
| Update from trunk | `git fetch origin && git rebase origin/development` (or merge, once the branch is shared) |
| Stacked PR | branch from the PR below, then `gh pr create --base <that-branch>` |
| After merge | `git switch development && git pull` → `git branch -d feat/slug` |

## Parallel agents: worktrees and target pools

How sessions split work, merge and unblock each other is in
[`orchestration`](.agents/skills/orchestration/SKILL.md); this section is the local mechanics.

Agents that work at once each take a git worktree and a target pool of their own: a Cargo target
directory outside the worktree. Two worktrees never use one pool at the same time. A pool outlives
its worktree, so the next worktree it serves, one after another, finds the dependencies compiled:

```bash
git fetch origin
git worktree add -b feat/slug ../wt/slug origin/development
cd ../wt/slug
# POOL names a pool no other worktree uses now (ls ../.target): the next line fails without it
export CARGO_TARGET_DIR="$(cd .. && pwd)/.target/${POOL:?name a pool no other worktree uses now}"
export CARGO_INCREMENTAL=0                      # one-shot runs: no incremental cache to grow
git ls-files -z | xargs -0 touch -c             # the pool served another worktree: rebuild this one's crates
uv sync --group dev                             # this worktree's .venv; _native builds in the pool
```

- `CARGO_TARGET_DIR` must be absolute: cargo resolves a relative one against each command's working
  directory, so a run from a subdirectory would start a new multi-GB target there.
- One pool per worktree in use. Cargo judges a workspace crate fresh by modification times, not
  content, and every worktree's crates build to the same artifacts in a pool: after another
  worktree's build, an older file here counts as built, so cargo runs the other worktree's code
  (and its `env!("CARGO_MANIFEST_DIR")` paths) without a word. Cargo's lock on the target
  directory only makes two builds wait for each other. Touch the tracked files when a pool passes
  to another worktree, as above; agents working at once cannot know when to, so they never share a
  pool, and whoever starts them gives each its `POOL`. CI is not affected: every run starts from a
  fresh checkout.
- `touch -c` only updates the modification times of files that exist: a tracked file deleted in
  the worktree stays deleted (plain `touch` recreates it empty, and `git commit -a` commits that).
- A compiler cache does not bridge pools as this recipe stands: sccache (0.19) keys each crate on
  every `CARGO_*` variable, `CARGO_TARGET_DIR` included, so two pools never share an entry.
- Size pools to the disk (a warm pool is several GB). Keep each pool's environment the same
  (`RUSTFLAGS`, `CARGO_PROFILE_*`): a change rebuilds the workspace crates. CI's Rust jobs set
  `CARGO_PROFILE_DEV_DEBUG=line-tables-only`.
- nextest keeps its JUnit report under the worktree's own `target/nextest/` (gitignored), whatever
  `CARGO_TARGET_DIR` says.
- Done with a worktree: `git worktree remove ../wt/slug`; delete a pool nothing uses any more.

## Checks

| Loop | Command |
|------|---------|
| Rust, while editing | `cargo check -p <crate>`; `cargo nextest run --profile fast` (whole workspace, about 15 s warm; `-p <crate>` for one) |
| Rust, before a commit | `cargo fmt --all --check`, `cargo xtask verusfmt --check` (what is in `verus!`, which rustfmt skips), `cargo clippy --workspace --all-targets -- -D warnings`, `cargo xtask check-layers` |
| Rust, everything | `cargo nextest run --workspace --profile ci` and `cargo test --workspace --doc` (nextest runs no doctests), or `cargo test --workspace` |
| Python, while editing | `uv run pytest tests/<area> -q --no-cov` |
| Lint and types | `scripts/ci-local.sh --quick` (ruff, ty, cargo fmt, verusfmt, clippy, layers, engine checks, `uv build`) |
| Before a push | `scripts/ci-local.sh --full` (adds nextest `ci`, doctests, rustdoc, the crates' package and licence scan, pytest with the coverage gate, the E2E suite, GitLab CI lint; WebAssembly and fuzz smoke when their tools are installed) |

CI (`ci.yml`, [`.github/AGENTS.md`](.github/AGENTS.md)) runs, on a pull request, only what the
change affects, on Linux: the changed crates and their reverse dependencies, tested in up to six
shards side by side under nextest's `pr` profile (the `ci` profile without the tests of 30 s or
more, which a push and the nightly run), the `_native` extension, the Python suite and E2E
when the command line or Python changed, each specialised job (Node, WASI, GitLab CI
lint, the facade's semver checks, cargo deny, docs) when its paths changed; one required check,
`PR gate`. A push to a base branch runs every job on Linux. One workflow per cadence: a release
pull request also runs `release-check.yml`, every package and its install on each OS, and Python
3.11 to 3.13 and 3.15; the nightly (`nightly.yml`, its own schedule) adds the workspace's tests on
macOS and Windows, coverage, benchmarks, every fuzz target for ten minutes (`engine-fuzz.yml`), lsp
parity, the vendor-parser oracles and the release check, and never gates. Nothing compares
with the retired Python CLI: the command line is held by its snapshots (`tests/golden/README.md`).
The test profiles are in [`.config/nextest.toml`](.config/nextest.toml); CI's jobs are in
[`.github/AGENTS.md`](.github/AGENTS.md).

## Code quality bar

- **One bar for the whole package.** ruff covers every module under `src/opentide`, `tests`
  and `scripts` (the engine's `scripts/engine/` too), and ty covers all of `src/opentide`;
  neither has an exclude list. Never add one: fix the code or, where a tool is wrong, suppress
  the single site with a reason (`# noqa: RULE -- why`, `# ty: ignore[rule]  # why`).
- **The Rust workspace** passes rustfmt and `clippy -D warnings` under the lints in the root
  [`Cargo.toml`](Cargo.toml) (`[workspace.lints]`: `unsafe_code` forbidden in every crate,
  `clippy::pedantic`, no `unwrap`/`expect`/`dbg!`/`todo!`/`unimplemented!` outside tests,
  `missing_docs`). Fix what a lint reports, or put `#[expect(lint, reason = "...")]` on the
  narrowest item where it fires; growing the workspace's allow-list is a decision of its own.
  Crates depend only downward ([`xtask/layers.toml`](xtask/layers.toml)). Details:
  [`crates/AGENTS.md`](crates/AGENTS.md).
- **Typed.** New and touched Python functions are fully annotated and ty-clean.
- **Correctness over style.** [`review-checklist`](.agents/skills/review-checklist/SKILL.md)
  lists the defect classes that have shipped here before; check every diff against it.

Configuration: `pyproject.toml` → `[tool.ruff]`, `[tool.ty]`; `Cargo.toml`, `clippy.toml`,
`rustfmt.toml`. Skills: [ruff](.agents/skills/ruff/SKILL.md),
[python-typing](.agents/skills/python-typing/SKILL.md),
[rust-engine](.agents/skills/rust-engine/SKILL.md).

## Platforms

Fourteen built-in platforms. The one source of truth is the registry,
[`crates/opentide-schema/src/platforms.rs`](crates/opentide-schema/src/platforms.rs) (`PLATFORMS`):
`--platform`'s choices, `setup`, `info`, `doctor`, the connectors and the MCP capabilities read it, and
`opentide info --json` (`platforms[].can_deploy`, `can_validate`, `can_query`, `backtest`) prints it. Change a
capability there, not in a list of names.

| `--platform` | Product | Deploy | Compiled without a tenant (`validate`'s compile check, the dry run's payload) | Tenant check (`validate query --live`) | Offline engine (`validate`'s `queries` check, `validate query`) | `opentide query` | `opentide backtest` | Exclusions |
|---|---|:-:|:-:|:-:|---|---|---|---|
| `sentinel` | Microsoft Sentinel | ✅ | ✅ | ✅ | KQL | KQL | available (replayed) | available (inline) |
| `microsoft_defender` | Microsoft Defender | ✅ | — | ✅ | KQL | KQL | available (replayed) | available (inline) |
| `splunk` | Splunk Enterprise Security | ✅ | — | ✅ | SPL | SPL | available (replayed) | available (inline) |
| `sentinel_one` | SentinelOne | ✅ | — | ✅ | S1QL 2.0 (`.s1ql`) | PowerQuery | available (estimated) | no (target: inline) |
| `crowdstrike` | CrowdStrike Falcon | ✅ | — | `supported: false` | CQL | CQL | available (replayed) | no (target: inline) |
| `harfanglab` | HarfangLab | ✅ | — | `supported: false` | YARA (HarfangLab profile; `.yar`, `.yara`), Sigma (HarfangLab dialect; `.sigma`, `.yml`, `.yaml`) | telemetry search | no | no (target: inline) |
| `carbon_black_cloud` | Carbon Black Cloud | ✅ | — | ✅ | Lucene (Carbon Black dialect) | Lucene | available (estimated) | available (inline) |
| `elastic` | Elastic Security | ✅ | ✅ | ✅ | ES\|QL, EQL, Kibana KQL, Lucene | ES\|QL, EQL, Kibana KQL, Lucene | available (native) | available (inline) |
| `sysdig` | Sysdig Secure | ✅ | ✅ | `supported: false` | Falco | — | no | no (target: native) |
| `bitdefender` | Bitdefender GravityZone | ✅ | ✅ | `supported: false` | YARA (Bitdefender profile; `.yar`, `.yara`) | — | no | no |
| `graylog` | Graylog | ✅ | ✅ | ✅ | Lucene (Graylog dialect) | Lucene | available (replayed) | available (inline) |
| `exabeam` | Exabeam New-Scale SIEM | ✅ | ✅ | ✅ | Exabeam Query Language (`.exabeam`) | Exabeam Query Language | available (replayed) | no (target: inline) |
| `google_secops` | Google Security Operations | ✅ | ✅ | ✅ | YARA-L 2.0 (`.yaral`, `.yl2`) | YARA-L 2.0 | available (native) | available (inline) |
| `datadog` | Datadog Cloud SIEM | ✅ | ✅ | ✅ | Datadog search syntax (`.datadog`) | Datadog search syntax (Logs Search) | available (estimated) | available (inline) |

All 14 deploy; 10 have a tenant check, 14 an offline engine, 12 `opentide query`, 11 `opentide backtest` (0 pending). 8 compile exclusions (5 pending, 1 takes none). A check a platform
does not have is `supported: false`, never a fake pass. **Exclusions** is the registry's `exclusions`: an entry
that applies on a platform that does not compile them (pending or none) is `exclusion_unsupported`, never dropped.
HarfangLab's mode is its Sigma rules' (YARA rules take none), Elastic's every rule's but `machine_learning`.
Every platform's block is also checked by its model (`opentide validate`'s `schema` check) and, in the
editor, by the language server. A change to this table is a change to the registry, the user docs
(`docs/cli/validate.md`, `docs/usage/concepts/platforms.md`, `docs/cli/new.md`, `docs/cli/query.md`,
`docs/cli/setup.md`, `docs/usage/installation.md`) and opentidehq/skills (item 5 below); `xtask/tests/platform_docs.rs`
fails when this table, its counts or those pages disagree with the registry.

## Definition of done

1. Each fix has a regression test that fails without it; each feature has tests at the
   level it is used (unit, CLI E2E, MCP). **Behaviour is held by unit and end-to-end tests;
   snapshots hold the `--json` contract, the files a command writes, exit codes and a small
   rendering set** ([`tests/golden/README.md`](tests/golden/README.md)). A new snapshot case runs
   in json mode; it is not a place to pin wording. Write the tests to kill mutants
   ([`mutants`](.agents/skills/mutants/SKILL.md) section 6's habits), but a pull request runs
   no mutation testing and no fuzzing: both are the nightly's, which files what survives or
   crashes, and `PR gate` checks neither. A fuzz generator's choices are `choose!` and `dispatch!`, held by a census test that pins a digest of
   what they write (section 6, habit 6); the fuzz targets' oracles are not mutated (section 2).
2. `scripts/ci-local.sh --full` passes.
3. User-visible change → a changelog fragment, `changelog.d/<issue>-<slug>.<category>.md` (the
   engine's in `crates/changelog.d/`), written to
   [release-notes](.agents/skills/release-notes/SKILL.md): never an edit of `CHANGELOG.md`, which
   the release's notes PR folds the fragments into, so concurrent PRs never conflict on it
   ([`changelog.d/README.md`](changelog.d/README.md)); CLI/MCP/SDK surface change →
   `docs/` ([docs-maintenance](.agents/skills/docs-maintenance/SKILL.md)).
4. Mechanical refactors are proven behaviour-preserving with
   `uv run python scripts/ast_equivalence.py <base-rev>`.
5. A platform added or removed, a platform's capabilities (deploy, `--live`, `opentide query`),
   rule types or query languages changed, or a CLI/MCP name that skills use renamed → a
   companion PR on [opentidehq/skills](https://github.com/opentidehq/skills) (platform skill,
   `coverage.json`), linked from this one ([review-checklist](.agents/skills/review-checklist/SKILL.md) item 7).
6. A platform added, or its block or query language changed → its spec in
   [opentidehq/specifications](https://github.com/opentidehq/specifications) first:
   `specs/platforms/<id>-1.0.md` (and `specs/languages/` for a new language), with the
   fixtures and request goldens, merged before the platform ships
   ([review-checklist](.agents/skills/review-checklist/SKILL.md) item 8). A new platform, or a
   new major revision of its block, also needs an RFC. A bug fix or a correction never does, even a breaking one: it is a spec update (a new
   version, a History row and a changelog entry). An RFC is only for a change that extends or
   changes the framework ([the test](https://github.com/opentidehq/specifications/blob/main/GOVERNANCE.md#when-a-change-needs-an-rfc)). `cargo xtask
   spec-fields` fails while a platform of the registry has no spec there (`datadog` shipped in
   1.2.0 without one: specifications#115).
7. A platform added, or its deploy changed → **pull-request staging creates, adopts by marker
   and retires** ([#4229](https://github.com/opentidehq/opentide/issues/4229)): the platform
   deploys to a staging tenant from a pull or merge request (create, update, disable, delete) as
   from the production job, with no `deployment_state_unpersisted`. A platform whose vendor
   assigns the rule id writes the opentide marker into what it sends, finds a rule an earlier run
   created by it (`adopts_by_marker` in the registry), and records the id in the pull request's
   inflight id record (`.opentide/inflight/deployment/`). Every platform, whoever assigns the
   id, deletes its staging copy when the change closes unmerged (`opentide deploy
   retire-staging`, `Deployer::retires_staged()`), as its spec's "Pull-request staging" section
   says. No doc tells users to give a platform no staging tenant, or to deploy it to production
   only. `xtask/tests/platform_docs.rs` fails while a platform of the registry refuses a
   pull-request create or does not retire, or while Sysdig's Falco definitions or Splunk's
   macros are not adopted by name (`SYSDIG_FALCO_ADOPTS_BY_NAME`,
   `SPLUNK_MACROS_ADOPTS_BY_NAME`). It has no exceptions; one would name its issue there.

## Docs

Fumadocs-ready content under [`docs/`](docs/), four tabs: Usage, CLI, MCP, SDK. Authoring guide: [`docs/README.md`](docs/README.md). Agent skill: [`.agents/skills/docs-maintenance/SKILL.md`](.agents/skills/docs-maintenance/SKILL.md). The engine's design notes are in [`docs/engine/`](docs/engine/), outside the site.

- [`docs/internal/test-plan.md`](docs/internal/test-plan.md)
- [`docs/cli/migrate.md`](docs/cli/migrate.md): `opentide migrate`, objects from an earlier model
