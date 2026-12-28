# opentide — Agent Guide

**opentide** is spec-driven development for agentic detection engineering. It is a Python package on
PyPI that validates, indexes, documents and deploys detection rules on fourteen security platforms,
with a Rust engine compiled in.

This file is the map and the rules that hold everywhere. People start at
[`CONTRIBUTING.md`](CONTRIBUTING.md). Read the guide of the area you change, then the skill that
matches the task.

The trunk is `development` of [opentidehq/opentide](https://github.com/opentidehq/opentide). The
architecture is in [`docs/internal/unified-core.md`](docs/internal/unified-core.md), its decisions in
`docs/internal/adr/`.

## Map

| Path | What it is | Read first |
|------|------------|------------|
| `src/opentide/` | The Python package: console script, SDK, plugin API, bundled data | [`src/AGENTS.md`](src/AGENTS.md) |
| `crates/` | The Cargo workspace: the engine, the command line, the language server | [`crates/AGENTS.md`](crates/AGENTS.md), then the crate's own |
| `crates/opentide/` | The Rust SDK, the only crate with a stability promise | [`crates/opentide/AGENTS.md`](crates/opentide/AGENTS.md) |
| `bindings/python/` | The binding compiled into the package as `opentide._native` | [`bindings/python/AGENTS.md`](bindings/python/AGENTS.md) |
| `bindings/node/` | The npm package `@opentide/opentide` | [`bindings/node/AGENTS.md`](bindings/node/AGENTS.md) |
| `highlights/`, `data/catalogs/`, `editors/`, `packages/`, `scripts/engine/` | What the engine compiles in, its hosts and its tooling | [`crates/AGENTS.md`](crates/AGENTS.md) |
| `xtask/` | `cargo xtask`: the repository's checks, generators and benchmarks | [`xtask/AGENTS.md`](xtask/AGENTS.md) |
| `tests/` | The Python suite: SDK, plugins, console script, docs and CI contracts | the testing skills below |
| `tests/golden/` | The command line's snapshot cases | [`tests/golden/README.md`](tests/golden/README.md) |
| `docs/` | The site's four tabs; `docs/internal/` and `docs/engine/` are for maintainers | [`docs/README.md`](docs/README.md) |
| `.github/` | CI, the nightly, releases, Dependabot | [`.github/AGENTS.md`](.github/AGENTS.md) |
| `publishing/` | Name placeholders for crates.io and npm, and the installers a release ships | [`docs/internal/publishing.md`](docs/internal/publishing.md) |

## Skills — when to read which

`.claude/skills` links to `.agents/skills`.

| Task | Skill |
|------|-------|
| Write or review any change; definition of done | [`review-checklist`](.agents/skills/review-checklist/SKILL.md) |
| Drive a pull request to green | [`steward`](.agents/skills/steward/SKILL.md) |
| File an issue, or start, pause or finish work on one | [`issues`](.agents/skills/issues/SKILL.md) |
| Run several agent sessions at once | [`orchestration`](.agents/skills/orchestration/SKILL.md) |
| Dependencies, Dependabot, `uv run`, pre-commit, local CI | [`uv`](.agents/skills/uv/SKILL.md) |
| Ruff failures | [`ruff`](.agents/skills/ruff/SKILL.md) |
| Type annotations, ty failures | [`python-typing`](.agents/skills/python-typing/SKILL.md) |
| Python tests: fixtures, mocks, design | [`python-testing-patterns`](.agents/skills/python-testing-patterns/SKILL.md) |
| Coverage gaps | [`pytest-coverage`](.agents/skills/pytest-coverage/SKILL.md) |
| End-to-end tests of the console script | [`cli-e2e-testing`](.agents/skills/cli-e2e-testing/SKILL.md) |
| Change what a command prints or writes | [`golden`](.agents/skills/golden/SKILL.md) |
| MCP tools and resources | [`mcp-server`](.agents/skills/mcp-server/SKILL.md) |
| Documentation pages | [`docs-maintenance`](.agents/skills/docs-maintenance/SKILL.md) |
| Changelog entries, release notes | [`release-notes`](.agents/skills/release-notes/SKILL.md) |
| Cut a release or a candidate | [`release-management`](.agents/skills/release-management/SKILL.md) |
| GitHub Actions workflows | [`github-actions-templates`](.agents/skills/github-actions-templates/SKILL.md) |
| CodeQL alerts, security workflows | [`codeql`](.agents/skills/codeql/SKILL.md) |
| Build, lint and test any Rust crate | [`rust`](.agents/skills/rust/SKILL.md) |
| Write Rust in the engine; `Cargo.toml`, `Cargo.lock` | [`rust-engine`](.agents/skills/rust-engine/SKILL.md) |
| A `mutants` issue; how strong a change's tests are | [`mutants`](.agents/skills/mutants/SKILL.md) |
| Verus proofs, and whether a function needs one | [`verus`](.agents/skills/verus/SKILL.md) |
| Query parsers: lexer, grammar, `.ungram`, keywords | [`parser`](.agents/skills/parser/SKILL.md) |
| A new query language | [`add-language`](.agents/skills/add-language/SKILL.md) |
| Catalogs, HighlightSpec, conformance corpora, vendor parsers | [`catalogs`](.agents/skills/catalogs/SKILL.md) |
| The language server, `editors/` | [`lsp-host`](.agents/skills/lsp-host/SKILL.md) |
| WebAssembly, npm `packages/` | [`wasm-hosts`](.agents/skills/wasm-hosts/SKILL.md) |
| The engine crates' release notes | [`engine-release-notes`](.agents/skills/engine-release-notes/SKILL.md) |

## Ground rules

- **One concern per change**, one branch per change, cut from `origin/development`.
- **Every issue is on the milestone** of the release that ships it, from the moment it is filed
  ([`orchestration`](.agents/skills/orchestration/SKILL.md) section 9).
- **Every issue has a type, and its status moves with the work**
  ([`issues`](.agents/skills/issues/SKILL.md)).
- **An assigned issue is taken**, unless the user or your orchestrator gave it to you. Before the first
  edit, claim yours: assign it and comment with the owner (the same section).
- **Branches** are `<type>/<short-slug>`: `feat/sentinel-query-cache`.
- **Commits** are Conventional Commits: `feat`, `fix`, `refactor`, `docs`, `chore`, `test`, `ci`.
- **Pull requests** target `development`; a stacked one targets the branch below it.
- **Never** push to `development`, force-push a branch someone else works on, or rewrite history that
  is already on `origin`.

## Daily workflow

```bash
uv sync --group dev
uv run pre-commit install --install-hooks     # once per clone

git fetch origin
git switch -c feat/slug origin/development
# … edit files …
git add <paths>
git commit -m "feat(scope): …"
scripts/ci-local.sh --full
git push -u origin feat/slug                  # triggers pre-push hooks
gh pr create --base development --fill
```

Update a branch with `git fetch origin && git rebase origin/development`, or merge once others share
it.

## Parallel agents: worktrees and target pools

Agents that work at once each take a git worktree and a target pool of their own. A pool is a Cargo
target directory outside the worktree. It outlives the worktree, so the next one finds the
dependencies compiled. How sessions split work and merge is in
[`orchestration`](.agents/skills/orchestration/SKILL.md).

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

- **Two worktrees never use one pool at the same time.** Cargo judges a crate fresh by file times, not
  content, so it would silently run the other worktree's code. Whoever starts the agents gives each
  its `POOL`.
- **Touch the tracked files when a pool passes to another worktree**, with `touch -c` as above. Plain
  `touch` brings deleted files back empty.
- **`CARGO_TARGET_DIR` is absolute.** Cargo resolves a relative one against each command's directory.
- **Keep a pool's environment the same** (`RUSTFLAGS`, `CARGO_PROFILE_*`): a change rebuilds the
  workspace.
- sccache does not bridge pools: its key includes `CARGO_TARGET_DIR`.
- A warm pool is several GB. When done: `git worktree remove ../wt/slug`, and delete a pool nothing
  uses any more.

## Checks

| Loop | Command |
|------|---------|
| Rust, while editing | `cargo check -p <crate>`; `cargo nextest run --profile fast` (about 15 s warm; `-p <crate>` for one) |
| Rust, before a commit | `cargo fmt --all --check`, `cargo xtask verusfmt --check`, `cargo clippy --workspace --all-targets -- -D warnings`, `cargo xtask check-layers` |
| Rust, everything | `cargo nextest run --workspace --profile ci` and `cargo test --workspace --doc` |
| Python, while editing | `uv run pytest tests/<area> -q --no-cov` |
| Lint and types | `scripts/ci-local.sh --quick` |
| Before a push | `scripts/ci-local.sh --full` |

On a pull request CI runs only what the change affects, on Linux. One check is required, `PR gate`. A
push to a base branch runs everything on Linux. The nightly adds macOS, Windows, coverage, benchmarks,
fuzzing and mutation testing, and never gates. [`.github/AGENTS.md`](.github/AGENTS.md) has the rest.

## Code quality bar

- **One bar for the whole package.** ruff covers `src/opentide`, `tests` and `scripts`; ty covers
  `src/opentide`. Neither has an exclude list, and none may be added. Fix the code, or, where a tool
  is wrong, suppress the one site with a reason: `# noqa: RULE -- why`, `# ty: ignore[rule]  # why`.
- **Rust** passes rustfmt and `clippy -D warnings` under the lints of the root
  [`Cargo.toml`](Cargo.toml). Fix what a lint reports, or put `#[expect(lint, reason = "...")]` on the
  narrowest item. Growing the workspace's allow-list is a decision of its own. Crates depend only
  downward ([`xtask/layers.toml`](xtask/layers.toml)). Details: [`crates/AGENTS.md`](crates/AGENTS.md).
- **Typed.** New and touched Python functions are fully annotated and ty-clean.
- **Correctness over style.** [`review-checklist`](.agents/skills/review-checklist/SKILL.md) lists the
  defect classes that have shipped here. Check every diff against it.

## Platforms

Fourteen built-in platforms. Their one source of truth is the registry,
[`crates/opentide-schema/src/platforms.rs`](crates/opentide-schema/src/platforms.rs) (`PLATFORMS`): the
command line, the connectors and MCP read it, and `opentide info --json` prints it. Change a
capability there, never in a list of names.

| `--platform` | Product | Deploy | Compiled without a tenant (`validate`'s compile check, the dry run's payload) | Tenant check (`validate query --live`) | Offline engine (`validate`'s `queries` check, `validate query`) | `opentide query` | `opentide backtest` | Exclusions |
|---|---|:-:|:-:|:-:|---|---|---|---|
| `sentinel` | Microsoft Sentinel | ✅ | ✅ | ✅ | KQL | KQL | available (replayed) | available (inline) |
| `microsoft_defender` | Microsoft Defender | ✅ | — | ✅ | KQL | KQL | available (replayed) | available (inline) |
| `splunk` | Splunk Enterprise Security | ✅ | — | ✅ | SPL | SPL | available (replayed) | available (inline) |
| `sentinel_one` | SentinelOne | ✅ | — | ✅ | S1QL 2.0 (`.s1ql`) | PowerQuery | available (estimated) | available (inline) |
| `crowdstrike` | CrowdStrike Falcon | ✅ | — | `supported: false` | CQL | CQL | available (replayed) | available (inline) |
| `harfanglab` | HarfangLab | ✅ | — | ✅ | YARA (HarfangLab profile; `.yar`, `.yara`), Sigma (HarfangLab dialect; `.sigma`, `.yml`, `.yaml`) | telemetry search | no | available (inline) |
| `carbon_black_cloud` | Carbon Black Cloud | ✅ | — | ✅ | Lucene (Carbon Black dialect) | Lucene | available (estimated) | available (inline) |
| `elastic` | Elastic Security | ✅ | ✅ | ✅ | ES\|QL, EQL, Kibana KQL, Lucene | ES\|QL, EQL, Kibana KQL, Lucene | available (native) | available (inline) |
| `sysdig` | Sysdig Secure | ✅ | ✅ | `supported: false` | Falco | — | no | available (native) |
| `bitdefender` | Bitdefender GravityZone | ✅ | ✅ | `supported: false` | YARA (Bitdefender profile; `.yar`, `.yara`) | — | no | no |
| `graylog` | Graylog | ✅ | ✅ | ✅ | Lucene (Graylog dialect) | Lucene | available (replayed) | available (inline) |
| `exabeam` | Exabeam New-Scale SIEM | ✅ | ✅ | ✅ | Exabeam Query Language (`.exabeam`) | Exabeam Query Language | available (replayed) | available (inline) |
| `google_secops` | Google Security Operations | ✅ | ✅ | ✅ | YARA-L 2.0 (`.yaral`, `.yl2`) | YARA-L 2.0 | available (native) | available (inline) |
| `datadog` | Datadog Cloud SIEM | ✅ | ✅ | ✅ | Datadog search syntax (`.datadog`) | Datadog search syntax (Logs Search) | available (estimated) | available (inline) |

All 14 deploy; 11 have a tenant check, 14 an offline engine, 12 `opentide query`, 11 `opentide backtest` (0 pending). 13 compile exclusions (0 pending, 1 takes none).
A check a platform does not have is `supported: false`, never a fake pass. HarfangLab's tenant check takes
its Sigma rules; a YARA rule is left out and said so.

- **Exclusions** is the registry's `exclusions`: an entry that applies on a platform that does not compile
  them (pending or none) is `exclusion_unsupported`, never dropped. HarfangLab's mode is its Sigma rules'
  (YARA rules take none), Elastic's every rule's but `machine_learning`.

- Every platform's block is also checked by its model: `opentide validate`'s `schema` check, and the
  language server in the editor.
- To change this table, change the registry, the user docs (`docs/cli/validate-query.md`,
  `docs/usage/concepts/platforms.md`, `docs/cli/new.md`, `docs/cli/query.md`, `docs/cli/setup.md`,
  the platform's own page in `docs/usage/platforms/`) and opentidehq/skills ("Definition of done", item 5).
  `xtask/tests/platform_docs.rs` fails when this table, its counts or those pages disagree with the
  registry.

## Definition of done

1. **Tested.** Each fix has a regression test that fails without it. Each feature has tests at the
   level it is used: unit, command line, MCP. Every line you add is run by a test, or says beside it why
   it cannot run ([the coverage rule](docs/internal/test-strength.md#coverage)). Unit and end-to-end tests hold behaviour. Snapshots hold
   the `--json` contract, the files a command writes, exit codes and a small rendering set
   ([`tests/golden/README.md`](tests/golden/README.md)); a new snapshot case runs in json mode. Write
   tests that kill mutants ([`mutants`](.agents/skills/mutants/SKILL.md) section 6). A pull request
   runs no mutation testing and no fuzzing: both run every night. `scripts/mutants-check.sh`
   runs a change's mutants by hand, optional.
2. **`scripts/ci-local.sh --full` passes.**
3. **Said.** A change users see adds a changelog fragment, `changelog.d/<issue>-<slug>.<category>.md`
   (the engine's in `crates/changelog.d/`), written to
   [`release-notes`](.agents/skills/release-notes/SKILL.md). Never edit `CHANGELOG.md`: a release folds
   the fragments into it. A change to the command line, MCP or an SDK also updates `docs/`
   ([`docs-maintenance`](.agents/skills/docs-maintenance/SKILL.md)).
4. **Mechanical refactors are proven** to keep behaviour:
   `uv run python scripts/ast_equivalence.py <base-rev>`.
5. **Skills in step.** These need a companion pull request on
   [opentidehq/skills](https://github.com/opentidehq/skills), linked from yours: a platform added or
   removed; its capabilities, rule types or query languages changed; a command, flag or MCP name that
   skills use renamed ([review-checklist](.agents/skills/review-checklist/SKILL.md) item 7).
6. **Specification first.** A platform added, or its block or query language changed, starts in
   [opentidehq/specifications](https://github.com/opentidehq/specifications):
   `specs/platforms/<id>-1.0.md` (and `specs/languages/` for a new language), the fixtures and the
   request goldens. They merge before the platform ships
   ([review-checklist](.agents/skills/review-checklist/SKILL.md) item 8). `cargo xtask spec-fields`
   fails while a platform has no spec there. A new platform, or a new major revision of its block,
   also takes an RFC. A correction never does, even a breaking one: it is a spec update
   ([the test](https://github.com/opentidehq/specifications/blob/main/GOVERNANCE.md#when-a-change-needs-an-rfc)).
7. **Pull-request staging creates, adopts by marker and retires**
   ([#4229](https://github.com/opentidehq/opentide/issues/4229)). For a platform added, or its deploy
   changed:
   - It deploys to a staging tenant from a pull request (create, update, disable, delete) as from the
     production job, with no `deployment_state_unpersisted`.
   - Where the vendor assigns the rule id, deploy writes the opentide marker into what it sends, finds
     an earlier run's rule by it (`adopts_by_marker` in the registry), and records the id in the pull
     request's inflight record (`.opentide/inflight/deployment/`).
   - Every platform deletes its staging copy when the change closes unmerged (`opentide deploy
     retire-staging`, `Deployer::retires_staged()`), as its spec's "Pull-request staging" section says.
   - No doc tells users to give a platform no staging tenant, or to deploy it to production only.

   `xtask/tests/platform_docs.rs` holds this for every platform of the registry. It has no exceptions;
   one would name its issue there.

## Docs

User docs are in [`docs/`](docs/), in four tabs: Usage, CLI, MCP, SDK. How to write them:
[`docs/README.md`](docs/README.md) and
[`docs-maintenance`](.agents/skills/docs-maintenance/SKILL.md). The engine's design notes are in
[`docs/engine/`](docs/engine/), outside the site. What each part is tested by:
[`docs/internal/test-plan.md`](docs/internal/test-plan.md).
