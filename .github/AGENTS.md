# .github — Agent Guide: CI, CodeQL, releases, Dependabot

What runs on a pull request and a push, and how to reproduce it locally. The root
[`AGENTS.md`](../AGENTS.md) is the map; the [steward](../.agents/skills/steward/SKILL.md) skill
drives a PR to green and [github-actions-templates](../.agents/skills/github-actions-templates/SKILL.md)
covers editing workflows.

## CI: one workflow per cadence

The maintainer's rules (2026-11-14): fast and efficient; a pull request checks integration and
correctness **of what it changed**, not everything; a push to a base branch checks everything; a
deeper nightly never gates; a release pull request also proves the packages on every OS. No
workflow compares with the frozen Python CLI byte for byte (below). `tests/test_ci/` holds every
rule here.

Each cadence is a workflow of its own (2026-12), so each run's graph shows only its own jobs:

| Workflow | Runs on | Holds |
|----------|---------|-------|
| [`ci.yml`](workflows/ci.yml) (**CI**) | a pull request, the merge queue, a push to a base branch, Run workflow | the PR gate and the full tier: `changes`, the Linux jobs, `PR gate`. It calls no other workflow |
| [`release-check.yml`](workflows/release-check.yml) (**Release check**) | a release pull request, Run workflow, and nightly.yml's call | every package on every target ([`release-pipeline.yml`](workflows/release-pipeline.yml)), Python 3.11-3.15 and the full E2E set |
| [`nightly.yml`](workflows/nightly.yml) (**Nightly**) | `schedule`, Run workflow | the nightly set, the release check, and the one `report` |
| [`publish.yml`](workflows/publish.yml) | Run workflow | the release train (below) |

A called workflow's jobs are drawn in the caller's graph on every run, skipped or not: when
ci.yml called the nightly and the release pipeline, every pull request's graph carried their
seventy-odd jobs, waiting or skipped. `tests/test_ci/test_workflows.py` holds that ci.yml calls
none.

**Concurrency** (`tests/test_ci/test_workflows.py`): a pull request's new push cancels its stale
run; every other run (a push to a base branch, Run workflow) is in a group of its
own, `${{ github.run_id }}`, so no run cancels it and every merge to a base branch gets a complete
run. Every workflow with a push trigger and a concurrency group (`ci.yml`, `codeql.yml`) uses the
same two lines:

```yaml
group: <name>-${{ github.event_name }}-${{ github.event_name == 'pull_request' && github.ref || github.run_id }}
cancel-in-progress: ${{ github.event_name == 'pull_request' }}
```

A group shared by two pushes would not do, even without `cancel-in-progress`: GitHub keeps one
pending run per group and cancels the older one when a newer one queues.

A push's run is named after its commit's first line, `CI on <branch>: Merge pull request #N ...`,
so a failure on a base branch names the pull request that brought it.

### What runs where

`changes` decides the tier and what the run checks
([`scripts/ci/changes.py`](../scripts/ci/changes.py), `tests/test_ci/test_changes.py`):

| Tier | Trigger | What runs |
|------|---------|-----------|
| **PR gate** | `pull_request` into `development`, `train/*`, or the branch below a stacked pull request; `merge_group` (the merge queue, once enabled: below) | Linux only; only the jobs the change needs (below). Budget: 10 minutes; jobs that cannot fit report beside it (`fuzz-pr-select`, `fuzz-pr`, `throughput`) |
| **Full** | `push` to `main`, `development`, `train/*`; Run workflow on ci.yml | The gate's jobs with every path filter on, Linux only. Target: 10 min |
| **Release** | A pull request into `development` from `release/*`, or labelled `release`: ci.yml with every path filter on, and **release-check.yml**; Run workflow on release-check.yml | Every package on every target, an install smoke test of each on its OS, the antivirus gate, the publish dry run; Python 3.11-3.15 and the full E2E set. The only pull requests that run macOS and Windows. Not in `PR gate` (below) |
| **Nightly** | **nightly.yml**: `schedule` (on `development`'s copy); Run workflow on nightly.yml | The nightly set and the release check (below). Never gates; a failure on `development` opens or updates one issue labelled `nightly-failure` (a Run workflow from another branch reports in its summary only), and a pass on `development` closes it |

**What a pull request's change affects.** The files it changes (`git diff base...head`) map to
areas, first match wins; a file in a workspace crate marks that crate, and the **affected crates**
are the marked ones and every crate that depends on them, by any kind of dependency (`cargo
metadata --no-deps`). A change to `Cargo.lock`, `Cargo.toml`, `rust-toolchain.toml`, `.cargo/`,
`.config/`, `clippy.toml`, `rustfmt.toml`, a workflow, `.github/actionlint.yaml` or
`scripts/ci/` marks everything, and so does a path no rule knows (the filter fails open, never
closed). Then:

- the Rust jobs (`engine-lint`, `engine-lint-variants`, `rust-tests`) run when a crate is affected, and test only
  the affected crates;
- the Python job (`python`: the opentide wheel built by `native`, then one pytest run of the
  package and the E2E suite) runs when the Python surface changes (`src/opentide/`,
  `pyproject.toml`, `uv.lock`, `tests/`, but not `tests/test_ci` nor the docs tests that need no
  wheel) **and when a change can alter the binary**. The PyPI package is the command line
  (`opentide` compiled into `opentide._native`), and this job's console-script, MCP and LSP E2E
  tests are what prove the shipped package works (owner's decision, #1715). So a change to
  `crates/opentide-cli/`, `bindings/python/` or any crate they depend on (the forward closure,
  `shipped_crates` in `scripts/ci/changes.py`: the engine, schema, compile, connectors, language
  server and facade crates), or to `data/` or `highlights/`, runs it. Not a crate the command line
  does not depend on (`opentide-wasm`, `opentide-node`, `xtask`), not Markdown, `tests/`,
  `benches/` or `examples/` inside a crate, and not docs-only or CI-only changes. It reuses the
  wheel `native` builds (`native` runs whenever `python` does), so it never compiles. Every push
  runs it; release-check.yml (a release pull request and the nightly) runs Python 3.11 to 3.15 and
  the `full_set` E2E tests;
- `lint`'s steps run on their own inputs: ruff and ty when a Python file
  changes; actionlint and `tests/test_ci` when a workflow, `scripts/ci/` or those tests change;
  the skills' validation; the engine's invariant scripts when a crate changes. `docs` validates
  the pages and runs the docs tests that need no wheel;
- each specialised job runs only when its own paths change: `node` (`bindings/node/`), `wasm`
  (`crates/opentide-wasm/`, the WASI shims: `crates/*wasi*`, `vendor/`, `packages/`,
  `build-wasm.sh`; the parser layer, where a C dependency and a parse's stack show only in
  WebAssembly: `crates/opentide-parse/`, the eleven query-language crates (`PARSER_CRATES` in
  `scripts/ci/changes.py`), `highlights/`; its native TypeScript-client tests only when
  `packages/` or `crates/opentide-wasm/` changes, `ts_packages`), `textmate` (`highlights/`,
  `editors/`),
  `gitlab-ci-lint` (opentide-cli's CI renderer and `setup` commands, the linters' installer, its
  test), `facade` (`crates/opentide/` and the sources, `Cargo.toml` and `build.rs` of the crates it re-exports from: the public API), `deny` (`Cargo.lock`, `deny.toml`, a
  manifest, `vendor/`, `publishing/`), `docs` (`docs/`, the root guides), `website` (`docs/`, `crates/*/Cargo.toml`),
  `throughput` (any crate opentide-analysis or opentide-compile is built from, their benches,
  `tests/bench/instructions.toml`, `xtask throughput`),
  `verify` (a file of a crate `xtask/verus.toml` lists or of a workspace crate it depends on, the
  pin, `xtask/verus/`, `tests/bench/verus.toml`, `scripts/verus-install.sh`),
  `fuzz` (`crates/opentide-fuzz-engine/`, `xtask/src/fuzz/`, `rust-toolchain.toml`: the fuzzing engine and what builds it),
  `licence` (`NOTICE` and `LICENSE`, which `release.py vendor` copies into every crate's package: `engine-lint` runs its licence scan alone, none of its lints);
- a docs-only pull request runs `docs` and `website` alone; a skills-only one, `lint`'s skills step alone.

The push to the base branch runs everything, so what a pull request's filter leaves out is still
checked before the next pull request builds on it.

**The PR gate's jobs** (the full tier runs all of them):

| Job | What it checks |
|-----|----------------|
| `changes` | The plan: the tier, the affected crates, `rust-tests`' jobs (`shards`, a JSON list: each shard's crates, what it compiles, `-p` per crate of the shard and per anchor with the facade's and opentide-schema's test features, and the tests it runs, a nextest filterset of its crates; a push is one shard, `--workspace`) and their nextest profile (`profile`: `pr` on a pull request, `ci` on a push), the areas. Seconds: the runner's stable cargo reads the manifests |
| `lint` | ruff, ty over `src/opentide` on the checked-in stubs of `_native` (`src/opentide/_native/*.pyi`: nothing compiles), actionlint 1.7.7 with shellcheck (`.github/actionlint.yaml`), `uv build --sdist` and `twine check`, the engine's invariant scripts (`check-io-free.sh`, `check-names.sh`, `validate-skills.sh`), the engine release script's tests and the CI contracts (`tests/test_ci`). About a minute |
| `engine-lint` | rustfmt, clippy `-D warnings` and `cargo doc --no-deps` with `RUSTDOCFLAGS=-D warnings`, **workspace-wide** whatever changed (a warm cache re-checks only what changed); then the **licence scan** (`scripts/engine/license-scan.sh`, #2343; the only step a change to `NOTICE` or `LICENSE` runs, #2350): `release.py vendor`, `cargo package --no-verify` of the publishable crates (it packs and compiles nothing), the scan of the packages (`opentide-cli`'s as a product) and of the unpublished members' sources, as `release-pipeline.yml`'s `crate-packages` job runs it, so a forbidden oracle name fails the pull request that adds it, not the next release |
| `engine-lint-variants` | Beside `engine-lint`, sccache family `engine-variants`: opentide-cli's clippy and its `no_terminal_prompts` test without the `terminal` feature. One job with `engine-lint` until 2026-11 (10 to 13.5 min, the gate's longest), and with `engine-lint-wasm` until 2026-12 (median 7.9 min, p90 12.2) |
| `engine-lint-wasm` | Beside `engine-lint-variants`, sccache family `engine-wasm`: clippy on the WebAssembly targets (`build-wasm.sh clippy`) when `wasm` runs (alone when only `wasm` is on, e.g. a `build-wasm.sh`-only change); when opentide-schema or the binding is affected, clippy on opentide-schema for `wasm32-unknown-unknown` (UC-1.1), and on the binding with its `stubs` feature (opentide-schema carries no PyO3, ADR 0018) |
| `engine-lint-cross` | Beside `build` (it waits for `changes` alone), no compiler cache (sccache cannot wrap the C stand-ins), when Rust changes: `scripts/ci/cross-check.sh`, clippy `-D warnings` over every target of the workspace for `x86_64-pc-windows-msvc` and `aarch64-apple-darwin` from Linux, the nightly's Engine-test OSes. Nothing links or runs: the C build scripts (ring) get stand-in compiler, assembler and archiver that write empty files. Catches what compiles on Linux only (dead code behind a `cfg`, a harness-less test with no `main`), which the nightly found a day late four nights running (#3296). About 2 to 4 minutes |
| `native` | From the commit `python` checks out (a pull request's head, for its coverage), opentide's wheel as a release builds it (`maturin build --locked --profile dev --compatibility linux`: a `linux` tag, installed on this runner image only), linked with mold, its own sccache family, uploaded for the Python jobs: when the Python job or GitLab CI lint's inputs change, and every push. A job of its own so that the Python jobs start after it, not after the tests (#1141: a push's `python` waited 8.4 min for the build). |
| `stubs` | `cargo xtask stubs --check` on Python 3.11 (the abi3 floor): the committed `src/opentide/_native/models.pyi` and `sdk.pyi`, which `lint`'s ty reads, against the extension built with PyO3's introspection (UC-1.9, UC-5.2b). When the binding, opentide-schema, the facade, the stubs or `xtask stubs` change (`stubs`) and on every push. Its own job and sccache family `stubs`: inside `native` it held the Python jobs back 8 minutes (#1141) |
| `wiring` | `cargo nextest run -p xtask --test language_wiring --test platform_docs`: every query language in every table it must be in (the add-language skill; `cargo xtask check-languages`' check, #2237), and the platform tables and lists of `AGENTS.md`, `docs/cli/new.md`, `docs/cli/query.md`, `docs/cli/setup.md`, `docs/cli/validate.md`, `docs/usage/installation.md` and `docs/usage/concepts/platforms.md` as the registry has them. When a file outside a crate that the test reads changes (`wiring` in `scripts/ci/changes.py`: the WASM smoke samples, `check-io-free.sh`, the npm client, `xtask/fuzz.toml`, the editors, the Python stub, the budgets, the corpora, the oracles README, the generated highlights, `docs/engine/LANGUAGE.md` and `THROUGHPUT.md`, and the seven pages above) and on every push; a crate's change runs it in `rust-tests`. Sccache family `wiring` |
| `rust-tests` (`Rust tests (<k>/<n>)`) | **The Rust tests, in shards** (with `native`, the only gate jobs that compile the workspace): on a pull request, up to six jobs side by side (`SHARDS` in `changes.py`), each building and testing its share of the affected crates; on a push, one job for the whole workspace, which saves the `build` compiler cache the shards restore. `changes.py` packs the affected crates by their weight in [`scripts/ci/shard-weights.json`](../scripts/ci/shard-weights.json) (the minutes a crate's test targets take to compile on four cores and its tests on eight threads, from a push's JUnit report and cargo timings: `python scripts/ci/shard_weights.py <junit.xml> <cargo-timing.html>` regenerates it; a crate it does not name weighs half a minute), heaviest first into the lightest shard, about a minute of work a shard at least, `opentide-cli` and xtask in one (xtask writes the CLI snapshots' generated workspaces). Until 2026-12 one job built and tested them all: a pull request's gate took a median 24 min (p90 36) from 2026-12-09, `build` the last job in 398 of 514 runs; the replay of that week gives six shards about 6.5 min for the whole workspace with a warm cache. A pull request runs nextest's **`pr` profile** (`.config/nextest.toml`): `ci` without the 46 tests of 30 s or more (0.5% of the tests, 43% of the test time; the CLI snapshots' generated cases stay, they caught three of the five failures those tests caught in that week), which a push and the nightly run. Each shard builds its crates' tests, the binaries their tests run, xtask and the language server where its crates include them, linked with mold; the shard with xtask then runs `xtask check-layers`, `xtask check-toml-values`, `xtask check-languages`, `xtask cassettes check`, `xtask codegen --check`, `opentide-lsp generate-highlights --check`; then the tests, `cargo nextest run --profile <pr|ci> -E <filter>`, where they were built, on eight threads (`NEXTEST_TEST_THREADS`: many wait on the processes they start); and the doctests (nextest runs none); then `xtask vocab sync --check` and `xtask spec-fields` against `opentidehq/specifications`' `main` when their inputs change (`changes`' `vocab` and `fields` outputs; on every push), after the tests, so that a drift there does not hide their results. Every path filter is `changes.py`'s (`CHECKS`, tested in `test_changes.py`): no job diffs the tree itself. Fails when a test leaves a file in the checkout (#931). On a pull request each shard also builds the **anchors** (`opentide-connectors`, `opentide-workspace`, `ANCHORS` in `changes.py`), whose tests run only when affected: their dev-dependencies turn on third-party features (tokio's `test-util`, getrandom's `std`) that the push's `--workspace` build resolves with, so every unit a pull request builds is one the push's cache holds (without them a leaf change missed it for every crate above tokio and getrandom). Its `RUSTC_WRAPPER` is [`scripts/ci/rustc-wrapper/sccache`](../scripts/ci/rustc-wrapper/sccache), sccache without `CARGO_PRIMARY_PACKAGE`: sccache keys a compile on every `CARGO_*` variable, and cargo sets that one only for the packages a command names, so a pull request missed the cache for every unaffected crate it compiled (opentide-schema, 48 s). Named `sccache`, so that the cc crate sends the build scripts' C compiles through it too; Python, not `sh`: a shell drops the variables whose names are no identifiers (`CARGO_BIN_EXE_opentide-lsp`). No test archive and no test partitions: shipping the archive (1.5 GB, 18 s to pack, 15-33 s to download and 41 s to extract per partition) cost more than the partitions saved (#1141). Measured again in 2026-12, the whole workspace's archive is 4.1 GB (492 binaries, 55 s to pack), about 5 to 6 minutes per partition with the transfer and the extraction. Replayed on a week of pull requests, four partitions saved under a minute of the gate's median and slowed every partial run. Shards by crate need no archive: each compiles only its own crates' test targets (60% of a warm build), and the anchors' (about half a minute). `--timings`: the `cargo-timings` artifact shows where the build went |
| `python` | Python is the packaging layer: **one** job, one pytest run (`-n 4`) of the package's surface (the SDK, the models, the plugin API, the console script) and the E2E suite (CLI, MCP and LSP over stdio), Python **3.14** with the coverage gate, on `native`'s wheel (`uv sync --no-install-project`, then `uv pip install` of the wheel, its `_native` module copied into `src/opentide/` for the tests, which import from `src/`; `UV_NO_SYNC=1`: nothing compiles). No shards; the tests marked `full_set` run nightly; `tests/test_ci` runs in `lint` |
| `gitlab-ci-lint` | The pipeline `opentide setup ci gitlab` renders, linted (glint, gitlab-ci-verify), installed by `scripts/install-gitlab-ci-linters.sh` at pinned SHA-256s. Not vendored (gitlab-ci-verify is GPL-3.0, both are tens of MB): without network, `.cache/gitlab-ci-linters` or `OPENTIDE_GITLAB_CI_LINTERS_MIRROR` (a URL or `file:///folder` of the release files) supplies them, and `ci-local.sh --full` skips the lint with a notice when neither does. A checksum mismatch always fails (#2301) |
| `docs` | `scripts/validate-docs.sh` (the site builds in opentidehq/website) and the docs tests that need no wheel (`tests/test_docs` but `test_docs_commands_golden.py` and `test_sdk_snippets.py`, the Python job's) |
| `website` | **The website sync guard**: opentidehq/website's `main` with this run's whole tree at `vendor/opentide` (a git checkout, whose `HEAD` the site stamps; not sparse: the site reads `docs/` and every `crates/*/Cargo.toml`, the crates a release publishes, and a docs-only checkout let 1.2.0's crate changes pass this guard and stop the site's sync for a week; this tree, not the branch the website's `.gitmodules` names, so the check holds on any branch) and opentidehq/specifications' `main` at `vendor/specifications`; then the site's `pnpm install --frozen-lockfile` (pnpm by `pnpm/action-setup` from the website's `packageManager`, its store cached by `setup-node` on the website's lockfile) and **`pnpm check:upstream`**, the one command the site's hourly "Sync docs and deploy" uses to decide whether it takes a tree. The checks it runs are listed in the website's `AGENTS.md` ("Upstream checks") and nowhere here: the job follows when the website changes them, and `tests/test_ci` holds that it lists none. A tree the site would hold back fails the pull request instead of stopping the site's sync. When `docs/` or a crate's `Cargo.toml` changes (`website` in `changes.py`'s `CHECKS`) and on every push. Run it locally: check out the website, put this checkout (a git checkout, the whole tree) at `vendor/opentide` and the specifications at `vendor/specifications`, then `pnpm install` and `pnpm check:upstream` (`--report <file.json>` names the check that failed). opentidehq/specifications has the same guard (`website-sync.yml`) |
| `facade-docs`, `facade-features`, `facade-tests`, `facade-semver`, `facade-reexports` | The `opentide` facade when its public API changes (`facade`), as five parallel jobs on the `full-set-Linux` compiler cache (one job ran them back to back for 20+ minutes): `cargo doc` with every feature as docs.rs builds it; the `cli` and `queries` features on their own; the default features' doctests and the build without the query engines; `cargo semver-checks` (0.51.0) on the facade against the first parent; and, through `scripts/ci/facade_semver.py`, on what it re-exports from the crates that define it (#1911), and on an item that moved between them at its facade path (#1985). The two semver jobs build the base and the change at once, each rustdoc JSON once, and keep the baseline's rustdoc JSON in `actions/cache` (`facade-semver-rustdoc-…` and `facade-reexports-rustdoc-…`, keyed on the toolchain and the base commit): a push to a base branch saves its own commit's, a pull request restores its base's and builds only on a miss (cargo-semver-checks runs on the two documents, built with its own flags). **A deliberate break** (the `semver-breaking` label): a pull request carrying the label runs `facade-semver` and `facade-reexports` as a major release (`cargo semver-checks --release-type major`; `facade_semver.py --release-type major`). Both still run and build, and each prints a `::notice::` saying the label is in force, but a break of the public API no longer fails them. Without the label nothing is passed and nothing changes. A step reads the label (`SEMVER_BREAKING`, through `$GITHUB_ENV`): a pull request's own, from its event (`labeled` is a trigger, so adding it re-runs the gate); a push's, from the pull request that made the commit (`gh api repos/<repo>/commits/<sha>/pulls`, `pull-requests: read`), so the squash merge of a labelled pull request stays green on the base branch; `merge_group` reads none. The owner accepts such breaks while the facade has no external users (the 1.2.0 release); a breaking pull request also adds a `changelog.d/<issue>-<slug>.breaking.md` fragment. The gate needs each of the five |
| `node` | `@opentide/opentide` (`bindings/node`): the napi-rs addon for linux-x64-gnu, the generated `index.js` and `index.d.ts` against the committed ones, and `npm test`; it compiles its own addon, so it starts beside `rust-tests`. Node's parity with the Python and Rust SDKs, byte for byte, is the conformance suite's (nightly and release pull requests) |
| `wasm` | The browser module and the WASI language server (`build-wasm.sh browser wasi`: pure Rust, smoke-tested) and the npm packs, sccache family `wasm`. With `wasm-cli` and `ts-packages` beside it: one job built all of it one after another until 2026-12 (median 12.0 min, p90 17.4). The WebAssembly targets' clippy is `engine-lint-wasm`'s |
| `wasm-cli` | The WASI command line the VS Code extension runs (`build-wasm.sh cli`; wasi-sdk only for the command line's C, `ring`), its size held to the .vsix's 15 MiB, and `serve`, `mcp start` and `lsp start` through `@opentide/wasi-host` in that module. When `wasm` runs; sccache family `wasm-cli` |
| `ts-packages` | When `packages/` or the browser module change (`ts_packages`) and on every push: the native language server and command line (in `target/native`, built at the same time as the two modules) and the TypeScript client against the native, worker and WASI servers. Sccache family `ts-packages` |
| `throughput` | `cargo xtask throughput --check`: each language's parse and full analysis, counted with callgrind (valgrind from apt) on the bench profile in the bench binary's own instructions (within 3%) and its allocator calls (within 2), held to `tests/bench/instructions.toml` (#1571, ADR 0014, `docs/engine/THROUGHPUT.md`), and the tables beside them: the datasets' first use and a deploy plan's modifiers (#3401). When a crate the analysis or opentide-compile is built from is affected, or a bench, the budgets or the command change; every push. Uploads the callgrind profiles when it fails, and on a push to `development` the counts beside their budgets (`throughput-counts`, which the nightly's `throughput-drift` reads). Sccache family `throughput`. Counts the bench binary's own code (glibc and the loader left out). Pinned to `ubuntu-24.04`, the image its budgets are recorded on. **Beside `PR gate`, not in it** since 2026-12 (median 9.3 min, p90 12.8; 15.1 on the sharded layout's second run, every other job done by 8.9): it still fails visibly on the pull request |
| `textmate` | The TextMate grammars as VS Code reads them |
| `verify` | `cargo xtask verify`: the Verus proofs of the crates `xtask/verus.toml` lists (#2588, [`verus`](../.agents/skills/verus/SKILL.md), [`docs/internal/proofs.md`](../docs/internal/proofs.md)), with the Verus release it pins, installed from its prebuilt zip by `scripts/verus-install.sh` (checked against the pinned SHA-256) and kept by actions/cache under `verus-<release>-<sha256 prefix>`. It builds only the driver, the package `xtask-verus` (`cargo run -p xtask-verus`, #2716), never xtask and the workspace, and restores its target directory (the third-party crates compiled under Verus's Rust) from actions/cache under the pin and `Cargo.lock`, saved by a push with the workspace's own crates pruned (`scripts/ci/prune-proof-target.sh`, #2717). When a verified crate, a workspace crate below one, the pin, the command or the budgets change; every push. A pull request proves only the verified crates its change reaches (`verify_packages`, the `-p` list `changes.py` writes, in one `cargo verus focus` run that compiles their dependencies without proving them again); a change to the pin, the command or the budgets, and a push, prove every one, and the pin check runs every time. Each crate's proving time is printed, slowest first, and held to `tests/bench/verus.toml` (#2718): past twice its budget plus 30 s, the job fails |
| `fuzz-smoke` | `cargo xtask fuzz smoke` ([ADR 0020](../docs/internal/adr/0020-fuzzing-engine.md), #2761): builds `crates/opentide-fuzz-engine` with SanitizerCoverage on the `opentide_*` crates (xtask is `RUSTC_WORKSPACE_WRAPPER`, or, under sccache, the outer `RUSTC_WRAPPER` that runs sccache itself: sccache cannot cache a call through cargo's workspace wrapper), then solves the built-in `magic` target from a fixed seed within 60 s and runs `kql` for 30 s without a crash. On every push and Run workflow, not on a pull request since 2026-12 (median 9.5 min, p90 14.3, past the gate's ten minutes; `engine-fuzz.yml` builds and runs the same engine every night), so a change to the engine, `xtask/src/fuzz/` or `rust-toolchain.toml` (the hooks and the wrapper's flags are rustc's interface) is caught on its merge. sccache family `fuzz-smoke` |
| `fuzz-pr-select`, `fuzz-pr` | The PR tier of the fuzzing (#2766, [ADR 0020](../docs/internal/adr/0020-fuzzing-engine.md); **beside `PR gate`, not in it** since 2026-12, as each shard builds the engine for 6.6 of its 9.8 minutes (p90 11.9), past the gate's ten minutes; it still reports on the pull request: every pull request, and Run workflow with `fuzz-base`, a revision to diff against; a push, the merge queue and the nightly skip both jobs (a skipped need passes the gate), and `fuzz-pr` itself is skipped when the change reaches no fuzzed code. Measured (#2978): a shard takes 7.5-10 minutes (90th percentile 9.3) on a one-line change, 9.8-10.1 minutes end to end with the xtask cache warm; **a cold xtask cache takes 15-17 minutes once** (the selection job compiles xtask, 344-478 s, and saves it): `fuzz-smoke` saves the binary on every push to development, so the first pull request on a commit of development that has not finished its `fuzz-smoke` yet, or after a `Cargo.lock` or xtask change, is the one that pays; `cargo xtask fuzz select`, `xtask/src/fuzz/select.rs` with its unit tests; `scripts/ci/pr_fuzz.py` keeps `classify` and `corpus-run`, tests `tests/test_ci/test_pr_fuzz.py`). `select` maps the diff to crates and the crates to the targets that exercise them (a target is selected when the nightly's reach map of it, `fuzz-reach`'s `reach-by-target/<target>.json` (#2889), holds a changed line of the diff, `git diff -U0` against the base; `xtask/fuzz.toml`'s `crates` are the fallback for a new file, a line no map holds, a target with no map and data, and a target with a map reaches the crates its map names, not what the dispatcher rule leaves; ties are rotated by the head, #2975): docs, tests and workflows select nothing; the harness (`crates/opentide-fuzz/src`, the engine, `xtask/src/fuzz`, `xtask/fuzz.toml`, `Cargo.lock`, the toolchain) or a crate or catalog directory no target or crate is known to read selects every target, for 30 seconds each, not held to the targeted run's time; `seeds/<t>` or `regressions/<t>` selects `t`; otherwise the targets whose maps hold the most changed lines first, then the ones that name a changed crate or depend on it. Budget: at most 8 targets, 8 runners, 2 cores x 2 min each, one target a runner (the rest are named in the summary and wait for the nightly); the engine is built with every crate instrumented, as the nightly's and `fuzz-smoke`'s are, so the restored compiler cache serves every crate the change does not touch (a narrowed list changed every other crate's flags and missed it), xtask's own binary is restored from the cache `fuzz-smoke` saves on development (the selection job saves it on a miss; the jobs run it, `OPENTIDE_XTASK` in the shard, instead of `cargo xtask`, which compiled it again for about 200 s a command), and each job's summary gives build and fuzz seconds apart. `fuzz-pr` builds the engine, runs the nightly's `shard` from the seeds, the regressions and the last night's `fuzz-corpus`, and `pr_fuzz.py classify` fails the job on a `panic` or `crash` that is not a `known.toml` class, not an open `area:fuzzing` issue's, and not one the base branch's own engine has: the nightly uploads its engine as `fuzz-engine` (7 days, the first shard), `fuzz-pr` downloads the newest of the base branch and `classify --baseline` replays each new crash's minimised input on it (`opentide-fuzz-engine probe`), reporting a crash it also has and failing on one it lacks, or on one it could not replay, or with no engine (#2976); a `timeout` or `out-of-memory` is a `::warning` and a line in the summary, never a failure here (the nightly files it); the input is the `fuzz-pr-triage-*` artifact; no corpus is kept or minimised (`"cmin": false` in the plan: `cmin` took 140-280 s after a short run), and nothing is committed. Read-only token, no secret: a fork runs the same and saves nothing. In `PR gate` from #2978 to 2026-12, on this evidence: the selection replayed on the last 20 merged pull requests (12 select all 44 targets, 3 select 7-8, 5 none), and five live runs with all 44 targets selected, the worst case, on development's head: every shard passed, no new crash and no false alarm (the table is on the issue). `cargo xtask fuzz select --dry-run --paths <path[:lines]>...` prints a selection without running anything |
| `deny` | `cargo deny check` against [`deny.toml`](../deny.toml) for the workspace and the `publishing/` placeholder crate ([`docs/internal/supply-chain.md`](../docs/internal/supply-chain.md)) |
| `gate` (**`PR gate`**) | The one required check (below). On a pull request it also checks the mutants counts line (two steps, no job of its own: a checkout of `scripts/ci/pr_mutants.py` alone, then the script, a second or two): a pull request that changes Rust the mutation testing mutates (under `crates/`, `xtask/`, `bindings/`, outside test files and generated code) gives, in its description, the counts of its author's `--in-diff` run, cargo-mutants' summary as it prints it (`cargo mutants --in-diff: 22 caught, 0 missed`, in any order, at least one mutant tested), misses each with `equivalent: <reason>`, or `not needed: <reason>` (a move, tests only). Tests `tests/test_ci/test_pr_mutants.py`; the [`mutants`](../.agents/skills/mutants/SKILL.md) skill, section 6. It mutates nothing (the nightly does). It reads the description and the files through the API (`pull-requests: read`), so after an edit **Re-run failed jobs** re-runs the gate alone and reads the new text; the merge queue's run skips it |

**The release check** ([`release-check.yml`](workflows/release-check.yml): a release pull
request, Run workflow, and the nightly's `packages` job): one job, `release`, which calls **the
one release pipeline**,
[`release-pipeline.yml`](workflows/release-pipeline.yml), the same workflow publish.yml's `build`
calls, on every OS, at `X.Y.Z.devN` / `X.Y.Z-dev.N`, kept 14 days
([`docs/internal/publishing.md`](../docs/internal/publishing.md#testing-a-build-without-publishing)).
Each stage exists once, in that file:

```text
plan ─┬─ native (12 legs) ────┐
      ├─ wasm ────────────────┼─ assemble ─┬─ smoke (6 platforms)
      └─ sources ─────────────┘            └─ av-scan, av-defender (release pull request, Run workflow and publish only)
            └─ smoke-sources (sdist, cargo install)
```

| Job | What it does |
|-----|--------------|
| `plan` | The commit (a 40-hex SHA), the versions and the tag |
| `native` (`Build (<platform>, <part>)`) | Two jobs per platform (Linux x64 and arm64, macOS arm64 and x64, Windows x64 and arm64) build everything it ships, grouped where the builds share their compilation and split where one job would lengthen the run (Linux and macOS: binaries + npm, and the wheel; Windows: npm, and the wheel; the measurements are in the workflow): the `opentide` and `opentide-lsp` binaries (Linux and macOS: no standalone Windows executable ships) with their size budgets, the npm addon (napi-rs) and the `cp311-abi3` wheel (maturin, manylinux_2_28 on Linux); Linux x64 also writes the highlights zip with the release `opentide-lsp` it built |
| `wasm` | Every WebAssembly build; the WASI command line run under wasmtime |
| `sources` | The sdist (`twine check`), THIRD-PARTY-LICENSES (cargo-about), the SBOMs (cargo-cyclonedx), the registry placeholders' publishes rehearsed with `--dry-run` (no token), then every crate built from its package and the licence scan |
| `assemble` | The GitHub Release's assets (the installer, SHA256SUMS, the asset set, the licence scan), the npm tarballs, the PyPI dist's shape |
| `smoke` | Each platform's wheel, binaries (installer) and npm packages (a throwaway local registry) installed on that platform ([`scripts/build/smoke_release.sh`](../scripts/build/smoke_release.sh)) |
| `smoke-sources` | `pip install` from the sdist and `cargo install opentide --features cli` from the crate packages, as soon as `sources` packed them |
| `av-scan`, `av-defender` | **The antivirus gate** (#1743), once over every artifact: marker strings, size budgets, PE imports and entropy, ClamAV and YARA (signature-base and protections-artifacts at pinned commits, a reviewed allow-list) on Linux, Microsoft Defender on `windows-latest`. In a release pull request, Run workflow on release-check.yml and publish.yml; not the nightly or any other pull request ([`docs/internal/publishing.md`](../docs/internal/publishing.md#the-antivirus-gate)) |

Nothing in it publishes, holds a token or restores a compiler cache: the release check builds as
a release does. It is **not a required check**: a required check that never starts blocks a merge,
and it runs on release pull requests only (a non-release pull request's run skips whole; a label
other than `release` neither runs nor cancels it). ci.yml's `PR gate` still runs every Linux job
on a release pull request, and publish.yml builds, smoke-tests and scans everything again before
it tags.

**Python 3.11 to 3.15 and the full E2E set** (release-check.yml's `python-matrix`): the suite
on each of 3.11, 3.12, 3.13 and 3.15 (3.14 is ci.yml's `python`), one after another, on the
pipeline's own Linux x64 abi3 wheel (`wheels-linux-x64`: nothing else builds one; a uv environment
each, each Python a log group, a failed one an error annotation naming it), then the `full_set` E2E
tests on 3.14. It runs whatever else in the pipeline failed, and skips with it.

**The nightly** ([`nightly.yml`](workflows/nightly.yml), its own `schedule`, `11 1 * * *` on
`development`'s copy; Run workflow on any branch). A push already ran ci.yml's every job on the
commit, so the nightly runs only what the pushes do not: `engine-test-os` (the workspace's tests on macOS and Windows, built there), `conformance`
(the cross-SDK suite on three OSes), `elastic-sweep`, `lsp-parity` (`cargo xtask lsp parity --corpus faults`: every fault kind
through `validate` and the language server, ~4 min of debug binary, so not in `rust-tests`), `lsp-differential`
(10,000 random edit sequences of `crates/opentide-lsp/tests/incremental_differential.rs`, ~30 min), `clients`
(informational), `coverage`
([`coverage.yml`](workflows/coverage.yml)), `benchmarks` ([`bench.yml`](workflows/bench.yml), the
budgeted Rust benchmarks and the language server's cold start, native and WASI, held to
`tests/bench/lsp-cold-start.toml`), `throughput-drift` (`scripts/ci/throughput_drift.py`: an instruction count that stayed more than 1% off its budget in each of the last three counted pushes to `development`, the creep the gate's 3% lets through, #2507; it needs `actions: read`), `oracle` ([`oracle.yml`](workflows/oracle.yml): the vendor-parser
oracles, with the Carbon Black Cloud tenant: its three secrets, passed by name) and `fuzz`
([`engine-fuzz.yml`](workflows/engine-fuzz.yml): every target on the Rust engine by class, the nightly's one
fuzz pass: `plan`, a `fuzz` job per shard, `merge` for the corpus, `throughput` (inputs a second per target against its class's `floor_inputs` in `xtask/fuzz.toml`, #2890: a step-summary table and a warning per slow target, never a failure) and `report`, which opens one issue per
new crash signature and alone holds `issues: write`; below), and the mutation testing of the night's new code (`mutants-plan`, `mutants`,
`mutants-report`, [`scripts/ci/nightly_mutants.py`](../scripts/ci/nightly_mutants.py),
[`docs/internal/test-strength.md`](../docs/internal/test-strength.md#every-night): cargo-mutants
on the Rust lines changed since the commit the last night tested, in up to 16 time-boxed shards,
the files of the mutants the box did not reach carried to the next night;
an issue labelled `mutants` per pull request with survivors no issue holds yet; survivors never
fail the nightly; `mutants-report` writes, `issues`), and `packages`, which calls release-check.yml without the antivirus gate,
with the two jobs that take its artifacts: `cli-windows-smoke`
(the console launcher and Ctrl-C on the `wheels-windows-x64` wheel `packages` built; nothing
compiles) and `engine-release-consumers` (the engine assets in vscode-extension), each
`!cancelled()` so an unrelated package failure does not skip it. So every artifact is
smoke-tested nightly (the pipeline's `smoke` runs the npm local-registry test on the real
tarballs). `report` waits for every job and opens or comments on the one open issue labelled
`nightly-failure` with the run's failing jobs, nested ones included (`Packages / Release pipeline
/ ...`). A nightly on `development` with no failed, timed-out or cancelled job closes that issue,
with a comment linking the run, when its title is still "Nightly CI failure" (an issue a person
retitled to track something else stays open); a Run workflow on another branch never closes it.

coverage.yml, bench.yml, oracle.yml and engine-fuzz.yml have
`workflow_call` and `workflow_dispatch` only, and release-check.yml no schedule: nightly.yml runs
them (nightly.yml → release-check.yml → release-pipeline.yml is the deepest, three levels). Each
job states its own permissions; `mutants-report`, `fuzz` and `report` alone hold `issues: write`.
The engine tests build with a push's features (`changes.py --features`). The schedule runs
`development`'s copy of the workflows: test a change to the nightly with Run workflow on
nightly.yml on its branch.

**No byte-for-byte comparison with the Python CLI** (the maintainer's decision, 2026-11-14): golden
compare and check, golden determinism, the corpora's diffs against the oracle, the MCP replay, the
payload, config, validate, lint, registry, schema and vocab diffs left every workflow, with
`golden.yml` and `golden-preview.yml`; the recordings, the replays and that tooling were then
deleted (#1139, #1142). The command line's behaviour is held by Rust-owned snapshots
([`tests/golden/README.md`](../tests/golden/README.md)); `cargo xtask corpus` runs by hand. The vendor-parser oracles (Kusto.Language,
Splunk, Elasticsearch, Lucene, Falco) are real products' parsers: they run nightly.

Every Rust job in `ci.yml` sets Rust up with one composite action,
[`actions/rust-setup`](actions/rust-setup/action.yml): the release `rust-toolchain.toml` pins
(`rustup toolchain install` with no name, never floating `stable`), then its `targets` with
`rustup target add` (that install drops `--target` and `--component` silently), its prebuilt
`tools` (taiki-e/install-action) and, given a `cache` family, the compiler cache restored (below). `changes` alone
uses the runner's stable cargo, for `cargo metadata --no-deps`. No job names another toolchain: the fuzzing engine builds on the pinned stable too. The npm addons are stricter
(`release-pipeline.yml`'s `native`): `scripts/build/install-rust.sh` installs the pinned release by name with
the minimal profile and names it in `RUSTUP_TOOLCHAIN`; the wheels' maturin-action installs
`rust-toolchain.toml`'s release (in the manylinux container on Linux) and sets it as the
directory's override, so rustup installs nothing mid-build either. Every job that runs cargo sets
`RUSTFLAGS=-Dwarnings` (the nightly fuzz build aside); the test jobs also set
`CARGO_PROFILE_DEV_DEBUG=line-tables-only` and `INSTA_UPDATE=no` (CI never writes a snapshot).

**Compiler caches** (#841, #1047): sccache (`RUSTC_WRAPPER`,
0.19.0) in `.sccache/`, kept by actions/cache under
`sccache-<family>-<hash of rust-toolchain.toml>-<ISO week>`, restored with the family and
toolchain as `restore-keys` (by `rust-setup`, whose step has the id `sccache`). A save's key ends
in the run (`-<ISO week>-<run id>-<attempt>`), so the restore never matches exactly: it takes this
week's newest copy, else the family's newest. Exactly one job saves each family, and a push saves
only when it restored no copy of this week, or when its Rust compiles hit the cache less than 60%
of the time over at least 100 misses (`sccache-save`'s `STALE_PERCENT` and `STALE_MISSES`). A
Cargo.lock change recompiles every crate above the one it bumped: after the lockfile refresh of
#3397 the `build` family's copy served 36% of a full build's Rust compiles (59% the day before),
and the tests' compile took 10 minutes instead of 5.5 for the rest of the week, until the next
weekly save. A save for every push would crowd the 10 GB GitHub keeps. The save is
[`actions/sccache-save`](actions/sccache-save/action.yml) (the statistics, then the save), called
with `if: ${{ !cancelled() }}` and the job's policy in `save`, `job.status == 'success'` first (a
composite cannot see whether the job's steps passed); `rust-tests` saves right after its build instead (a
plain step, so it runs only when the build passed): a push's tests take 24 minutes more, and a
failed test or specifications check kept the push after #3486 from refreshing a 36% copy; `rust-setup`'s `save` output is the base-branch
policy below. sccache is
content-addressed, so a copy a few days old still serves every crate that did not change; a key
on the sources or `Cargo.lock` saved every family on each merge and evicted what pull requests
restore. The families: `build` (the tests' build: a push's one job saves it, a pull request's first shard only when its base has none), `native` (the extension), `stubs` (the `stubs` job), `throughput` (the `throughput` job), `wiring` (the `wiring` job), `fuzz-smoke` (the `fuzz-smoke` job), `engine-check` (`engine-lint`), `engine-variants` (`engine-lint-variants`), `engine-wasm` (`engine-lint-wasm`), `wasm-cli` (the `wasm-cli` job) and `ts-packages` (the `ts-packages` job), saved
from a push to each base branch and from Run workflow (a pull request reads its base branch's
caches and `development`'s), and from a pull request only when it restored no copy of the family
at all (`cache-matched-key` empty: its base has none yet, after a new family or a toolchain bump),
so its next push is warm; `wasm` (the `wasm` job's wasm32 compiles) under the same rule; `facade-semver-Linux` and `facade-reexports-Linux` (the two jobs that build rustdoc JSON: `cargo rustdoc --all-features` builds each package's dependencies as metadata, 5 of the 9-11 minutes, and the jobs print the statistics so that a miss shows; `SCCACHE_BASEDIRS` names the change's and the baseline's directories); `full-set-Linux` (`conformance` saves it, by the nightly; `node`,
the other `facade-*` jobs and the nightly's Linux Rust jobs restore it). The release pipeline restores none: it
builds as a release does, and its critical path is macOS and Windows anyway. **Linux only**: macOS and Windows build cold (their
caches crowded the Linux families out of the 10 GB GitHub keeps). **A pull request saves no
cache** but that bootstrap copy. The only rust-caches left are coverage.yml's and
oracle.yml's own. uv's cache (setup-uv) is keyed on `uv.lock`.

**Coverage:** gate on Python **3.14** only (`COVERAGE_PYTHON`); the Code Quality upload is
best-effort, the HTML report an artifact.

**Budget:** the PR gate, first job start to last job end, under 5 minutes warm and 8 cold; the
full tier under 10; no gate job over about 3 minutes after the build. Split what grows past it,
narrow its filter, or move it to the nightly.

## Required checks

A pull request that deliberately breaks the facade's public API is labelled `semver-breaking`
(the facade jobs above then check against a major release and the gate no longer fails on the
break); without the label a break fails `PR gate`. `tests/test_ci/test_workflows.py` pins it.

Branch protection on `development` requires **one** check, the
`gate` job: it passes when `changes` succeeded and every job it needs succeeded or was skipped
(a job is skipped exactly when the change does not need it), and fails on any failure or
cancellation of a need (`if: ${{ !cancelled() }}`: a failed job must not skip it, since a skipped
required check passes; a run that concurrency cancelled cancels the gate too, rather than reporting
`failure` beside the live run's result). `tests/test_ci/test_workflows.py` fails when this list and the workflows differ. CodeQL is
path-scoped on pull requests, so it is not a required check: a path-filtered workflow does not
report when it does not run, and a required check that never starts blocks the merge. The release
check (release-check.yml) is not one either, for the same reason: it runs on release pull requests
only; whoever merges a release pull request reads it.

<!-- required-checks -->
```text
PR gate
```

Every check the earlier lists named (`Lint`, `Engine lint (fmt, clippy, doc, layers)`, `Engine
tests (ubuntu-latest)`, `Supply chain (cargo deny)`, `Test (3.14)`, `E2E (3.14, shard N/4)`,
`Analyze (python)`, `Analyze (actions)`, and before them `CI paths`, `Golden compare`, `Golden
check (python)`, the corpus and the macOS and Windows engine tests) must leave both rules in the
same change that adds `PR gate`, or every pull request waits on them.

To set it (a repository admin): **Settings → Rules → Rulesets → New ruleset → New branch
ruleset**; name it `development`, Enforcement status **Active**; **Target branches → Add target →
Include by pattern** `development`; tick **Require status checks to pass**, then **Add checks**
and add `PR gate` (it appears once it has run on a pull request; choose the GitHub Actions
source); **Create**. For another base, such as a `train/*`, the same with that pattern. With classic
branch protection: **Settings → Branches** → the rule → **Require status checks to pass before
merging** → add `PR gate`, remove the others → **Save changes**.

## The merge queue

`ci.yml` runs on `merge_group` (#2028), so a repository admin can switch the queue on without a
code change. GitHub then builds each queued pull request on top of the ones ahead of it and runs
`PR gate` on that commit, and merges them in order: a reviewed, green pull request never has to
be updated by hand. On a `merge_group` event `changes` diffs the group's commit from the base
branch's tip (everything the queue holds ahead of the pull request, and the pull request), takes
no labels, and runs the gate's tier; a release pull request runs its release check on the pull
request itself, before it is queued. No other workflow is a required check, so no other needs
the event (`tests/test_ci/test_workflows.py`).

To turn it on (a repository admin), on the `development` ruleset (Settings → Rules → Rulesets;
with classic branch protection, Settings → Branches → the rule):

1. Edit the ruleset, tick **Require merge queue**.
2. **Merge method**: **Squash and merge**, the one `development` uses (single-parent commits titled `… (#N)`).
3. **Build concurrency**: 1 to start (each group builds alone), more when the queue is long;
   **Minimum group size** 1 and **Maximum group size** 5, **Wait time to meet minimum size**
   5 minutes.
4. **Status check timeout**: 30 minutes, above the gate's 8 minutes cold. **Merge requirements**:
   GitHub's default (**Only merge non-failing pull requests**) is enough; **Require all queue
   entries to pass required checks** is stricter.
5. Leave **Require status checks to pass** as it is: `PR gate`, from GitHub Actions. The queue
   runs it on the `merge_group` event; the check on the pull request's own head still has to pass
   to enter the queue.
6. Save. A pull request is queued with **Merge when ready**; the queue removes it, with the failing
   check, when its group fails.

Until it is on, the steward's loop in the [`orchestration`](../.agents/skills/orchestration/SKILL.md)
skill applies unchanged. Turn it off by unticking **Require merge queue**; the `merge_group`
trigger stays harmless.

## The other workflows

- [`publish.yml`](workflows/publish.yml): the release train (below).
- [`release-pipeline.yml`](workflows/release-pipeline.yml): the one release pipeline (above), which
  release-check.yml and publish.yml's `build` call.
- [`release-check.yml`](workflows/release-check.yml): a release pull request's packages (above), on
  Run workflow too (`av-gate`, on by default), and called by the nightly.
- [`npm-dist-tags.yml`](workflows/npm-dist-tags.yml): after a final release, points npm's `next` at
  it on every package, with trusted publishing (no token; each package's `publish.yml` publisher
  needs **Allow npm dist-tag**, `docs/internal/publishing.md`). publish.yml calls it; Run workflow
  with a version runs it alone, which needs a publisher naming `npm-dist-tags.yml`.
- [`nightly.yml`](workflows/nightly.yml): the nightly (above), on its own schedule; Run workflow
  on a branch runs it there (its `report` files issues from `development` only).
- [`engine-fuzz.yml`](workflows/engine-fuzz.yml) fuzzes every target on the engine
  ([ADR 0020](../docs/internal/adr/0020-fuzzing-engine.md), "The nightly"), in the nightly
  (nightly.yml calls it) and on demand (`minutes`, `targets`), no schedule of its own and never on a
  pull request. Its `weekly` mode (`mode`, `week`, `history-minutes`; [`fuzz-weekly.yml`](workflows/fuzz-weekly.yml)
  is the Sunday schedule that calls it, because what ci.yml calls has none, and a Run workflow here
  takes `mode: weekly` too) plans the deep run of #2782 and times the bug history. `scripts/ci/nightly_fuzz.py` (tests: `tests/test_ci/test_nightly_fuzz.py`) holds the
  logic; `xtask/fuzz.toml` gives each target its class.
- [`engine-fuzz-weekly.yml`](workflows/engine-fuzz-weekly.yml) is what the week adds to the nightly's
  fuzzing (#2783), on a schedule (Sunday) and on demand (`per-crate`, `crates`, `per-target`,
  `replay-filter`), never on a pull request, and reads the nightly's `fuzz-corpus` artifact without
  committing anything. **The replay's mutation score**: `plan` samples each parser crate's mutants (30
  a crate, by the ISO week: 30 at about 180 s fill a shard's 100-minute box) and packs them into shards
  as the nightly's are; each `replay` shard first runs a canary mutant the replay must catch, then
  cargo-mutants over its sample (`--shuffle`), judged by `cargo nextest run -p opentide-fuzz --test replay` over the
  corpus (`--test-package`, with a baseline of its own: cargo-mutants' would run the mutated crate's
  tests); `replay-report` lists the survivors and, on development, files one issue per crate with new
  survivors (at most 3 a run; label `fuzz-mutants`, in the nightly's format and with its dedupe keys). **The differentials**: `differential` renders the week's new corpus entries
  (`fuzz-render`), compares `validate query --json` of the last release (pinned with its SHA-256 in
  `scripts/ci/last_release.toml`) and of the current build, and feeds the vendor oracles: `oracles`
  calls oracle.yml with its `feed` input, which runs only the oracles that read a feed (Kusto.Language,
  the Elastic and Lucene parsers, YARA-X, Falco) and reports, never fails on, a disagreement; each is a `::warning::` and `differential-report` files one
  issue per oracle and signature (label `fuzz-differential`, deduped by key, at most 3 a run). The signature is coarse (the language, the engine's verdict and codes, the
  reference's verdict; not the query's words), so two different bugs that share one are a single issue, and
  a closed one hides the later ones until its key changes. The two report jobs alone hold `issues: write`. A release
  moves the pin (release-management, step 5). `scripts/ci/weekly_fuzz.py` holds the logic (tests:
  `tests/test_ci/test_weekly_fuzz.py`); it reuses `nightly_mutants.py`'s shard packing, `mutants.out`
  reader, survivor keys and issue format.

  | Job | What | Permissions |
  |---|---|---|
  | `plan` | `nightly_fuzz.py plan`: packs the targets into shards of at most 75 minutes by class (`deep` 4 cores × 30 min, `structured` 4 × 20, `decoders` 2 × 10; the last two stop on a plateau), names the run of the newest `fuzz-corpus` artifact on the branch | `actions: read` |
  | `fuzz` (a matrix of shards, 8 at a time, a time box from the plan) | `cargo xtask fuzz run` from the carried corpus, `cmin`, `triage --json`; a crash is a finding, not a failure; uploads the shard's corpus and triage (the engine's build restores the `fuzz-smoke` sccache family) | `actions: read` |
  | `merge` | the next night's corpus: a target's from its shard, else the last night's; uploads `fuzz-corpus` (30 days). The grown corpus is never committed | `actions: read` |
  | `reach` | after `merge`: `nightly_fuzz.py reach` replays the merged corpus under cargo llvm-cov on one runner (`cargo xtask coverage fuzz`, #2763), gates each crate's reach with `coverage gate --fuzz` (the floors and the ratchet of `xtask/coverage.toml`'s `[fuzz]`, the last night's `reach.json` as `--previous`; none the first night: the floors alone), puts the gate's table and a per-target summary (files, lines, crates) in the step summary, and uploads `reach.json` and `reach-by-target/` as `fuzz-reach` (30 days, also when the gate fails). A fall fails the job. It runs the corpus's inputs, so it holds no write token | `actions: read` |
  | `report` | one issue per crash signature no open `area:fuzzing` issue holds (a hidden marker), labelled `area:fuzzing` and `bug`; files only on `development`, a Run workflow elsewhere prints what it would | `issues: write` |
  | `history` (weekly mode; a matrix of the bugs, one per `crates/opentide-fuzz/history/*.patch`, held to them by `test_workflows.py`) | `scripts/ci/fuzz_history.py run`: the patch applied in a temporary worktree, its saved inputs removed, the engine built, `fuzz run` on 4 cores with seed 1 until the first crash file or 30 minutes; uploads the time | none beyond `contents: read` |
  | `history-report` (weekly mode) | `fuzz_history.py report`: this week's times added to `history.json`, carried as the `fuzz-history` artifact (90 days; never committed), the times and the last week's in the summary, and one issue per bug not found (marker `<!-- fuzz-history: N -->` on the last line, one open issue per bug, a comment when it repeats; files only on `development`) | `actions: read`, `issues: write` |

  The weekly plan (`nightly_fuzz.py plan --weekly`) takes the six `deep` targets of this week's row of
  `xtask/fuzz.toml`'s `[weekly] rotation` (the weeks since the epoch, modulo the three rows: 4 cores × 4 hours, never
  cut short) and `session`, `serve` and `mcp` (4 × 2 hours), a shard each, and shows the rotation in its summary. It uses the same
  `fuzz`, `merge` and `report` jobs, so the corpus lineage is one. `classes.rs` holds the rotation to the `deep` class.
- [`bench.yml`](workflows/bench.yml), in the nightly (nightly.yml calls it) and on demand (Run
  workflow on a branch measures a change): `cargo xtask bench` for the `rust` engine (the
  `opentide` binary, the language server, the workspace load; the `python` engine, the frozen
  oracle, is no longer measured: its baselines in `budgets.toml` stay) on `ubuntu-24.04`, a strace proof that
  `deploy --dry-run` and `generate docs` open no network connection, then `cargo xtask bench
  --check --require-reference` against `tests/bench/budgets.toml` and the `bench-<engine>`
  artifact of the last successful run on the comparison base, `BASE_BRANCH`
  (`development`), on the same CPU
  (a command compared with nothing fails). The rules
  (10% over the base branch's last result or the oracle baseline of the runner's CPU, the absolute
  plan section 11 target for `rust`, the noise floor, the ceiling on an unrecorded CPU, the
  waiver) are in [`xtask/AGENTS.md`](../xtask/AGENTS.md), "bench"; the table lands in the job
  summary. Never required: it runs on demand and its numbers depend on the runner's CPU.
- [`cache-report.yml`](workflows/cache-report.yml), weekly, on Run workflow (both from
  `development`'s copy only) and on a push to a base branch that changes it: every Actions
  cache with its ref, key family (the key without its hashes and week), size and last use,
  summed per ref and per family against the 10 GB GitHub keeps, in the job summary and the log
  (`scripts/cache_report.py`). It shows what crowds out the families pull requests restore
  (#841). Read-only (`actions: read`), never on a pull request; not a required check.
- [`rust-audit.yml`](workflows/rust-audit.yml) runs `cargo audit` on every Rust lock file
  (`git ls-files`) every day, with deny.toml's exceptions, and opens or comments on one issue when it finds an advisory.
  Its issue job is the only job in any workflow with `issues: write`, and it never runs on a pull
  request (`tests/test_ci/test_workflows.py`).
- [`oracle.yml`](workflows/oracle.yml) checks the query parsers against Kusto.Language, Splunk,
  Elasticsearch, Lucene, Kibana, Falco, YARA-X and VRL's Datadog search grammar
  (`OPENTIDE_ORACLE_REQUIRED`), the vendors' own parsers
  (not the Python oracle), in the nightly (nightly.yml calls it, with the Carbon Black Cloud tenant)
  and on demand: every reference on each run. Its network-heavy references keep it out of ci.yml. The pinned Elastic
  references (Lucene's jars from Maven Central, the EQL and kuery grammars) are cached under
  `oracle.py`'s pins and saved by the scheduled run; `oracle.py` checks each file's SHA-256, a
  restored one too.
- Folded into `release-pipeline.yml` (2026-11): `release-build.yml`, `build-packages.yml`,
  `engine-release-build.yml`, `av-gate.yml` and `publish-dry-run.yml`.
- Deleted (2026-11-14): `docs.yml` (now ci.yml's `docs` job), `stack-comment.yml`, `golden.yml`
  and `golden-preview.yml` (their `cargo xtask golden` commands were deleted too, #1142).
- [`codeql.yml`](workflows/codeql.yml) (below) and [`vocab-upstream.yml`](workflows/vocab-upstream.yml)
  (its own header).

Where each of language-server's workflow jobs went (or why it was dropped):
[`docs/engine/IMPORT.md`](../docs/engine/IMPORT.md#where-the-workflows-went).

## Test strength (UC-X.2, #844)

[`docs/internal/test-strength.md`](../docs/internal/test-strength.md) explains the three measures;
`tests/test_ci/test_workflows.py` holds their permissions and triggers.

- [`coverage.yml`](workflows/coverage.yml), in the nightly (nightly.yml calls it) and on demand: job **Rust coverage gates**. One cargo-llvm-cov build measured by the workspace's Rust tests and by the whole Python
  suite, which drives `opentide._native`; `cargo xtask coverage gate` checks each crate against
  `xtask/coverage.toml`. Read-only. Its first step frees the runner's disk (the image's .NET, Android,
  GHC and CodeQL toolchains): the instrumented target holds three dependency trees (#1896).
- The parity dashboard (`parity.yml`) was retired with the Python implementation (UC-6.2, #841): every command runs on Rust.

## Releases

**One release train** ([`publish.yml`](workflows/publish.yml), UC-5.5): merge the notes PR, then
Run workflow on `development` with no inputs. It runs the one release pipeline
([`release-pipeline.yml`](workflows/release-pipeline.yml): every artifact built once per platform,
assembled, smoke-tested as a user installs it and scanned by the antivirus gate), then
attests every artifact, tags `vX.Y.Z` with the GitHub Release, verifies the
published assets, and publishes to PyPI, crates.io and npm with trusted publishing, so a cloud
session can release. **Release candidates are internal**: `internal_candidate: N`, from
`development`, builds and smoke-tests everything the same way,
pushes the tag `vX.Y.Z-rc.N` and creates a **draft** GitHub pre-release with every binary, wheel,
sdist, crate and npm tarball (SHA256SUMS, PACKAGES-SHA256SUMS, the SBOMs); it publishes nothing to
PyPI, crates.io or npm and mints no OIDC token, so the maintainer tests a candidate before
anything reaches a package manager (`v1.0.0-rc.N` until the final 1.0.0). The public
`release_candidate` path (pre-releases on PyPI, crates.io and npm: the eleven npm packages at
`1.0.0-rc.N` under the dist-tag `next`, never `latest`) is enabled for 1.0.0-rc.N
(`public_candidates=true` in the guard), and `checkout_ref` resumes an `-rc` tag. For a release or
a public candidate the guard also checks, before anything is built, that every npm package already
exists on npm (the registry's JSON, no login: `docs/internal/publishing.md`, "The npm pre-flight
check"; trusted-publisher configuration cannot be read without one and is not checked), and refuses a
resume of a candidate before `v1.0.0-rc.3`. The `npm` job never moves `next` backwards, checks every
package's dist-tags, and names the packages whose `next` trails `latest` after a final release, which
the `npm-dist-tags` job then moves with trusted publishing. The
GitHub Release carries `opentide-wasm32-wasip1.wasm`, the command line as one WASI module for the VS
Code extension (built by `release-pipeline.yml`'s `wasm` job with the release's
`OPENTIDE_BUILD_VERSION`, run under wasmtime before it is an asset, a *product* asset for the licence scan). `dry_run` publishes nothing;
A failure after `build` is fixed with **Re-run failed jobs** on the same run (its artifacts: nothing
rebuilds); `checkout_ref: vX.Y.Z` resumes a release that a re-run cannot (a fix to `publish.yml`,
expired artifacts), rebuilding from the tag. Steps:
[release-management](../.agents/skills/release-management/SKILL.md); the registries' settings and
the decisions (no musl, the free-threaded sdist): [`docs/internal/publishing.md`](../docs/internal/publishing.md#the-release-train).
`tests/test_ci/test_workflows.py` fails if any workflow can run on a `v*` tag, or if anything
publishes from a trigger that is not a release; `scripts/engine/test_release.py` holds the
workflow's shape (which jobs may mint an OIDC token, what runs before what).

`publish-pypi.yml` (PyPI) and `engine-release.yml` (the engine's `engine-v*` releases) retired into
it: no more `engine-v*` tags. The assets keep language-server's names with the product's version
(`highlights-v1.0.0.zip`, `opentide-lsp-v1.0.0-<target>`); each asset's attestation is signed by
`opentidehq/opentide/.github/workflows/publish.yml` on `development` (a candidate's too).

## Local parity

```bash
scripts/ci-local.sh --quick    # ruff, ty, cargo fmt + clippy, crate layers, engine checks, uv build
scripts/ci-local.sh            # lint + cargo test + pytest
scripts/ci-local.sh --full     # + nextest ci, doctests, rustdoc, crate packages and licence scan,
                               #   coverage gate, E2E, GitLab CI lint, and WebAssembly and fuzz
                               #   smoke when their tools are installed: before push
```

`--full` says which optional step it skipped and what to install for it. `FUZZ_SMOKE_SECONDS=0`
skips the fuzz engine smoke.

## CodeQL, Dependabot

**CodeQL:** Python, Rust and Actions via [`workflows/codeql.yml`](workflows/codeql.yml)
(`/language:python`, `/language:rust`, `/language:actions`, `security-extended`; Rust with
`build-mode: none`, no cargo build): each language on a pull request that changes its files
(Python sources; `crates/`, `bindings/`, `xtask/`, `vendor/`, `Cargo.toml`, `Cargo.lock`,
`rust-toolchain.toml`, `.cargo/`; the workflows and actions; every language when `codeql.yml` changes), every language on every push to a base branch and nightly; not a required check. Code Quality may
also run dynamic Python on push. Local Python: `scripts/codeql-local.sh`. Skill:
[codeql](../.agents/skills/codeql/SKILL.md).

**Dependabot:** weekly PRs for `uv` (test toolchain grouped), `github-actions` (SHA pins),
`pre-commit`, `cargo` (minor and patch grouped; `opentide*` and `vstd` ignored, `signal-hook` and `compact_str` majors held for one copy each) and `npm` (`verdaccio` and `@types/node` majors held to Node 22, the runtime the release smoke and the binding's CI use). Merge procedure: [uv skill](../.agents/skills/uv/SKILL.md#dependency-upgrades-and-dependabot).

## Rules for workflow changes

- Actions are pinned by commit SHA with the version in a comment; Dependabot bumps them.
- Every job states least privilege; checkouts set `persist-credentials: false`.
- Never interpolate `${{ github.event.* }}`, `${{ inputs.* }}` or `github.head_ref` into `run:`;
  pass it through `env:`.
- Nothing publishes from a pull request or a tag: the release train (`publish.yml`) runs from Run
  workflow (and its resume dispatch) only.
- A step that must fail when its tool is missing must not sit in an `if` that reads "missing"
  as "no match" (the drift gate once used `rg`, which runners lack).
- actionlint (in `lint`) checks the workflows' syntax, expressions and shell. `tests/test_ci/`
  holds only what it cannot, in about 25 tests (the maintainer's rule: no test restates a
  workflow's YAML): `test_workflows.py` (every job feeds `PR gate`, no workflow runs a Python
  oracle comparison, pinned actions, least-privilege permissions, concurrency, only the release
  train publishes, OIDC in publish.yml's publish jobs only, the internal channel reaches no
  registry) and `test_changes.py` (scripts/ci/changes.py). `lint` runs them.
