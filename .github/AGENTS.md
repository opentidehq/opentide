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
| [`nightly.yml`](workflows/nightly.yml) (**Nightly**), [`mutants.yml`](workflows/mutants.yml) (**Mutants**), [`engine-fuzz.yml`](workflows/engine-fuzz.yml) (**Fuzzing**), [`engine-fuzz-weekly.yml`](workflows/engine-fuzz-weekly.yml) | `schedule`, Run workflow | what no merge waits for ([below](#the-scheduled-workflows)) |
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
| **PR gate** | `pull_request` into `development`, `train/*`, or the branch below a stacked pull request; `merge_group` (the merge queue, once enabled: below) | Linux only; only the jobs the change needs |
| **Full** | `push` to `main`, `development`, `train/*`; Run workflow on ci.yml | Every job of ci.yml with every path filter on, Linux only |
| **Release** | A pull request into `development` from `release/*`, or labelled `release`: ci.yml with every path filter on, and **release-check.yml**; Run workflow on release-check.yml | Every package on every target, an install smoke test of each on its OS, the antivirus gate, the publish dry run; Python 3.11-3.15 and the full E2E set. The only pull requests that run macOS and Windows. Not in `PR gate` (below) |
| **Scheduled** | nightly.yml, mutants.yml, engine-fuzz.yml, engine-fuzz-weekly.yml: `schedule`, Run workflow | What a push does not: [the scheduled workflows](#the-scheduled-workflows). Never gates |

**The rules of the gate:**

1. **A pull request runs what it changed; a push runs everything.** What a filter leaves out is
   checked by the push, before the next pull request builds on it.
2. **The filter fails open.** A file marks its crate and every crate that depends on it, by any
   kind of dependency. A path no rule knows marks everything, and so do `Cargo.lock`, `Cargo.toml`,
   `rust-toolchain.toml`, `.cargo/`, `.config/`, `clippy.toml`, `rustfmt.toml`, a workflow,
   `.github/actionlint.yaml` and `scripts/ci/`.
3. **One place decides.** Every path filter is `changes.py`'s (`CHECKS`): no job diffs the tree.
4. **`PR gate` needs every job but `throughput`**, and is the one required check (below).
5. **No mutation testing and no fuzzing on a pull request**: both are the nightly's, and no
   description needs a line about them.
6. **A job is named for its group** (`Lint / …`, `Tests / …`, `API / …`, `Packages / …`) and stands
   in it in the file, so that a person reads the list by kind. A small check joins the job whose
   set-up it shares, as a step with its own filter that runs when an earlier one failed.
7. **Compile once.** The tests are built in `rust-tests` and the extension in `native`; the Python
   job never compiles. A job that needs the tests' crates builds with their settings and features
   and reads their cache, as `stubs` does. No test archives and no nextest partitions: measured
   twice, both cost more than they saved.
8. **A test never writes into the checkout**, and CI never writes a snapshot (`INSTA_UPDATE=no`).
9. **A result depends on this repository.** `rust-tests` compares with the specifications commit
   `data/specifications.lock.json` records, never another repository's `main`; vocab-upstream.yml
   compares with `main` every day and files an issue. Three checks do follow the outside, on
   purpose: new advisories (`deny`), the website's own check (`docs`) and the antivirus signatures
   (release-check.yml).

**Target:** 10 minutes, from the first job's start to the last one's end, for the gate and for the
full tier. Split a job that grows past it, narrow its filter, or move it to the nightly.

**The jobs** (the full tier runs all of them):

| Job | Shown as | What it checks |
|-----|----------|----------------|
| `changes` | Plan | The tier, the affected crates, the areas, and what each shard builds and tests. It compiles nothing |
| `lint` | Lint / Python, workflows, skills | ruff and ty, actionlint with shellcheck, `tests/test_ci`, the skills, the engine's invariant scripts, the TextMate grammars, each when its files change. Nothing compiles: ty reads the checked-in stubs of `_native` |
| `engine-lint` | Lint / Rust | rustfmt, verusfmt, clippy and rustdoc over the whole workspace; the shards' anchor; the licence scan of the packages, which `NOTICE` or `LICENSE` alone also start |
| `engine-lint-variants` | Lint / Rust features | clippy on opentide-cli without its `terminal` feature, and that build's test at a terminal |
| `engine-lint-wasm` | Lint / Rust for WebAssembly | clippy on the wasm32 targets when `wasm` runs; on opentide-schema for wasm32 and on the binding with `stubs` when either is affected |
| `engine-lint-cross` | Lint / Rust for other systems | clippy over every target for Windows and macOS, from Linux, one job each ([`cross-check.sh`](../scripts/ci/cross-check.sh)): code only Linux compiles. Nothing links, and nothing is cached |
| `rust-tests` | Tests / Rust | The affected crates' tests and doctests, in shards ("The Rust shards"). The shard that built xtask runs its checks, `codegen --check` among them, the fuzz floors and the comparison with the specifications |
| `python` | Tests / Python | One pytest run on Python 3.14 with the coverage gate: the SDK, the plugin API and the E2E suite, on `native`'s wheel. Then the pipeline `setup ci gitlab` renders, linted |
| `verify` | Tests / Proofs | The Verus proofs the change reaches ("The proofs") |
| `facade` | API / Facade builds | The `opentide` crate's docs with every feature, `cli` and `queries` on their own, the default features' doctests, and the build without the query engines |
| `facade-semver` | API / Breaking changes | `cargo semver-checks` on the facade against its base |
| `facade-reexports` | API / Breaking changes in re-exports | The same for what the facade re-exports, in the crates that define it, and for an item that moved between them ([`facade_semver.py`](../scripts/ci/facade_semver.py)) |
| `stubs` | API / Python stubs | `xtask stubs --check` on Python 3.11, the abi3 floor: the committed `.pyi` files against the extension |
| `native` | Packages / Python wheel | opentide's wheel, built by maturin as a release's is, from the commit `python` checks out (a pull request's head, for its coverage) |
| `node` | Packages / Node | The npm addon for linux-x64-gnu, its generated `index.js` and `index.d.ts` against the committed ones, `npm test`. Parity with the other SDKs is the conformance suite's, in the nightly |
| `wasm` | Packages / WebAssembly | The browser module and the WASI language server, smoke-tested, and the npm packs. When the parser layer changes too: a C dependency and a deep parse's stack show only there |
| `wasm-cli` | Packages / WebAssembly command line | The module the VS Code extension runs: its size, and `serve`, `mcp start` and `lsp start` through `@opentide/wasi-host` |
| `ts-packages` | Packages / TypeScript clients | The clients against the native, worker and WASI servers, when `packages/` or the browser module change |
| `docs` | Docs | `validate-docs.sh` and the docs tests that need no wheel; then the website's own check of this tree ("The website sync guard") |
| `deny` | Supply chain | `cargo deny` against [`deny.toml`](../deny.toml) ([`supply-chain.md`](../docs/internal/supply-chain.md)) |
| `throughput` | Throughput (not required) | Instruction and allocation counts against their budgets ([`THROUGHPUT.md`](../docs/engine/THROUGHPUT.md)), on the pinned `ubuntu-24.04`. Outside the gate, because it takes longer than the rest; it still fails visibly |
| `gate` | **PR gate** | Every job above but `throughput` succeeded or was not needed |

**What starts the Python job.** The PyPI package is the command line (`opentide` compiled into
`opentide._native`), and this job's console-script, MCP and LSP tests are what prove the shipped
package works (owner's decision, #1715). So `python`, and `native` before it, run when the Python
surface changes (`src/opentide/`, `pyproject.toml`, `uv.lock`, `tests/` but `tests/test_ci` and the
docs tests that need no wheel) **and when a change can alter the binary**: a crate the command line
depends on (`shipped_crates` in `changes.py`), `data/` or `highlights/`. Not a crate it does not
depend on (`opentide-wasm`, `opentide-node`, `xtask`), nor Markdown, `tests/`, `benches/` or
`examples/` inside a crate. The tests marked `full_set`, and the other Pythons, are the release
check's.

**The Rust shards.** `changes.py` packs the affected crates by the minutes their tests take
([`shard-weights.json`](../scripts/ci/shard-weights.json)) into at most `SHARDS` jobs of a minute
or more, opentide-cli and xtask together: xtask writes the workspaces of the CLI's snapshots.

- *What a shard compiles.* Each also builds
  [`opentide-ci-anchor`](../crates/opentide-ci-anchor/AGENTS.md), a crate with no code whose
  dependencies turn on the features the whole workspace resolves with: a library with other
  features is another cache entry, and a cold compile. `engine-lint` checks it
  (`scripts/ci/anchor_drift.py`), and names the line to add when a dependency's features moved.
- *What a pull request leaves out.* nextest's `pr` profile
  ([`.config/nextest.toml`](../.config/nextest.toml)) is `ci` without the tests of 30 s or more,
  which a push and the nightly run. A few that caught real failures stay.
- *A push* runs every crate's tests under `ci`, in shards, beside one more job that builds the
  workspace, saves the compiler cache and tests nothing.
- *New timings:* `python scripts/ci/shard_weights.py <junit.xml>... <cargo-timing.html>` on a push's
  artifacts writes the weights again, and prints each slow test the `pr` profile still runs.
- *The compiler wrapper* is [`scripts/ci/rustc-wrapper/sccache`](../scripts/ci/rustc-wrapper/sccache):
  sccache without `CARGO_PRIMARY_PACKAGE`, which cargo sets for the packages a command names alone,
  and which would give each shard keys of its own.

**The proofs.** `verify` runs when a verified crate, a workspace crate below one, the pin
(`xtask/verus.toml`), the command or the budgets change. A pull request proves the verified crates
its change reaches; a change to the pin, the command or the budgets, and a push, prove every one.
The Verus release is checked against its pinned SHA-256, and only third-party crates are cached: a
proof runs every time. A crate past twice its budget plus 30 s (`tests/bench/verus.toml`) fails.
The [`verus`](../.agents/skills/verus/SKILL.md) skill has the rest.

**A deliberate break of the facade's API** carries the label `semver-breaking`. `facade-semver` and
`facade-reexports` still run, as for a major release, each printing a `::notice::`; without the
label a break fails the gate. A pull request reads its own label (adding it starts the run again),
the push of its merge reads that pull request's, and the merge queue reads none
([`semver-label.sh`](../scripts/ci/semver-label.sh)). The owner accepts such breaks while the
facade has no external users; the pull request also adds a
`changelog.d/<issue>-<slug>.breaking.md` fragment.

**The website sync guard** (`docs`) runs `pnpm check:upstream` of opentidehq/website's `main`, the
one command the site's hourly sync uses to decide whether it takes a tree, on this run's whole tree
at `vendor/opentide` and the specifications' `main` at `vendor/specifications`. A tree the site
would hold back fails here instead of stopping the sync. It runs when `docs/` or a crate's
`Cargo.toml` changes: the site lists the crates a release publishes, so the tree is never sparse.
What it checks is listed in the website's `AGENTS.md` ("Upstream checks") and nowhere here. To run
it locally, lay out the same two folders in a checkout of the website, then `pnpm install` and
`pnpm check:upstream` (`--report <file.json>` names the check that failed).

**The GitLab CI linters** (`python`) are installed by `scripts/install-gitlab-ci-linters.sh` at
pinned SHA-256s, and a mismatch always fails. They are not vendored (gitlab-ci-verify is GPL-3.0).
Without network, `.cache/gitlab-ci-linters` or `OPENTIDE_GITLAB_CI_LINTERS_MIRROR` (a URL or
`file:///folder` of the release files) supplies them; `ci-local.sh --full` skips the lint with a
notice when neither does.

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

**No byte-for-byte comparison with the Python CLI** (the maintainer's decision, 2026-11-14): golden
compare and check, golden determinism, the corpora's diffs against the oracle, the MCP replay, the
payload, config, validate, lint, registry, schema and vocab diffs left every workflow, with
`golden.yml` and `golden-preview.yml`; the recordings, the replays and that tooling were then
deleted (#1139, #1142). The command line's behaviour is held by Rust-owned snapshots
([`tests/golden/README.md`](../tests/golden/README.md)); `cargo xtask corpus` runs by hand. The vendor-parser oracles (Kusto.Language,
Splunk, Elasticsearch, Lucene, Falco) are real products' parsers: they run nightly.

**The toolchain.** Every Rust job in `ci.yml` sets Rust up with one composite action,
[`actions/rust-setup`](actions/rust-setup/action.yml): the release `rust-toolchain.toml` pins
(`rustup toolchain install` with no name, never floating `stable`), then its `targets` with
`rustup target add` (that install drops `--target` and `--component` silently), its prebuilt
`tools` (taiki-e/install-action) and, given a `cache` family, the compiler cache restored (below).
`changes` alone uses the runner's stable cargo, for `cargo metadata --no-deps`. No job names another
toolchain: the fuzzing engine builds on the pinned stable too. The npm addons are stricter
(`release-pipeline.yml`'s `native`): `scripts/build/install-rust.sh` installs the pinned release by
name with the minimal profile and names it in `RUSTUP_TOOLCHAIN`; the wheels' maturin-action
installs `rust-toolchain.toml`'s release (in the manylinux container on Linux) and sets it as the
directory's override, so rustup installs nothing mid-build either. Every job that runs cargo sets
`RUSTFLAGS=-Dwarnings` (the nightly fuzz build aside).

## Compiler caches

sccache (`RUSTC_WRAPPER`, 0.19.0) in `.sccache/`, kept by actions/cache under
`sccache-<family>-<hash of rust-toolchain.toml>-<ISO week>-<time>-<run>`. GitHub keeps 10 GB for the
repository and drops what was read longest ago, so every save costs another family its copy.

- **Restore** (`rust-setup`, whose step has the id `sccache`): this week's newest copy, else the
  family's newest. sccache is content-addressed: an old copy still serves every crate that did not
  change, so no key holds the sources or `Cargo.lock`.
- **One job saves each family**, from a push to a base branch or Run workflow, and only when it
  restored no copy of this week or a stale one: its Rust compiles hit less than 60 % of the time
  over at least 100 misses (a `Cargo.lock` change), or the misses took 300 s or more to compile and
  the copy is four hours old or more (a change low in the workspace, which every pull request
  would compile again).
- **A pull request saves nothing**, but a first copy of a family its base has none of (a new family,
  a toolchain bump). It reads its base branch's caches and `development`'s.
- **The save** is [`actions/sccache-save`](actions/sccache-save/action.yml) (the statistics, then the
  save), called with `if: ${{ !cancelled() }}` and the job's policy in `save`, `job.status ==
  'success'` first: a composite cannot see whether the job's steps passed. `rust-tests` saves right
  after its build instead, so that a failed test does not hold a fresh copy back.
- **`SCCACHE_CACHE_SIZE`** bounds what a copy grows to.
- **The family's version** (`build-v6`, `native-v3`) changes with the build's settings: `RUSTFLAGS`,
  the profile and the `CARGO_PROFILE_*` variables are in every key.
- **The families** and the job that saves each are listed at the top of `ci.yml`. `full-set-Linux`
  is the nightly's (`conformance` saves it); `node` and the nightly's Linux Rust jobs read it. The
  release pipeline restores none: it builds as a release does.
- **Linux only.** macOS and Windows build cold: their copies crowded the others out of the 10 GB.

The two jobs that compare the facade with its base also keep the baseline's rustdoc JSON in
actions/cache, by toolchain and base commit: a push saves its own commit's, and a pull request
builds its base's only when that is missing. The only rust-caches are coverage.yml's and
oracle.yml's own. uv's cache (setup-uv) is keyed on `uv.lock`.

**Coverage:** gate on Python **3.14** only (`COVERAGE_PYTHON`); the Code Quality upload is
best-effort, the HTML report an artifact.

## Required checks

**One** check is to be required on `development`, the `gate` job. A repository admin sets it (below);
while no rule names it, as on 2026-12-23, whoever merges reads it. It passes when `changes`
succeeded and every job it needs succeeded or was skipped (a job is skipped exactly when the change
does not need it), and fails on any failure or cancellation of a need. Its `if` is
`!cancelled()`: a failed job must not skip it, since a skipped required check passes, and a run
that concurrency cancelled cancels it too, rather than reporting `failure` beside the live run's
result. `tests/test_ci/test_workflows.py` fails when this list and the workflows differ.

CodeQL is not a required check: it is path-scoped on pull requests, a path-filtered workflow does
not report when it does not run, and a required check that never starts blocks the merge. Nor is the
release check (release-check.yml), for the same reason: it runs on release pull requests only, and
whoever merges one reads it.

<!-- required-checks -->
```text
PR gate
```

To set it (a repository admin): **Settings → Rules → Rulesets → New ruleset → New branch
ruleset**; name it `development`, Enforcement status **Active**; **Target branches → Add target →
Include by pattern** `development`; tick **Require status checks to pass**, then **Add checks**
and add `PR gate` (it appears once it has run on a pull request; choose the GitHub Actions
source); **Create**. Name no other check: a pull request waits for ever on one that no job reports.
For another base, such as a `train/*`, the same with that pattern. With classic branch
protection: **Settings → Branches** → the rule → **Require status checks to pass before merging** → add `PR gate`, remove the others → **Save changes**.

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
4. **Status check timeout**: 30 minutes, above a gate that starts with cold caches. **Merge requirements**:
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

## The scheduled workflows

| Workflow | When (UTC) | What it does | What it files |
|---|---|---|---|
| [`nightly.yml`](workflows/nightly.yml) (**Nightly**) | 01:11 every night | What is too slow or too wide for a push: [its jobs](#the-nightlys-jobs) | "Nightly CI failure" |
| [`mutants.yml`](workflows/mutants.yml) (**Mutants**) | 21:41 every night | Mutates the Rust code that changed since it was last tested | "Mutants CI failure"; survivors, label `mutants` |
| [`engine-fuzz.yml`](workflows/engine-fuzz.yml) (**Fuzzing**) | 23:11 every night; Sundays 06:23, `weekly` mode | Fuzzes every target; on Sundays the deep run and the bug history | "Fuzzing CI failure"; crashes, label `area:fuzzing` |
| [`engine-fuzz-weekly.yml`](workflows/engine-fuzz-weekly.yml) (**Engine fuzz weekly**) | 04:23 on Sundays | Scores the fuzz replay by mutation; compares the week's corpus with the last release and the vendors' parsers | Labels `fuzz-mutants`, `fuzz-differential` |

The rules, which `tests/test_ci/` holds where it can:

- **They never gate.** No pull request and no push runs them, and `PR gate` checks nothing of
  theirs. A push ran every job of ci.yml on the commit, so they run only what it does not.
- **They run `development`'s copy.** Test a change to one with Run workflow on your branch: it
  reports in its summary, exits red on a failure, and files or closes no issue.
- **One schedule each.** What nightly.yml calls (`coverage.yml`, `bench.yml`, `oracle.yml`,
  `platform-e2e.yml`, `release-check.yml`) has none of its own, so its failure is the nightly's.
- **One issue each for a red run.** The last job, **Report**
  ([`scripts/ci/run_report.py`](../scripts/ci/run_report.py), label `nightly-failure`), waits for
  every job. It groups the failed ones by family, called workflows' included, and marks each
  family new, also failed last time, or did not run last time.
  It matches the issue by its exact title: retitle one to keep it for something else. A run on
  `development` that passes closes it; the fuzzing's does so on its schedule only, since a Run
  workflow may take one target. engine-fuzz-weekly.yml has no such job.
- **A finding is an issue, not a failure.** A surviving mutant, a crash, a disagreement with
  another parser: one job files it, deduped by a hidden key, so a known one is never filed twice.
  A red run means the machinery broke or a floor fell.
- **Write access is `issues`, for the jobs that file.** Every job states its permissions, and
  `WRITES` in `tests/test_ci/test_workflows.py` lists each one that writes. A job that runs a
  corpus's inputs holds no write token.
- **State is an artifact, never a commit**: the mutants' bases, the corpus, the reach, the bug
  history. The next run finds it by its artifact's name and branch, so renaming one starts over.
- **A job that takes another job's artifact runs whatever else in it failed** (`!cancelled()`):
  the download fails when the artifact is missing.

### The nightly's jobs

| Job | What it checks |
|---|---|
| `engine-test-os` | The workspace's tests on macOS and Windows, built there, with a push's features (`changes.py --features`) |
| `conformance` | The cross-SDK suite on three OSes |
| `elastic-sweep` | Every public Elastic rule, at a pinned commit: Elasticsearch parses them all, so an engine error is an engine bug |
| `lsp-parity` | Every fault kind through `validate` and the language server (`cargo xtask lsp parity --corpus faults`), and on the command line against its expected codes (`cargo xtask corpus faults --check`, `coverage --check`) |
| `lsp-differential` | 10,000 random edit sequences (`crates/opentide-lsp/tests/incremental_differential.rs`) |
| `deploy-histories` | 300 random histories of pull requests and deploys a platform and layout (`crates/opentide-cli/tests/deploy_model.rs`; a pull request plays ten) |
| `clients` | Real editors' clients against the language server. Informational: never fails the run |
| `coverage` | [`coverage.yml`](workflows/coverage.yml): [Test strength](#test-strength-uc-x2-844) |
| `benchmarks` | [`bench.yml`](workflows/bench.yml): the budgeted benchmarks, and the language server's cold start, native and WASI (`tests/bench/lsp-cold-start.toml`) |
| `throughput-drift` | `scripts/ci/throughput_drift.py`: fails on an instruction count more than 1% over its budget in each of the last three counted pushes (#2507); warns when those off budget are all under |
| `oracle` | [`oracle.yml`](workflows/oracle.yml): the vendors' own parsers, and the Carbon Black Cloud tenant (its three secrets, passed by name) |
| `platform-e2e` | [`platform-e2e.yml`](workflows/platform-e2e.yml): Elastic, Splunk and Graylog in containers. No secret. It keeps an issue of its own too |
| `verusdoc` | The verified crates' rustdoc with every contract shown (`cargo xtask verusdoc`), as an artifact |
| `packages` | release-check.yml without the antivirus gate: every artifact built, installed and smoke-tested on its OS (npm's from a local registry), and vscode-extension's browser tests on the engine assets. A release runs all of it too |
| `cli-windows-smoke` | The console launcher and Ctrl-C, on the Windows wheel `packages` built; compiles nothing |

### Mutants

`plan` → `shards` → `survivors`, for two kinds with a base each:
[`scripts/ci/nightly_mutants.py`](../scripts/ci/nightly_mutants.py). How a night chooses files,
shards them and files survivors is in
[`docs/internal/test-strength.md`](../docs/internal/test-strength.md#every-night); how to answer an
issue, in the [`mutants`](../.agents/skills/mutants/SKILL.md) skill.

- **`tests`** (state `mutants-state`): a mutant that the package's tests do not notice survives.
- **`spec`** (state `spec-gaps-state`, #4122): the functions Verus proves, which `tests` leaves out.
  `scripts/ci/mutants-spec-cargo.sh` stands in for cargo and proves the crate before its tests; a
  mutant that passes both is a "Spec gap".
- A night takes whole files, the newest code first, in at most 16 shards a kind, 100 minutes each.
  What does not fit is carried to the next night, for 7 days.
- `xtask` and the fuzz crates are not mutated (`.cargo/mutants.toml`).

### Fuzzing

[ADR 0020](../docs/internal/adr/0020-fuzzing-engine.md), "The nightly". The logic is in
[`scripts/ci/nightly_fuzz.py`](../scripts/ci/nightly_fuzz.py); `xtask/fuzz.toml` gives each target
its class. Run workflow takes `minutes`, `targets`, `mode`, `week` and `history-minutes`.

| Job | What it does |
|---|---|
| `plan` | Packs the targets by class into shards of 75 minutes at most (`deep` 4 cores × 30 minutes, `structured` 4 × 20, `decoders` 2 × 10; the last two stop on a plateau); finds the branch's newest `fuzz-corpus` |
| `engine` | Builds `xtask` and the instrumented engine, once for every shard |
| `fuzz` | Eight shards at a time: `cargo xtask fuzz run` from the carried corpus, `cmin`, `triage --json`. A crash does not fail its shard |
| `merge` | The next night's corpus (`fuzz-corpus`, 30 days): a target's from its shard, else the last night's |
| `throughput` | Inputs a second against each class's `floor_inputs` (#2890). Warns, never fails |
| `reach` | Replays the corpus under cargo llvm-cov and holds each crate to `xtask/coverage.toml`'s `[fuzz]` floors and the last night's reach (#2763). A fall fails; `fuzz-reach` is uploaded all the same |
| `report` | One issue per crash signature that no open issue holds |
| `history` | Weekly mode: puts each fixed bug of `crates/opentide-fuzz/history/*.patch` back in a temporary worktree and times the engine to its first crash, 30 minutes at most (`scripts/ci/fuzz_history.py`) |
| `history-report` | Weekly mode: adds the times to `fuzz-history` (90 days); one open issue per bug not found, commented on when it repeats |

The weekly mode uses the same `fuzz`, `merge` and `report`, so there is one corpus. It takes the six
`deep` targets of this week's row of `xtask/fuzz.toml`'s `[weekly] rotation` (4 cores for 4 hours,
never cut short) and `session`, `serve` and `mcp` (2 hours), a shard each (#2782).

### Engine fuzz weekly

[`scripts/ci/weekly_fuzz.py`](../scripts/ci/weekly_fuzz.py) (#2783) reads the last `fuzz-corpus`. Run
workflow takes `per-crate`, `crates`, `per-target` and `replay-filter`.

- **The replay's mutation score** (`plan`, `replay`, `replay-report`): 30 mutants a parser crate, drawn
  by the week, each judged by the fuzz replay alone
  ([`test-strength.md`](../docs/internal/test-strength.md#every-week-the-replays-own-score)). A
  shard first runs a canary mutant the replay must catch. One issue per crate with new survivors, at
  most 3 a run.
- **The differentials** (`differential`, `oracles`, `differential-report`): the week's new inputs
  through the last release and this build (`validate query --json`), and through the oracles that
  read a feed (oracle.yml's `feed` input). A disagreement warns, never fails. One issue per oracle
  and signature, at most 3 a run.
- A signature is the language, the engine's verdict and codes, and the reference's verdict, not the
  query: two bugs can share one issue, and a closed one hides the later ones.
- A release moves the pin in `scripts/ci/last_release.toml` (release-management, step 5).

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
- [`platform-e2e.yml`](workflows/platform-e2e.yml) is the nightly platform end-to-end tier (#735,
  [`scripts/platform_e2e/README.md`](../scripts/platform_e2e/README.md), `docs/internal/test-plan.md`):
  the real `opentide` binary through the whole rule lifecycle, the error paths, lost state, `doctor
  --live`, the MCP server, two deploys at once, a real HTTP proxy and a stress run, against Elastic,
  Splunk and Graylog in containers we run ourselves. No other tenant, so no secret: nightly.yml's
  `platform-e2e` job passes none and caps `issues: write`. Run workflow runs it with a `target` filter
  (targets, groups), `bulk_rules` (the stress run's size, 200) and `cycles`; a pull request that changes
  `scripts/platform_e2e/**` or the workflow runs it (stress of 60), without `report`. Jobs: `plan`
  (`plan.py`: the matrix from the filter), `build` (`opentide-cli`, debug, one artifact for every job),
  `containers` (a matrix, one job per product and version: Elastic 8.19 and 9.5, Splunk 9.4 and 10.6,
  Graylog 6.3 and 7.2; `start.sh` from digest-pinned images, the generated secrets masked, `stop.sh` in
  an `if: always()` step, the step table and timings in the job summary, container logs on a failure)
  and `report` (`report.py` merges every job's JSON report into the summary; from `development` it opens
  or comments on **one** issue, "Nightly platform e2e: failures", label `platform-e2e`, and closes
  it on a pass).
  A step listed as a known failure of its target is reported and does not fail; one that passes
  does. The nightly's `report` lists these jobs' failures too, in its own issue. Only `report` holds
  `issues: write`.
- [`bench.yml`](workflows/bench.yml), in the nightly (nightly.yml calls it) and on demand (Run
  workflow on a branch measures a change): `cargo xtask bench` for the `rust` engine (the
  `opentide` binary, the language server, the workspace load; the `python` engine, the frozen
  oracle, is no longer measured: its baselines in `budgets.toml` stay) on `ubuntu-24.04`, a strace proof that
  `deploy --dry-run` and `generate docs` open no network connection, then `cargo xtask bench
  --check --require-reference` against `tests/bench/budgets.toml` and the `bench-<engine>`
  artifacts of the last three successful runs on the comparison base, `BASE_BRANCH`
  (`development`), on the same CPU (`scripts/ci/bench_reference.py`; each command is held to
  their median; while there are fewer, the last one alone is shown and advisory, never a
  failure: #3733)
  (a command held to nothing but that one result fails). The rules
  (10% over the base branch's last results or the oracle baseline of the runner's CPU, the absolute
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
  Its issue job never runs on a pull request (`tests/test_ci/test_workflows.py`).
- [`oracle.yml`](workflows/oracle.yml) checks the query parsers against Kusto.Language, Splunk,
  Elasticsearch, Lucene, Kibana, Falco, YARA-X, pySigma (every SigmaHQ rule at a pinned commit), VRL's Datadog search grammar and SentinelOne's
  `pq_lint.py` for S1QL (fetched at a pinned commit, its SHA-256 checked, run as a child process)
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
scripts/ci-local.sh --quick    # ruff, ty, cargo fmt, verusfmt, clippy, rustdoc, crate layers, engine checks, uv build
scripts/ci-local.sh            # lint + cargo test + pytest
scripts/ci-local.sh --full     # + nextest ci, doctests, crate packages and licence scan,
                               #   coverage gate, E2E, GitLab CI lint, and WebAssembly and fuzz
                               #   smoke when their tools are installed: before push
```

`--full` says which optional step it skipped and what to install for it. `FUZZ_SMOKE_SECONDS=0`
skips the fuzz engine smoke.

## CodeQL, Dependabot

**CodeQL:** Python, Rust and Actions via [`workflows/codeql.yml`](workflows/codeql.yml)
(`/language:python`, `/language:rust`, `/language:actions`, `security-extended`; Rust with
`build-mode: none`, no cargo build): every language on every push to a base branch and nightly. On a
pull request, Python and Actions when their files change, Rust on a release pull request alone (it
changes the root `Cargo.toml`, which starts the workflow), and every language when `codeql.yml`
changes; a change to the crates alone starts nothing. Not a required check. Code Quality may
also run dynamic Python on push. Local Python: `scripts/codeql-local.sh`. Skill:
[codeql](../.agents/skills/codeql/SKILL.md).

**Dependabot:** weekly PRs for `uv` (test toolchain grouped), `github-actions` (SHA pins),
`pre-commit`, `cargo` (minor and patch grouped; `opentide*` and `vstd` ignored, `signal-hook`, `compact_str` and `walkdir` majors held for one copy each) and `npm` (`verdaccio` and `@types/node` majors held to Node 22, the runtime the release smoke and the binding's CI use). Merge procedure: [uv skill](../.agents/skills/uv/SKILL.md#dependency-upgrades-and-dependabot).

## Rules for workflow changes

- Actions are pinned by commit SHA with the version in a comment; Dependabot bumps them.
- Every job states least privilege; checkouts set `persist-credentials: false`.
- Never interpolate `${{ github.event.* }}`, `${{ inputs.* }}` or `github.head_ref` into `run:`;
  pass it through `env:`.
- Nothing publishes from a pull request or a tag: the release train (`publish.yml`) runs from Run
  workflow (and its resume dispatch) only.
- A step that must fail when its tool is missing must not sit in an `if` that reads "missing"
  as "no match" (the drift gate once used `rg`, which runners lack).
- A comment in a workflow says what holds now, in a few lines, and points here for the rest: no
  history, and an issue number only where the reader needs the issue.
- actionlint (in `lint`) checks the workflows' syntax, expressions and shell. `tests/test_ci/`
  holds only what it cannot, in about 25 tests (the maintainer's rule: no test restates a
  workflow's YAML): `test_workflows.py` (every job feeds `PR gate`, no workflow runs a Python
  oracle comparison, pinned actions, least-privilege permissions, concurrency, only the release
  train publishes, OIDC in publish.yml's publish jobs only, the internal channel reaches no
  registry) and `test_changes.py` (scripts/ci/changes.py). `lint` runs them.
