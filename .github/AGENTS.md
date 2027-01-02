# .github — Agent Guide: CI, the nightly, releases

What runs when, and why. Each workflow's header says how it works; this page does not repeat it. The
[steward](../.agents/skills/steward/SKILL.md) skill drives a pull request to green, and
[github-actions-templates](../.agents/skills/github-actions-templates/SKILL.md) covers editing a
workflow.

## Rules for workflow changes

- Pin actions by commit SHA, with the version in a comment. Dependabot bumps them.
- Every job states the least permissions it needs. Checkouts set `persist-credentials: false`.
- Never put `${{ github.event.* }}`, `${{ inputs.* }}` or `github.head_ref` into `run:`. Pass them
  through `env:`.
- Nothing publishes from a pull request or a tag. Only `publish.yml` publishes, from Run workflow or its
  resume dispatch.
- A step must fail when its tool is missing. An `if` that takes "missing" for "no match" hides it.
- A job of `ci.yml` that runs cargo sets `RUSTFLAGS=-Dwarnings`, `verify` aside, and takes Rust from
  [`actions/rust-setup`](actions/rust-setup/action.yml). Everywhere Rust is the release
  `rust-toolchain.toml` pins, never a floating `stable`.
- A comment says what holds now, in a few lines: no history, and an issue number only where the reader
  needs the issue.
- `tests/test_ci/` holds what actionlint cannot see, in few tests: never one that restates a
  workflow's YAML. `lint` runs them.

## One workflow per cadence

| Workflow | Runs on | Holds |
|----------|---------|-------|
| [`ci.yml`](workflows/ci.yml) | a pull request, the merge queue, a push to a base branch, Run workflow | [the checks of a change](#what-runs-where) |
| [`release-check.yml`](workflows/release-check.yml) | a release pull request, Run workflow, the nightly | [every package on every OS](#the-release-check) |
| [`nightly.yml`](workflows/nightly.yml), [`mutants.yml`](workflows/mutants.yml), [`engine-fuzz.yml`](workflows/engine-fuzz.yml), [`engine-fuzz-weekly.yml`](workflows/engine-fuzz-weekly.yml) | a schedule, Run workflow | [what no merge waits for](#the-scheduled-workflows) |
| [`specifications.yml`](workflows/specifications.yml) | a change merged in opentidehq/specifications, Run workflow | [the pull request that takes it](../docs/internal/vocab-upstream.md#a-change-merged-in-specifications) |
| [`publish.yml`](workflows/publish.yml) | Run workflow | [the release train](#releases) |

ci.yml calls no other workflow: a called workflow's jobs are drawn in every run's graph, even
skipped.

### What runs where

[`scripts/ci/changes.py`](../scripts/ci/changes.py) (the job `changes`) decides:

| Tier | Trigger | What runs |
|------|---------|-----------|
| **PR gate** | a pull request, the merge queue | The jobs the change needs, on Linux |
| **Full** | a push to `main`, `development` or `train/*`; Run workflow | Every job of ci.yml, on Linux |
| **Release** | a pull request from `release/*`, or labelled `release` | Every job of ci.yml, and release-check.yml |

The rules of the gate, which `tests/test_ci/` holds:

1. **A pull request runs what it changed; a push runs everything.** What a filter leaves out is checked
   by the push. A red push to `development` opens the issue "CI failure on development" (`push-report`),
   and a green one closes it.
2. **The filter fails open.** A file marks its crate and every crate that depends on it. A path no rule
   knows marks everything, and so do the lock file, the toolchain, a workflow and `scripts/ci/`. The
   jobs of [the packages](#the-packages) alone ask more of a shared file.
3. **One place decides.** Every path filter is in `changes.py` (`CHECKS`); no job diffs the tree.
4. **`PR gate` needs every job but `throughput`** and `push-report`, which follows it.
5. **No mutation testing and no fuzzing on a pull request.**
6. **A job is named for its group** (`Lint / …`, `Tests / …`, `API / …`, `Packages / …`) and stands in
   it in the file. A small check joins the job whose set-up it shares, as a step with its own filter
   that runs when an earlier one failed.
7. **Compile once.** Tests are built in `rust-tests`, the extension in `native`; the Python job never
   compiles. A job that needs the tests' crates builds with their settings and features, and reads
   their cache.
8. **A test never writes into the checkout**, and CI never writes a snapshot.
9. **A result depends on this repository.** The specifications are read at the commit
   `data/specifications.lock.json` records. Three checks follow the outside on purpose: new advisories
   (`deny`), the website's check (`docs`), and the antivirus signatures.

**Target:** 10 minutes for the gate and for the full tier. Split a job that grows past it, narrow its
filter, or move it to the nightly.

**The jobs:**

| Job | Shown as | What it checks |
|-----|----------|----------------|
| `changes` | Plan | The tier, the affected crates, and each shard's plan. Compiles nothing |
| `lint` | Lint / Python, workflows, skills | ruff, ty, actionlint, `tests/test_ci`, no Rust test that skips silently, the skills, the engine's scripts. Compiles nothing |
| `engine-lint` | Lint / Rust | rustfmt, verusfmt, clippy and rustdoc on the whole workspace; the shards' anchor (a warning); the licence scan |
| `engine-lint-variants` | Lint / Rust features | opentide-cli without its `terminal` feature |
| `engine-lint-wasm` | Lint / Rust for WebAssembly | clippy on the wasm32 targets, and on the binding with `stubs` |
| `engine-lint-cross` | Lint / Rust for other systems | clippy for Windows and macOS, from Linux |
| `rust-tests` | Tests / Rust | The affected crates' tests and doctests, [in shards](#the-rust-shards), and xtask's checks |
| `python` | Tests / Python | One pytest run on Python 3.14 with the coverage gate, on `native`'s wheel; the generated GitLab pipeline, linted |
| `verify` | Tests / Proofs | [The Verus proofs](#the-proofs) the change reaches |
| `facade` | API / Facade builds | The `opentide` crate's docs, and its features on their own |
| `facade-semver`, `facade-reexports` | API / Breaking changes, … in re-exports | [The Rust SDK's API](#a-deliberate-break-of-the-facades-api) against its base |
| `stubs` | API / Python stubs | The committed `.pyi` files against the extension, on Python 3.11 |
| `native` | Packages / Python wheel | The wheel, built as a release builds it |
| `node` | Packages / Node | The npm addon for Linux, its generated files, `npm test` |
| `wasm` | Packages / WebAssembly | The browser module, the WASI language server, the npm packs. [When](#the-packages) |
| `wasm-cli` | Packages / WebAssembly command line | The module the VS Code extension runs |
| `ts-packages` | Packages / TypeScript clients | The clients against the native, worker and WASI servers. It also runs when the language server or the workspace changes: only here do they run without a disk |
| `docs` | Docs | The docs' structure, their tests, [the website's check](#the-website-sync-guard) |
| `deny` | Supply chain | `cargo deny` ([`supply-chain.md`](../docs/internal/supply-chain.md)) |
| `throughput` | Throughput (not required) | Instruction and allocation counts against their budgets ([`THROUGHPUT.md`](../docs/engine/THROUGHPUT.md)): over fails, under is a notice to record the gain. Outside the gate because it is slow; it still fails visibly |
| `gate` | **PR gate** | Every job above but `throughput` succeeded or was not needed |
| `push-report` | Report | On a push to `development` alone: opens or closes the issue "CI failure on development" |

### The Python job

The PyPI package is the command line, and this job's tests prove the shipped package works. So `python`,
and `native` before it, run when the Python surface changes **and when a change can alter the binary**:
a crate the command line depends on, `data/` or `highlights/`. Markdown, `tests/`, `benches/` and
`examples/` inside a crate do not start it. The tests marked `full_set` and the other Pythons are the
release check's.

The GitLab linters it uses are downloaded at pinned SHA-256s, never vendored (one is GPL-3.0). Without
network, `.cache/gitlab-ci-linters` or `OPENTIDE_GITLAB_CI_LINTERS_MIRROR` supplies them.

### The Rust shards

`changes.py` packs the affected crates into shards by the minutes their tests take
([`shard-weights.json`](../scripts/ci/shard-weights.json)), up to eight. opentide-cli is too big for
one: its test binaries run in three shards of their own, each of which builds only the binaries it runs.
A new `tests/*.rs` joins one by itself.

- Each shard also builds [`opentide-ci-anchor`](../crates/opentide-ci-anchor/AGENTS.md), which turns on
  the features the whole workspace resolves with. Without it a shard's libraries would miss the cache.
  `engine-lint` warns when it is out of step and names the line to add; the nightly fails.
- The wrapper [`rustc-wrapper/sccache`](../scripts/ci/rustc-wrapper/sccache) keeps a shard's cache keys
  equal to the push's.
- A pull request runs nextest's `pr` profile ([`.config/nextest.toml`](../.config/nextest.toml)): `ci`
  without [the slow tests](#the-slow-tests). A push runs `ci`.
- On a push, one more job builds the whole workspace, saves the compiler cache and tests nothing.
- To refresh the weights: `python scripts/ci/shard_weights.py <junit.xml>... <cargo-timing.html>` on a
  push's artifacts.
- No test archives and no nextest partitions: measured, both cost more than they saved.

### The packages

`node`, `wasm`, `wasm-cli` and `ts-packages` each build most of the engine once more, for seven to ten
minutes. A pull request runs one when its own files change, or what every build reads: `Cargo.toml`,
the toolchain, `ci.yml`, an action, or a crate of `Cargo.lock` that is not ours (`PACKAGES` in
`changes.py`). A push runs all four.

- A change to a query language runs clippy on the wasm32 targets (`engine-lint-wasm`), which compiles
  the same code. Only opentide-parse, with the parsers' depth limits, also builds the modules.
- Measured on 1,000 failed pull request runs (#5272): one of these jobs failed in 48, and these rules
  still run it in each where no other job showed the cause. Of 188 successful runs with Rust tests,
  they build the Node package in 21, not 61, and the WebAssembly modules in 34, not 109.

### The slow tests

A Rust test of 10 s or more on CI's runner runs on a push and in the nightly, not on a pull request.
The list is in the `pr` profile, made from the last pushes' reports by
`python scripts/ci/slow_tests.py --write`. Never edit it, except to take out a test binary you delete or
a test you made fast.

- **Make a slow test faster, or split it, before you leave it to the push.** Where its size is its point,
  keep a short case beside it for the pull request: `deploy_model.rs` plays three histories a platform
  there, and twelve on a push.
- **An exact answer stays on pull requests.** A test that compares recorded data (a snapshot, a schema, a
  template, a case file) goes stale when a pull request changes that data. A stale fuzz answer reached
  `development` that way (#5326). Split it, by platform or by part.
- **A line only a slow test runs has no test on a pull request.** Add a small case for it.
- The CLI snapshots stay on pull requests, however slow: they fail most.
- The nightly's `throughput-drift` names each test that crossed the limit in all of the last five pushes,
  in either direction, and warns when pull requests run more than five minutes of slow tests. It never
  fails for one.

### The proofs

A pull request proves the verified crates its change reaches. A push proves every one, and so does a
change to the pin (`xtask/verus.toml`), the command or the budgets. `changes.py` splits the crates into
the fewest jobs that each take about five minutes, or what the slowest crate takes where that is more
(`[seconds]` in `tests/bench/verus.toml`), at most `PROOF_SHARDS`. On one machine a crate waits for the proofs
of the crates below it, while a job that does not prove those only compiles them, so the slowest
crates are kept apart, and a crate that takes longer than the target has a job of its own. The job's limit is 45 minutes: **refresh `[seconds]` from the
jobs' logs (the `opentide-<crate>  <s> s` rows) whenever a crate's time has clearly changed**. A stale
table lets a crate that grew share a job with others, and that job hits the limit.
A crate too long for a job, `opentide-lower`, is proved in parts (`[parts]` of `xtask/verus.toml`, `cargo
xtask verify -p <crate> --part N`): each part is a job of its own, with its own budget and time
(`opentide-lower:1`) in `tests/bench/verus.toml`. `tests/test_ci/test_changes.py` fails when the table
leaves no plan under 30 minutes of proving (`PROOF_JOB_SECONDS`): move a module between the parts, or
add one. A part also takes a module inside another (`esql::condition`): what is left of `esql`, and a
module added to it later, stays in the part that lists `esql`. Verus loads the whole crate for every part,
so every part needs the memory of the whole crate. The job adds swap, and its step `What was swapped` prints how
much was written to it and read back. Only third-party crates are cached: a proof runs every time. A crate fails when the solver works more than twice its budget plus
100 million units for it (`tests/bench/verus.toml`): a count, the same on every runner, not a time. The
[`verus`](../.agents/skills/verus/SKILL.md) skill has the rest.

### A deliberate break of the facade's API

It needs the label `semver-breaking`, and a `changelog.d/<issue>-<slug>.breaking.md` fragment. Both jobs
then check as for a major release and print a notice; without the label a break fails the gate. Adding
the label starts the run again. The push of the merge reads the pull request's label; the merge queue
reads none ([`semver-label.sh`](../scripts/ci/semver-label.sh)).

The owner accepts such breaks while the facade has no external users.

### The website sync guard

`docs` runs the one command the website's hourly sync uses to accept a tree, `pnpm check:upstream` of
opentidehq/website's `main`. A tree the site would hold back fails here instead. It runs when `docs/` or
a crate's `Cargo.toml` changes. What it checks is listed in the website's `AGENTS.md` ("Upstream
checks") and nowhere here.

To run it: in a checkout of the website, put this tree at `vendor/opentide` and the specifications'
`main` at `vendor/specifications`; then `pnpm install` and `pnpm check:upstream`.

### The release check

[`release-check.yml`](workflows/release-check.yml) calls the one release pipeline,
[`release-pipeline.yml`](workflows/release-pipeline.yml), which `publish.yml` calls too. It builds every
package on every OS, installs each as a user would, and scans them for antivirus findings. Then it runs
the suite on Python 3.11 to 3.15 and the full E2E set.

- **The VS Code extension's tests run on the build**, its `main` on Linux, macOS and Windows: the
  `vscode-extension` jobs. One that fails is a defect here, and holds the release.
- **`What vscode-extension owes this build`** is red when the extension has to change first: a new command
  to classify, a grammar, its package's size. It holds nothing. The change goes into the extension before
  the release ([`release-management`](../.agents/skills/release-management/SKILL.md), Step 0).
- It publishes nothing, holds no token and restores no compiler cache: it builds as a release does.
- It is not a required check. Whoever merges a release pull request reads it.
- [Testing a build without publishing](../docs/internal/publishing.md#testing-a-build-without-publishing)
  and [the antivirus gate](../docs/internal/publishing.md#the-antivirus-gate) are in `publishing.md`.

### Concurrency

A pull request's new push cancels its stale run. Every other run is in a group of its own, so no run
cancels it. A workflow with a push trigger and a group uses these lines:

```yaml
group: <name>-${{ github.event_name }}-${{ github.event_name == 'pull_request' && github.ref || github.run_id }}
cancel-in-progress: ${{ github.event_name == 'pull_request' }}
```

A label CI reads (`release`, `semver-breaking`, `fuzz-floor-lowered`) starts the run again. Any other
label's run skips whole, in a group of its own, so ci.yml's lines are longer.

Two pushes must not share a group, even without `cancel-in-progress`: GitHub keeps one pending run per
group and cancels the older one.

## Compiler caches

sccache in `.sccache/`, kept by actions/cache as `sccache-<family>-<toolchain hash>-<ISO week>-…`. The
families, and the job that saves each, are listed at the top of `ci.yml`. GitHub keeps 10 GB and drops
what was read longest ago, so **every save costs another family its copy**.

- **Restore** takes this week's newest copy, else the family's newest. An old copy still serves every
  crate that did not change, so no key holds the sources or `Cargo.lock`.
- **One job saves each family**, from a push or Run workflow, when it restored no copy of this week or a
  stale one. [`sccache-save`](actions/sccache-save/action.yml) says when a copy is stale, and how a job
  calls it.
- **A pull request saves nothing.** When its base has no copy of a family, it builds that family cold.
- **Change the family's version** (`build-v6`) when you change the build's settings: `RUSTFLAGS`, the
  profile or `CARGO_PROFILE_*`.
- **Linux only.** macOS and Windows build cold: their copies crowded the others out.
- The release pipeline restores none.

[`cache-report.yml`](workflows/cache-report.yml) shows each week which families fill the store.

## Required checks

**One** check is to be required on `development`: the `gate` job. It passes when `changes` succeeded and
every job it needs succeeded or was skipped. Its `if` is `!cancelled()`: a failed job must not skip it,
because a skipped required check passes.

CodeQL and the release check are not required. They do not run on every pull request, and a required
check that never starts blocks the merge.

<!-- required-checks -->
```text
PR gate
```

No branch rule names it yet: until one does, whoever merges reads it. To set it, a repository admin
opens **Settings → Rules → Rulesets → New branch ruleset**, targets `development`, ticks **Require status
checks to pass** and adds `PR gate` (source: GitHub Actions). Name no other check.

## The merge queue

`ci.yml` already runs on `merge_group`, so an admin can switch the queue on without a code change. GitHub
then tests each queued pull request on top of the ones ahead of it, and merges them in order: a green,
reviewed pull request never has to be updated by hand. Until it is on, the
[`orchestration`](../.agents/skills/orchestration/SKILL.md) skill's loop applies.

To turn it on, in the `development` ruleset:

1. Tick **Require merge queue**, with merge method **Squash and merge**.
2. **Build concurrency** 1 to start; group size 1 to 5; wait time 5 minutes.
3. **Status check timeout** 30 minutes, above a gate that starts with cold caches.
4. Leave **Require status checks to pass** as it is, and save.

A pull request is queued with **Merge when ready**. The queue removes it when its group fails. A release
pull request runs its release check before it is queued.

## The scheduled workflows

| Workflow | When (UTC) | What it does | What it files |
|---|---|---|---|
| [`nightly.yml`](workflows/nightly.yml) | 01:11 every night | What is too slow or too wide for a push: [its jobs](#the-nightlys-jobs) | "Nightly CI failure" |
| [`mutants.yml`](workflows/mutants.yml) | 21:41 every night | Mutates the Rust code that changed since it was last tested | "Mutants CI failure"; one report a run with every new survivor, label `mutants` |
| [`engine-fuzz.yml`](workflows/engine-fuzz.yml) | 23:11 every night; Sundays 06:23, `weekly` mode | Fuzzes every target; on Sundays longer, with the bug history | "Fuzzing CI failure", on Sundays "Weekly fuzzing CI failure"; crashes, label `area:fuzzing` |
| [`engine-fuzz-weekly.yml`](workflows/engine-fuzz-weekly.yml) | 04:23 on Sundays | Scores the fuzz replay by mutation; compares the week's corpus with the last release and the vendors' parsers | Labels `fuzz-mutants`, `fuzz-differential` |
| [`rust-audit.yml`](workflows/rust-audit.yml) | 04:17 every day | `cargo audit` on every Rust lock file | One issue |
| [`vocab-upstream.yml`](workflows/vocab-upstream.yml) | Mondays 06:17 | Ingests ATT&CK and MISP | Two pull requests, one in specifications |

- **They never gate.** No push runs them, and a pull request only `platform-e2e.yml`, when it changes that
  tier.
- **They run `development`'s copy.** To test a change to one, use Run workflow on your branch: it
  reports in its summary, and files or closes no issue.
- **One schedule each.** What nightly.yml calls (`coverage.yml`, `bench.yml`, `oracle.yml`,
  `platform-e2e.yml`, `release-check.yml`) has none of its own.
- **One issue each for a red run**, from the last job, **Report**
  ([`run_report.py`](../scripts/ci/run_report.py)). It is found by its exact title: retitle one to keep
  it for something else. A green run on `development` closes it; the fuzzing's, on its schedule only.
  engine-fuzz-weekly.yml has no such job. **Whoever handles the failures closes the issue** when their
  fixes are merged, without waiting for a green night: the next red run opens a new one, for the same
  reason or another. It never reopens a closed one. The job also books the issues that jobs filed without a milestone
  on the next release's.
- **A finding is an issue, not a failure.** A crash or a disagreement with another parser is filed
  once, and a run's surviving mutants as one report; hidden keys keep any from being filed twice. A red run means the machinery broke, a floor
  fell, or a check compared too little.
- **A check says how much it compared** (#4762). [`compared.py`](../scripts/ci/compared.py) fails it below
  its minimum in [`minimums.toml`](../scripts/ci/minimums.toml); a new oracle needs an entry. A fuzz
  target that never fuzzed fails its run. A check that lacks its secrets shows as skipped, never passed.
- **Only the jobs that file have write access**, to issues alone. `WRITES` in
  `tests/test_ci/test_workflows.py` lists them. A job that runs a corpus's inputs holds no write token.
- **State is an artifact, never a commit.** The next run finds it by name and branch, so renaming one
  starts over.
- **A job that takes another's artifact runs whatever else failed** (`!cancelled()`).

### The nightly's jobs

| Job | What it checks |
|---|---|
| `engine-test-os` | The workspace's tests on macOS and Windows |
| `tests-ahead` | The Rust, Python and Node tests with the clock 400 days ahead ([`ahead.sh`](../scripts/ci/ahead.sh)): a test with a date that expires. Give such a test a date counted from today |
| `conformance` | The three SDKs write the same documents, on three OSes |
| `elastic-sweep` | Every public Elastic rule at a pinned commit: an engine error is an engine bug |
| `lsp-parity` | Every fault kind: the command line's expected codes, and the same findings in the editor |
| `lsp-differential` | 10,000 random edit sequences in the language server |
| `mir-differential` | 20,000 generated modules of the day's seed: opentide-mir's `evaluate` against the specification's reference evaluator |
| `deploy-histories` | 300 random histories of deploys a platform and layout; a pull request plays three |
| `clients` | Real editors' clients. Informational: never fails the run |
| `coverage` | [`coverage.yml`](workflows/coverage.yml): each crate's line coverage ([`test-strength.md`](../docs/internal/test-strength.md)) |
| `benchmarks` | [`bench.yml`](workflows/bench.yml): each command against its budgets, and its growth from 500 to 5,000 rules; when a run's only failures are times over the last results, a second machine compares the commit with an older one ([`xtask/AGENTS.md`](../xtask/AGENTS.md), "bench"). The language server's cold start against its budgets: when the only failures are p50s over their limits, a second machine measures again and decides |
| `throughput-drift` | Fails on a count off its budget, over or under and past the gate's band, in each of the last three pushes: a gain nobody recorded hides the next regression. Then [the slow tests](#the-slow-tests)' list against the last pushes |
| `shard-anchor` | The anchor of [the Rust shards](#the-rust-shards) holds the workspace's features; opentide-analysis's tests without `queries`, which the anchor turns on |
| `oracle` | [`oracle.yml`](workflows/oracle.yml): the vendors' own parsers ([README](../scripts/engine/oracles/README.md)) |
| `platform-e2e` | [`platform-e2e.yml`](workflows/platform-e2e.yml): Elastic, Splunk and Graylog in containers ([README](../scripts/platform_e2e/README.md)) |
| `verusdoc` | The verified crates' rustdoc with every contract shown |
| `packages` | The release check without the antivirus gate |
| `cli-windows-smoke` | The console launcher and Ctrl-C, on the Windows wheel |
| `companions` | opentidehq/skills, library and explorer, each `main` on this run's wheel or language server ([`companion.sh`](../scripts/ci/companion.sh)). The job's name says which repository |

### Mutation testing and fuzzing

- **Mutants:** how a night chooses files and files survivors is in
  [`test-strength.md`](../docs/internal/test-strength.md#every-night); how to answer an issue, in the
  [`mutants`](../.agents/skills/mutants/SKILL.md) skill. Two kinds run: `tests`, and `spec` for the
  functions Verus proves. The fuzz crates are not mutated, and of xtask only its gates and new files.
- **Fuzzing:** [ADR 0020](../docs/internal/adr/0020-fuzzing-engine.md). `xtask/fuzz.toml` gives each
  target its class, and the class its time. The corpus lives in the `fuzz-corpus` artifact; git holds
  only seeds and regressions. A crash's input goes into `crates/opentide-fuzz/regressions/` with the
  fix. A crate whose reach falls below its floor fails the run.
- **The weekly comparison:** a signature is the language and the two verdicts, not the query. Two bugs
  can share one issue, and a closed one hides later ones. A release moves the pin in
  `scripts/ci/last_release.toml`.

## Releases

[`publish.yml`](workflows/publish.yml) is the one release train. Merge the notes pull request, then Run
workflow on `development` with no inputs. It builds, tests and scans every artifact once, tags `vX.Y.Z`,
and publishes to GitHub, PyPI, crates.io and npm with trusted publishing.

- **An internal candidate** (`internal_candidate: N`) goes to a draft GitHub pre-release and to no
  registry. `release_candidate: N` is the public one, and `dry_run` publishes nothing.
- **After a failure**, use **Re-run failed jobs**: nothing is rebuilt. When that cannot work, resume with
  `checkout_ref: vX.Y.Z`.
- [`npm-dist-tags.yml`](workflows/npm-dist-tags.yml) then moves npm's `next` to the final release.

The steps are in [release-management](../.agents/skills/release-management/SKILL.md); the registries'
settings, in [`publishing.md`](../docs/internal/publishing.md#the-release-train).
`tests/test_ci/test_workflows.py` fails if anything else can publish, and
`scripts/engine/test_release.py` holds the train's shape.

## CodeQL and Dependabot

- **CodeQL** ([`codeql.yml`](workflows/codeql.yml)): Python, Rust and Actions, on every push to `main` or
  `development` and nightly. On a pull request, Python and Actions run when their files change; Rust runs
  on a release pull request or a change to `codeql.yml`. Python locally: `scripts/codeql-local.sh`. Skill:
  [codeql](../.agents/skills/codeql/SKILL.md).
- **Dependabot** ([`dependabot.yml`](dependabot.yml)): weekly pull requests for `uv`, `github-actions`,
  `pre-commit`, `cargo` and `npm`. The file says which majors are held, and why. Every tracked lock file
  needs an entry (`tests/test_ci/test_dependabot.py`). How to merge them:
  [uv](../.agents/skills/uv/SKILL.md#dependency-upgrades-and-dependabot).

## Local parity

```bash
scripts/ci-local.sh --quick    # lint, types, crate layers, engine checks, docs, uv build
scripts/ci-local.sh            # the same, then cargo test and pytest
scripts/ci-local.sh --full     # and doctests, crate packages, licences, WebAssembly, a fuzzing smoke
```

`--full` says which optional step it skipped, and what to install for it. Only CI runs the proofs
(`cargo xtask verify`), the facade's breaking changes, the Python stubs, `cargo deny`, clippy for
Windows and macOS, and the throughput budgets.
