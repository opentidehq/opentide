# xtask — agent guide

`cargo xtask <command>` is the repository's Rust tooling: a workspace member that is never
published (the alias, with `--locked`, is in `.cargo/config.toml`).

This page says what each command is for. How it works is in its `--help` and in the `//!` comment
of its module. Write new detail there, not here.

Exit status: 0 passed; 1 a check failed; 2 a usage error, or the check could not run.

## Rules

- **Never weaken a check to let a change through.** Change the table or the code, with the reason,
  in a reviewed change.
- **Exceptions shrink.** `EXCEPTIONS` ([`languages.rs`](src/languages.rs)) and `[modules] baseline`
  ([`verus.toml`](verus.toml)) take no new entry, and an entry that excuses nothing fails the check.
- **A reason in the code has one form**, `// <tag>(<cause>): <reason>` above what it excuses, and a
  budget for each crate ([`verus/src/reasons.rs`](verus/src/reasons.rs)). A new check that needs
  exceptions uses it.
- **A command that is not finished exits 1**, never 0: no script may take a stub for a pass.
- **No panics.** An error goes through `anyhow` to exit status 2.
- **Never compile a path in with `env!`** in a command. The workspace is found at run time
  (`CARGO_MANIFEST_DIR` as `cargo run` sets it, else the working directory): a target pool that
  served another worktree can hold a binary built there.
- **The library computes; `main.rs` reads files, runs cargo and prints.** `corpus/` and `bench/`
  split the same way inside: `corpus/cli.rs`, and `bench/`'s `measure`, `lsp` and `workspace`, touch
  files and processes; the rest do not.
- **The corpus generator's output depends on its options alone**: no clock, environment or file.
  `tests/corpus_generate.rs` records its digests.

## Commands

The last column says who runs a command: `rust-tests`, `lint`, … are jobs of `ci.yml`; *quick* and
*full* are `scripts/ci-local.sh --quick` and `--full`.

**Checks of the repository**

| Command | Checks | Run by |
|---|---|---|
| `check-layers` | Every dependency between crates points down [`layers.toml`](layers.toml) ([below](#the-layer-table)) | `rust-tests`, quick |
| `check-toml-values` | `toml::Value`, `toml::Table` and `toml::map` stay in the modules `ALLOWED` lists ([below](#the-toml-value-allow-list)) | `rust-tests`, quick |
| `check-languages` | Every query language has each part of the add-language checklist, and ADR 0017's file layout | `rust-tests`, quick |
| `check-duties` | Every platform answers each duty of [`src/duties.rs`](src/duties.rs) (a removed rule already gone, an incomplete answer `partial`, …) with a test that runs, a documented exception or a named gap | `rust-tests`, quick |
| `spec-fields` | Every model field's description equals the specifications' field table, and every platform has a spec | `rust-tests` |
| `cassettes check` | The recorded HTTP cassettes: no hand edit, nothing left to redact, one for each scenario | `rust-tests`, quick |
| `verify-scope` | Every crate, file and function has a proof or says why not (functions: printed only until `[functions] enforce`); no code outside the proofs builds or changes a type with an invariant (the same); `unsafe_code` is allowed in one module only | `rust-tests`, quick |
| `verify` | The Verus proofs ([`proofs.md`](../docs/internal/proofs.md)). `--compare REV`: a refactor proves and builds the same | `verify` |
| `fuzz-floors --base REV` | No fuzz floor falls, unless the pull request says why (label `fuzz-floor-lowered`) | `rust-tests`, on pull requests |

**Generators** (`--check` fails when the committed files are stale)

| Command | Writes | Run by |
|---|---|---|
| `codegen` | From the models: templates, editor and model schemas, the language server's catalog, `docs/cli/diagnostics.md`. From each `.ungram`: the typed AST | `rust-tests`, quick |
| `stubs` | `src/opentide/_native/models.pyi` and `sdk.pyi`, from the built extension | `stubs` |
| `vocab sync` | The bundled vocabularies and schema pins, from `opentidehq/specifications` | `rust-tests`, `vocab-upstream.yml` |
| `vocab ingest` | The week's ATT&CK and MISP changes, into a specifications checkout | `vocab-upstream.yml` |
| `vocab sentinel-attack` | Sentinel's ATT&CK list, from MITRE's STIX bundles | by hand |
| `verusfmt` | The code inside `verus!`, formatted; `cargo fmt` owns the rest | `engine-lint`, quick |
| `verusdoc` | The verified crates' rustdoc, with every contract shown | nightly |

**Behaviour, on corpora**

| Command | What it does | Run by |
|---|---|---|
| `corpus generate` | Writes the heavy workspace for a seed ([`tests/corpora/README.md`](../tests/corpora/README.md)) | benchmarks |
| `corpus faults --check` | Runs each fault kind through the command line: exactly its expected codes | nightly |
| `corpus coverage --check` | Fails when `COVERAGE.md`, the codes the fault catalogue covers, is stale | `rust-tests`, quick, nightly |
| `corpus clean` | Runs `validate` and `lint` on a workspace that must have no finding | by hand |
| `lsp parity --corpus faults` | The language server publishes what `validate` finds, for each fault kind | nightly, full |
| `conformance` | The Rust, Python and Node SDKs write identical documents ([`README`](../tests/conformance/README.md)) | nightly |

**Strength and speed**

| Command | What it does | Run by |
|---|---|---|
| `coverage reasons` | Holds the reasons why a line cannot run to their form and to each crate's number ([the rule](../docs/internal/test-strength.md#coverage)) | `rust-tests`, quick |
| `coverage gate` | Holds each crate's line coverage, or its fuzz reach (`--fuzz`), to [`coverage.toml`](coverage.toml) | nightly, `engine-fuzz.yml` |
| `coverage new` | Fails on a line the change adds that no test runs and that gives no reason | by hand, until pull requests measure coverage (#5271) |
| `coverage fuzz`, `coverage gaps` | Measures the fuzz reach; lists what the tests reach and the fuzzing does not ([`test-strength.md`](../docs/internal/test-strength.md)) | `engine-fuzz.yml`; by hand |
| `fuzz` | The coverage-guided engine, Linux only: `build`, `run`, `replay`, `cmin`, `triage`, `list`, `smoke` ([ADR 0020](../docs/internal/adr/0020-fuzzing-engine.md)) | `engine-fuzz.yml`; `smoke` in full |
| `throughput` | Counts instructions and allocations against `tests/bench/instructions.toml` ([`THROUGHPUT.md`](../docs/engine/THROUGHPUT.md)) | `throughput`; the nightly reads its results |
| `bench` | Times each command against its budgets ([below](#bench)) | nightly |

The proof commands live in a package of their own, `xtask-verus` ([`verus/`](verus/)), so that CI's
proof job builds it without the workspace.

## The layer table

[`layers.toml`](layers.toml) is the one written copy of the table; the docs cite it. xtask is in the
top layer: it may depend on any crate, and no crate may depend on it.

- A new crate is placed in the table in the change that adds it, with the reason.
- Moving a crate between layers is a design decision for the maintainer, not a fix for a red check.

## The TOML value allow-list

`ALLOWED` lists the modules that may name `toml::Value`, `toml::Table` or `toml::map`: a file, and
why it reads or writes TOML text. The rule it serves is "One value type per job" in
[`crates/AGENTS.md`](../crates/AGENTS.md).

- A module joins the list only when it converts the text once, at that boundary, into a typed
  struct or a `Json`.
- A converter between `Json`, `serde_json::Value` and `toml` inside a crate is a finding, not an
  entry.
- An entry whose reason says "known exception" is debt, to be removed. One whose file has no use
  left fails the check.

## bench

`cargo xtask bench` runs each command of `SCENARIOS` (`src/bench/mod.rs`) as fresh processes on the
heavy workspace: one warm-up, then five measured runs. It reports the median time and peak memory.
`--check` holds a report to [`budgets.toml`](../tests/bench/budgets.toml), whose header explains
every key.

- **What fails a run:** more than 10% over the median of `development`'s last three results on the
  same CPU model, or over an absolute budget. With fewer than three results the last one is advice.
  A difference inside the noise floor (20 ms, 2 MiB) never fails.
- **A second machine** decides when all that fails are times over those results: one machine can be
  slower than another of its model. The first passes and names the commands (`--over`). The second
  measures them at this commit and at the commit of the oldest of those results, and fails each that
  is more than 10% slower than there (`--beside`). It measures both commits because results of
  another day or CPU model cannot tell a slow machine from a slower commit. A peak RSS never goes to
  a second machine, and neither does a time that the oldest result took too: beside that commit, a
  regression that undoes a later gain would pass.
- **`--growth`** fails a command that takes much more than 10 times as long on 5,000 rules as on 500:
  the limit is 12 times for `validate` and `lint`, 40 for `generate docs`, whose pages grow faster
  than the workspace, and 15 for the rest (`slack` in `src/bench/growth.rs`). It compares two runs of
  one job, so it needs no budget.
- **A miss you accept** gets a waiver that names its issue. **A change of numbers made on purpose**
  gets an `accepted` entry, with the profile that explains it. The budget itself stays.
- **Re-record the baseline** only from a CI run on its runner class, in a change of its own.
- **A new command needs a budget**: a measured command without one fails.
- **To compare two builds**, pass each one's binary with `--opentide`, and `--lsp` and `--launcher`
  for the scenarios that need them.
- `startup` and `explain` run the installed console script (`.venv/bin/opentide`), because that is
  what `pip install opentide` gives a person.
- `src/bin/bench-measure.rs` shares no code with the `xtask` library: that would raise the memory
  floor under every measured command.

## Test

```bash
cargo nextest run --profile fast -p xtask
cargo nextest run -p xtask-verus
cargo xtask check-layers
cargo xtask check-toml-values
cargo xtask check-languages
cargo xtask verify-scope
```

`tests/cli.rs` runs the command-line cases (`tests/cmd/*.trycmd`), a command's help and errors among
them. `tests/lint_policy.rs` holds every crate to the workspace's lints.

Rules for tests here:

- **A test never spawns `cargo xtask` or `cargo run` on this workspace.** The spawned cargo would
  build xtask with other features and recompile much of it. `tests/workspace.rs` uses a small
  workspace of its own.
- **A git repository a test builds has automatic maintenance off** (`maintenance.auto=false`,
  `gc.auto=0`): either works under `.git` in the background and breaks a copy made meanwhile.
- **A test that measures memory runs in a process of its own** (`bench::measured_alone`).

Lints and the other test commands: [`crates/AGENTS.md`](../crates/AGENTS.md).
