# xtask — agent guide

`cargo xtask <command>` (the alias is in `.cargo/config.toml`: `run --locked --quiet --package
xtask --`): the repository's Rust tooling, as a workspace member that is never published.

| Command | Status |
|---------|--------|
| `check-layers [--metadata FILE] [--layers FILE]` | Checks that every dependency between workspace crates (normal, build and dev, on every target) points down the layer table, [`layers.toml`](layers.toml), against `cargo metadata --no-deps` |
| `check-toml-values` | Checks that `toml::Value`, `toml::Table` and `toml::map` (also through `use toml::{..}` or `toml::*`) appear in `crates/*/src` and `bindings/*/src` only in the modules [`src/toml_values.rs`](src/toml_values.rs) lists (`ALLOWED`: a file and why it is a TOML text boundary), the rule of `crates/AGENTS.md`, "One value type per job" (#1967). Comments, string and character literals, `#[cfg(test)]` items, files declared `#[cfg(test)] mod name;` and `tests`/`benches`/`examples` directories are not scanned; `xtask` itself (tooling that reads and writes TOML files) and `toml_edit` are not covered. An entry whose file has no use left, or is not a scanned file, fails too: the list only shrinks. CI's `build` job and `scripts/ci-local.sh --quick` run it |
| `check-languages` | Checks that every query language (`LanguageId::QUERY_LANGUAGES`, itself held to the enum's declared variants, so a new variant is checked with no edit here) has each artefact of the add-language checklist ([`src/languages.rs`](src/languages.rs)'s `Artefact`, #2237): its crate, `AGENTS.md`, workspace entry and layer; `PARSER_CRATES` and `check-io-free.sh`; a `.ungram`, its generated AST, a use of that AST outside `generated/` and a conformance test; its codes, `ENGINE_REFERENCES` and its row in the query-engine registry (`ENGINES`); the `KEYWORDS` table and TextMate grammar; the registry, output schema, Python stub, npm client, WASM sample and editors; the corpus and its `LANGUAGE.md` section, the corpus gate arm, the depth floors, a 1 MB-stack test, the parser baseline and a differential (`external_<id>.rs` or an oracles README row); the throughput row, page row and budgets; the fuzz target (`opentide-fuzz`'s `language!` list), its class in `xtask/fuzz.toml` and its seeds. And the crate's layout, [ADR 0017](../docs/internal/adr/0017-language-crate-layout.md)'s table of roles as `LAYOUT` (#2239): each role's path, a file or a file that may be a directory (`<name>/mod.rs`), required always, with a `.ungram`, or when `data/catalogs/<id>/` exists. The gaps that predate it are `EXCEPTIONS`, each with its issue or ADR; an entry that waives nothing fails too, so the table only shrinks. CI's `build` job, the `wiring` job (through `tests/language_wiring.rs`) and `scripts/ci-local.sh --quick` run it |
| `coverage gate --report FILE [--policy FILE] [--metadata FILE]` | Line coverage per workspace crate (cargo-llvm-cov's JSON export) against the gates of [`coverage.toml`](coverage.toml): 90% for opentide-schema, -workspace, -compile and -cli once they exist, 80% for every other member; prints a Markdown table. UC-X.2 (#844) |
| `coverage fuzz [--out DIR] [--corpus DIR] [--target NAME ...]`, `coverage gate --fuzz FILE [--previous FILE]`, `coverage gaps --reach FILE --suite FILE [--top N]` | Fuzz reach per crate and per target (#2763, `src/coverage/fuzz.rs`): `fuzz` replays `opentide-fuzz`'s saved inputs under `cargo llvm-cov nextest` (`ARBTEST_BUDGET_MS=0`, `OPENTIDE_FUZZ_CORPUS` when a corpus is given) once per target (only that target's `<target>_saved` and `<target>_random` tests, so a map holds nothing the all-target checks of the replay binary run, #3056) and once for all, and writes `reach.json` and `reach-by-target/<target>.json`; `gate --fuzz` holds `reach.json` to the floors and the ratchet of coverage.toml's `[fuzz]` table (a fall of more than `ratchet` points below `--previous`, or a floor above the reach, fails; the crates that fell are printed); `gaps` prints, per crate, the top files by lines the test suite runs and the replay does not. [`docs/internal/test-strength.md`](../docs/internal/test-strength.md), "Fuzz reach" |
| `conformance [--runners rust,python,node] [--corpus NAME,...] [--diverge RUNNER] [--keep]` | The cross-SDK conformance suite (UC-5.4, #839, `src/conformance/`): lays out the corpora of `tests/conformance/manifest.json`, runs the Rust, Python and Node runners on them and requires their documents byte-identical, the first difference of each named by its JSON pointer; `--diverge` is its own test, a runner diverging on purpose that it must catch ([`tests/conformance/README.md`](../tests/conformance/README.md)). CI's `conformance` job |
| `corpus generate\|faults\|clean\|codes\|coverage` | The corpora of UC-0.6 (#804): the seeded heavy workspace, the fault catalogue run against the oracle (and, `--engine rust`, the Rust engine against the oracle), `clean` on either engine, the oracle's code inventory and coverage report ([`tests/corpora/README.md`](../tests/corpora/README.md)) |
| `corpus faults --check --engine rust --only objects\|structural\|configuration` | The fault kinds the Rust model covers today, against the oracle finding for finding: the object files' findings outside the platform blocks (UC-1.3; `structural` is UC-1.2's subset, `src/corpus/structural.rs`) and the configuration files' findings (UC-1.5, `src/corpus/configuration.rs`) |
| `codegen [--check]` | The artifacts generated from the Rust model (`opentide_schema::generate`, UC-1.8 #814; `src/codegen.rs`): writes the committed platform templates (`src/opentide/schemas/data/platform_templates`), each revision's editor schema in `data/catalogs/tide/schemas/` (bundled configuration, no workspace objects, enum essays shortened), each model's derived schema in `data/catalogs/tide/models/` (compiled in: programs read it instead of deriving it, #4263), the language server's catalogs and the diagnostics reference; `--check` fails when one is stale. It also generates the typed AST of every `crates/opentide-<lang>/src/<lang>.ungram` (and the toolkit's test grammar) into `src/generated/ast.rs` beside it (`src/astgen.rs`, `ungrammar` 1.16.1, formatted by the pinned rustfmt; epic #1219): see `crates/opentide-parse/AGENTS.md`. CI's `Engine lint` job runs it. The comparisons with the oracle's recordings (`--oracle`) were retired with them (#1142); `src/verdict.rs` stays for the schema probes' test |
| `cassettes check`, `cassettes list` | The recorded-HTTP cassettes (UC-4.1, #831, `src/cassettes.rs`) of `tests/cassettes/scenarios.toml`, recorded from the oracle (`cassettes record` was retired with it, #1142): `check` fails on a digest that does not match (a hand edit), on anything redaction would still change, on a scenario without its cassette and on one no test reads (a crate's tests or a snapshot case names it). A snapshot case with `cassette = "<scenario>"` is served from it by a replaying proxy, and fails unless its requests are the cassette's |
| `bench [--engine python\|rust] [--scale 1\|10] [--json]`, `bench --check BUDGETS BENCH.json [--previous FILE]` | Runs the plan section 11 benchmarks on the heavy workspace and holds the result to [`tests/bench/budgets.toml`](../tests/bench/budgets.toml) and the base branch's last result (below) |
| `throughput [--check\|--record\|--record-from COUNTS] [--language L ...] [--runs N] [--budgets FILE]` | Each language's parse and full analysis, over its short corpus and its external public rules, counted with callgrind (valgrind required) in the bench binary's own instructions (within 1% where the budgets were recorded, 3% elsewhere) and its calls into the allocator (within 2 calls), and held to [`tests/bench/instructions.toml`](../tests/bench/instructions.toml) (`src/throughput.rs`, #1571, [ADR 0014](../docs/internal/adr/0014-analysis-performance.md)). `--check` leaves `target/throughput/counts.json` (every count beside its budget, and each of its runs), which CI keeps from each push to `development` for the nightly's drift check (`scripts/ci/throughput_drift.py`, #2507), and on GitHub Actions prints it in the job's log. The languages and inputs are the bench binary's (`crates/opentide-analysis/benches/throughput.rs`, one row a language); `--record` writes the budgets, and `--record-from` writes them from a check's counts (its `counts.json`, its `throughput-profiles` artifact's folder or its job's log), by the same rules, refusing counts of another environment than the file names: how the budgets are recorded from CI's pinned runner ([`docs/engine/THROUGHPUT.md`](../docs/engine/THROUGHPUT.md), "Record the budgets"). The same command counts the **first use of each embedded dataset** (`datasets` in the budgets: the decode of its blob and, for the ATT&CK vocabulary, the Tide vocabularies and the KQL reference, what the first reader parses, #1743), from `crates/opentide-analysis/benches/datasets.rs` (`--language datasets` for that table alone), and a **deploy plan's modifiers** (`modifiers`: 1 000 rules × 10 tenants × 5 modifiers through `rule_for_tenant`, #3401) from `crates/opentide-compile/benches/modifiers.rs` (`--language modifiers`). Wall time and MB/s: `cargo bench -p opentide-analysis --bench throughput` ([`docs/engine/THROUGHPUT.md`](../docs/engine/THROUGHPUT.md)) |
| `vocab sync [--check]`, `vocab sentinel-attack [--check] [--stix-dir DIR]` | The vocabularies (UC-1.6, #812, `src/vocab/`): the bundled vocabularies and schema pins against `opentidehq/specifications` and the lockfile (CI's drift gate runs `--check`); Sentinel's ATT&CK v18 list from MITRE's STIX bundles |
| `vocab ingest [--check\|--apply] [--no-fetch] [--stix-dir DIR] [--misp-url URL] [--specifications DIR] [--now TIMESTAMP]` | The weekly ATT&CK and MISP ingest (UC-6.3, `src/vocab/ingest/`; `.github/workflows/vocab-upstream.yml`): the latest STIX release and the MISP galaxy merged into the specifications' `att&ck`, `att&ck.groups`, `mitigations`, `datasources` and `actors` with RFC 0003 per-key versions; `--apply` writes them and runs `vocab sync`. The same data as the removed Python ingest's files, written by the `toml` crate (`ingest/value.rs`; the comparison is in [`scripts/vocabulary/README.md`](../scripts/vocabulary/README.md)) |
| `spec-fields [--specifications DIR] [--list]` | Every Rust model field's description (`revision_model_schema` of each object revision, every `$defs` model it reaches) against its row in the specifications' field tables (`src/spec_fields.rs`, UC-6.3): the Python check of the Pydantic docstrings, ported; deliberate rewrites in `REWRITTEN`; every platform of the registry needs `specs/platforms/<id>-1.0.md` with a matching row; exits 2 without a checkout and 1 when under 100 rows match or a platform has no spec. CI's `lint` job, when the models change |
| `stubs [--check] [--library FILE]` | `src/opentide/_native/models.pyi` and `src/opentide/_native/sdk.pyi`, the stubs of the Tide models' Python classes and of the SDK's core (`opentide._native.sdk`, UC-5.2b), generated from the extension: builds `opentide-native` with feature `stubs` (PyO3's introspection data, `develop` profile) and reads it with `pyo3-introspection` (`src/stubs.rs`); `--check` fails on drift (CI's `schema` workflow). UC-1.9 (#815), ADR 0011 |
| `fuzz-floors --base REV` | The fuzz floors only rise (#2891, `src/fuzz_floors.rs`): compares `coverage.toml`'s `[fuzz.floor]` (reach per crate), `[fuzz] ratchet` (a larger tolerance loosens the gate like a lower floor) and `fuzz.toml`'s `floor_inputs` (per target, its own or its class's) with `REV`'s, and fails on a floor that fell or went without its crate or target; a pull request labelled `fuzz-floor-lowered` with a line `Fuzz floor lowered: <reason>` (FUZZ_FLOOR_LABELS, FUZZ_FLOOR_BODY) is let through. A step of CI's `wiring` job, on pull requests |
| `fuzz build\|run TARGET [--minutes M] [--cores N] [--plateau-minutes M] [--max-restarts N] [--rss-limit-mb MB] [--seeds PATH] [--seed S] [--out DIR]\|list\|smoke [--seed S]\|replay TARGET\|--all [--dir DIR]\|cmin TARGET [--dir DIR] [--out DIR]\|triage DIR [--target T] [--out DIR] [--json]\|select (--base REV [--head REV]\|--paths P...) [--dry-run] [--out DIR]` | The coverage-guided fuzzing engine ([ADR 0020](../docs/internal/adr/0020-fuzzing-engine.md), #2761, `src/fuzz/`; Linux only): `build` compiles `crates/opentide-fuzz-engine` once with profile `fuzz` (release, `debug = 1`, debug assertions, overflow checks, `panic = "abort"`) and `--target` the host triple, with xtask itself as `RUSTC_WORKSPACE_WRAPPER` (`OPENTIDE_FUZZ_WRAPPER=1`; `src/fuzz/wrapper.rs` reads cargo's arguments before clap parses anything): every workspace crate gets `--cfg fuzzing`, and only the `opentide_*` crates built with `--target` that are not proc macros, not the engine and not xtask get the SanitizerCoverage flags (`OPENTIDE_FUZZ_INSTRUMENT`, a comma-separated list of crate names, or `none`, narrows them; each set builds in its own directory, `target/fuzz-instrument/<names>-<hash>`, because cargo's fingerprint does not see the variable). `OPENTIDE_FUZZ_WRAPPER` is set by `fuzz build` for its cargo child only, and xtask acts as the wrapper only when the first argument is `rustc` (cargo's), so an exported variable leaves the other commands alone; the cache is read from the `RUSTC_WRAPPER` environment variable, not from cargo's `build.rustc-wrapper`. `run` fuzzes one target for `--minutes` (default 1) on `--cores` engine processes (#2762): the engine's own supervisor starts each again from its on-disk corpus after a crash (100 restarts at most, all cores), the cores share new entries, `--plateau-minutes` ends the run once every core has fuzzed that long with no new corpus entry on any of them (loading the corpus is not counted); everything goes to `--out` (by default `target/fuzz-out/<target>`): `corpus/` (merged; the next run starts from it, with the target's `seeds/` and `regressions/`), `crashes/` (one input for each crash signature with its `<name>.json`) and the cores' scratch; exit 0 nothing failed, 1 a crash was kept, 2 the run could not complete or the restarts ran out; `replay` runs the `<target>_saved` tests (nextest) over `--dir`, a folder with a folder for each target (default `target/fuzz-out`, when it exists); `cmin` keeps the smallest input for each edge of a corpus (in place unless `--out`) and prints the edges before, among the kept and after a second run; `triage` groups the crashes under a folder by signature and writes one shrunk input each to `--out` (default `target/fuzz-triage`; `--json` for a tool); `list` names the targets; `smoke` solves the built-in `magic` target within 60 s from a fixed seed and runs `kql` for 30 s without a crash (CI's `fuzz-smoke` job). Select (#2977, `src/fuzz/select.rs`): the targets a pull request's change fuzzes, from the files `base...head` changes, the crates they belong to and `fuzz.toml`'s `crates` (CI's `fuzz-pr-select`; `--reach DIR` the nightly's `fuzz-reach` folder: a target is selected when its map holds a changed line, the crate lists the fallback, #2975, `src/fuzz/reach.rs`; `--seed` rotates ties, by default `--head`; `--dry-run --paths path[:lines|:A-B]` prints a selection without a repository) |
| `verify-scope [--update-baseline]` | The Verus scope question is answered everywhere (#4115, `verus/src/scope.rs`, [`verus`](../.agents/skills/verus/SKILL.md) section 1): every workspace package is in [`verus.toml`](verus.toml)'s `[crates] verified` or has an entry in `unverified` (`rule = 1..5`, the rule of the five-rule test it fails, or `pending = <issue>`, with a one-line `reason`); every `.rs` file under a verified crate's `src/` holds a proof (`verus!`, `#[verus_spec]`, `#[verus_verify]`) or carries `//! Verus: proved in #N`, `pending #N` or `out of scope (rule K): <reason>` in its first doc comment. Generated files and tests (`tests/`, `tests.rs`, `*_tests.rs`) are exempt; `[modules] baseline` grandfathers the files that predate the gate. The baseline only shrinks: an entry whose file gained a proof or a line, or is gone, fails, `--update-baseline` removes exactly those entries, and it refuses to write while any file or crate has no answer. It also holds the `unsafe_code` relaxation of [ADR 0021](../docs/internal/adr/0021-unsafe-code-deny-for-verus-specifications.md) to its one module (`verus/src/unsafe_gate.rs`): in the `src/`, `tests/`, `benches/`, `examples/` and `build.rs` of every package but `bindings/node` and `crates/opentide-fuzz-engine`, an `allow`, `expect` or `warn` of `unsafe_code` fails, except in `crates/opentide-spec/src/std_specs.rs`, which must carry exactly `#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]` (the `allow` inside the one `cfg_attr`) and no other form of it; an `unsafe` keyword fails outside those two packages. Reads manifests and sources only. CI's `build` job and `scripts/ci-local.sh --quick` run it |
| `verify [-p CRATE ...] [--check] [--budget FILE] [--record FILE] [--compare REV [--erased]]` | The Verus proofs of the crates [`verus.toml`](verus.toml) lists ([`docs/internal/proofs.md`](../docs/internal/proofs.md), [`verus`](../.agents/skills/verus/SKILL.md)): checks the pin against the workspace, runs `cargo verus focus` once over the crates (their dependencies compiled, not proved again), prints each crate's proving time from cargo's timing report, and with `--budget` holds it to [`tests/bench/verus.toml`](../tests/bench/verus.toml); `--record` writes the budgets. The driver is its own package, [`verus/`](verus/) (`xtask-verus`, #2716), so that CI's proof job builds it without the workspace (`cargo run -p xtask-verus`); this subcommand calls it. `--compare REV` is the gate of a migration: it proves the crates at `REV` (a `git archive`) and in the working tree and fails unless each crate's `verification results:: N verified, 0 errors` is the same; `--erased` also expands both builds with `-Zunpretty=expanded` and fails on any item that differs, docs, lint expectations, erased-proof blocks and `rustfmt`'s braces aside (a normal build must be unchanged) |
| `verusfmt [--check] [FILES]` | Formats what stays in `verus!` with the pinned verusfmt ([`verus.toml`](verus.toml)'s `[verusfmt]`: version and SHA-256; used from PATH, or installed once by `scripts/verusfmt-install.sh`, on Linux x86_64), `--verus-only`: `cargo fmt` owns the code outside the macro (#4122, `verus/src/fmt.rs`). By default every file under `crates/` with a `verus!` block, which `engine-lint` holds with `--check`; `FILES` narrows it. The driver is the package xtask-verus (`--bin verusfmt`) |
| `verusdoc [-p CRATE ...]` | The verified crates' rustdoc with each `requires` and `ensures` shown, into `target/verusdoc/doc` (#4122, `verus/src/doc.rs`): `cargo doc` in Verus's ghost mode under `VERUSDOC=1` through `scripts/ci/verusdoc-wrapper.sh`, on the Rust release Verus runs on, then Verus's `verusdoc` post-processor (`scripts/verusdoc-install.sh` builds it from the pinned commit's source, `[verusdoc]` of [`verus.toml`](verus.toml)). rustdoc cannot evaluate the ghost-mode body of an `exec const … ensures`, and Verus's macros show no const's clauses, so rustdoc alone reads those files from a copy the command rewrites (`verus/src/doc/consts.rs`, `target/verusdoc/sources`): the contract shown is the proved source's text, the run fails when a page lacks it, and the docs' Source pages of those files show the copy (#4254). The nightly's `verusdoc` job uploads it. The driver is the package xtask-verus (`--bin verus-doc`) |
| `verus-migrate FILE...` | Moves the exec code of each file's `verus!` block out into `#[verus_spec]` / `#[verus_verify]` attributes (#4116): a span-driven rewrite (`xtask/verus/src/migrate/`, `verus_syn`), ghost items kept in one `verus! { }` block per module after the code, whatever it cannot write safely left there and reported (exit 1); `--dry-run`, `-v`. Handles indented blocks, ghost fields (`#[cfg(verus_keep_ghost_body)]`, literals through `proof_with!`), `Ghost(x): Ghost<T>` parameters (a `with` clause, calls through `proof_with!`), associated consts, `broadcast use` in a body and the `external_derive` and recursive-type attributes. A call with ghost arguments that its statement evaluates first (a `match` or `if` scrutinee, the right side of an assignment, an argument after plain reads) is taken out into a `let` under `proof_with!`; one that may not run (after `&&` or `?`), or that follows a field or a `*` of a name it is passed, keeps its function in `verus!`. A function or struct that needs its callers moved moves only when they all do: pass the files of the crate together, `--world FILE` for the code that calls them and is not migrated (other crates), and `--dep CRATE=DEP,..` (the workspace's `cargo metadata`) so that a name is read only in the crates that see it; another crate names only a `pub` field of a struct. Gate it with `verify --compare` |
| `help` | The usage |

Exit status: 0 passed; 1 a check failed, or the command is not implemented yet (so no script
takes a stub for a pass); 2 a usage error, or the check could not run.

## Place

tooling, the top layer: xtask may depend on any crate; no crate may depend on it.

## The layer table

[`layers.toml`](layers.toml) is the one written copy of plan §4's table; the docs cite it. Layers
go from the bottom up, each split into tiers from the bottom up. A crate may depend only on a
crate of a lower layer, or of a lower tier of its own layer: an upward edge, an edge within one
tier, a workspace member the table does not place, a placed crate that is not a member, and a
crate placed twice all fail. To add a crate, place it in the table in the same change and say why;
moving a crate between layers is a design decision for the maintainer, not a fix for a red check.

## bench

`cargo xtask bench` (`src/bench/`) measures each command of `SCENARIOS` (`src/bench/mod.rs`) as
fresh processes: one warm-up, then `--runs` (5) measured runs, each in a fresh copy of the
workspace, with a home, environment and dead proxies of its own (`src/bench/measure.rs`). Time is
wall time around spawn and `wait4(2)`; memory is the peak RSS `wait4` reports (the `wait4` crate,
since the workspace forbids `unsafe`); a report holds the medians and every sample. A run counts
only when the command ended as it should (exit code, one JSON document, what the scenario expects
of it): a command that failed early would measure nothing, so the bench stops with status 2.

- `--engine python` runs the bench oracle, opentide 0.23.0 from its PyPI wheel (the correctness comparisons moved to 0.28.1; the bench keeps the release its baselines were measured on), installed with uv into
  `<target>/xtask-bench/oracle` from [`tests/bench/oracle-requirements.txt`](../tests/bench/oracle-requirements.txt)
  (every file's SHA-256 pinned) on a uv-managed CPython (`ORACLE_PYTHON`), bytecode compiled at
  install. `--engine rust` builds the `opentide` binary (`-p opentide --features cli
  --release`, what `cargo install opentide --features cli` installs) for every command-line
  scenario, or runs `--opentide PATH` instead, which the report records as its `oracle`
  (a different binary is not compared with this checkout's results). To compare two builds,
  pass each one's binary, with `--lsp` and `--launcher` for those scenarios; `load` is always
  this checkout's, and `--opentide` refuses a selection it would not cover, `opentide-lsp --release` for the language server and opentide-workspace's `load`
  example (`--release`) for `load`. `load` is the workspace's load and index: the oracle runs `Opentide.initialise()`
  with its interpreter (`ORACLE_LOAD`), the Rust engine the example, each timed spawn to exit.
- `startup` (`opentide --version`, 20 ms) and, under `--engine rust`, `explain` (30 ms) run the
  console script, `opentide._cli:main` (UC-3.8b, #960; UC-6.2, #841): the
  plan's startup budgets are what `pip install opentide` gives a person. The launcher is
  `.venv/bin/opentide` from `uv sync` (`--launcher PATH` names another); its warm-up runs may
  write the package's bytecode, as a wheel's install compiles it. The oracle's start is not
  measured. A `--version` process is smaller than xtask, so its peak RSS is the floor
  (below) and only its time has a budget.
- The language server's number is spawn to the first `publishDiagnostics` for the opened rule
  (`src/bench/lsp.rs`), with the workspace as its root.
- `lsp_editor_range_typing_latency` is `lsp_editor_typing_latency` with each keystroke sent as a
  range edit at the document's end (`Keystroke::Range`), as an editor sends it under incremental
  sync: the server splices it into its text (#2634).
- `lsp_editor_typing_latency_5000` is `lsp_editor_typing_latency` on `Input::Large`: the heavy
  workspace at scale 10 (5,000 rules), which the run generates beside the scale-1 one whatever `--scale` says
  (a run at scale 10 reuses its own; `--workspace DIR` has no large one and reports the scenario as not implemented).
  It is the scale where a keystroke's bookkeeping showed (#2122); its budget is an absolute `target_s`.
- `--check` (`src/bench/check.rs`) fails a median or peak RSS more than `policy.regression` (10%)
  over the base branch's last results (`--previous`: one report or a JSON array of them; the
  median of the last three comparable ones, each command's time and RSS on their own; with
  fewer, the last one alone is advisory: below) or over the oracle baseline in the budgets
  (`python`), and a rust result over the absolute plan section 11 target (a time target + 10%:
  two runners of one CPU model differ by that much; or, where a
  `target_waiver` names the work item that will meet it, more than 10% over the Rust baseline;
  where the plan names no target, over the oracle's median on the same CPU, or on a CPU recorded
  nowhere over the slowest recorded + 20%: never slower than the implementation it replaces);
  differences within the noise floor (20 ms, 2 MiB) never fail. A miss of a rust absolute budget
  (time or RSS) that a `time_waiver` / `rss_waiver` names an issue for (`"#123, why"`, refused
  without one) is reported as waived, not failed, up to its measured `waived_s` /
  `waived_rss_mib` + 10%; past that, or against the last result, it fails, and the budget
  itself stays. A change of one engine's numbers made on purpose is `accepted` (`"#123, why"`)
  with `accepted_engine`, `accepted_unix` (its merge time: not before 2020, and a run older
  than it fails) and `accepted_s` / `accepted_rss_mib` (what it was measured at). A last
  result measured before then is not compared with for that command; the run is held to
  the accepted numbers + 10% and to its absolute budget instead, and the results on the
  base branch since then become its reference (the median once there are three; until then
  the last one alone, advisory). Record it with the profile that explains the change,
  as `[commands.lint]` does. With `--require-reference`
  (CI), a measured command that no baseline, target or gating previous result applies to
  fails (the last result alone is advisory, so it does not count), and so does a report without a CPU model. It prints, and with `--summary` appends, a
  Markdown table per command.
- Comparability: a report is held to the oracle baseline only with the same oracle, workspace and
  run count as recorded in the budgets. Times are kept per CPU model (`[baseline]` and
  `[[cpu_baseline]]`: GitHub's runners of one class span CPUs up to 1.8x apart); on a CPU with
  no entry, times get the slowest recorded + `cross_cpu_regression` (20%). RSS keeps 10%. The
  workspace digest in the report must equal `[baseline] digest`. A previous result counts only with the same engine,
  oracle, workspace, run count and CPU model; GitHub's `ubuntu-24.04` runners come on several
  CPUs, so CI gathers the newest three successful development runs on the same CPU
  (`scripts/ci/bench_reference.py`). One measured
  before the recorded reference (`[policy] reference_unix`) does not count: a CPU model last
  seen many merges back would hold a run to that whole interval, and stay red.
- The reference of a command is the median of the last `REFERENCE_RESULTS` (3) comparable
  results that measured it (since its accepted change, if one is recorded), its time and its
  RSS each on their own. With fewer, the last one alone is shown (the Δ column) and, over the
  10% tolerance, noted on the row as advisory, but it never fails the run: one sample cannot
  tell a runner from a regression, and a red run never becomes a reference, so holding a
  CPU model to its one fast result kept every later night red with no regression in the code
  (#3733: the EPYC 7763's `validate_clean` at 0.234 s against 0.273 to 0.279 s on its other
  nights; the EPYC 9V74's every command +13% to +28%, `info` and `startup` included). The
  absolute budgets (plan targets, oracle baselines, waivers) and the hold to an accepted
  change's numbers still gate in that case; the median of three gates exactly as before. The
  tolerance stays 10%, and a slow outlier among the three does not loosen it either.
- Peak RSS has a floor: on Linux `exec` records the high-water mark of the memory a child shared
  with xtask until then, so a child's `ru_maxrss` is at least xtask's mark at the spawn. xtask
  resets its own mark to its current RSS before each spawn (`/proc/self/clear_refs`), generates
  the workspace in a child process, and refuses a sample at or under its mark, read once
  the child's exec is done (`VmHWM`; `measure::spawn`, the one spawn both the commands and the language
  server go through): a page xtask touches between the reset and the exec (the spawn's own
  allocations) is in the child's floor too, so a mark read before the spawn let xtask's peak
  pass for the command's now and then (more often under load and coverage instrumentation).
  What xtask touches after the exec (the language server's reader thread and messages) is not
  in the child's floor, so the read does not wait for the reap.
- A command-line scenario runs through a small process of its own (`src/bin/bench-measure.rs`,
  `measure::run_isolated`) that spawns the command, waits for it and writes its time and
  `wait4` numbers to a file: the floor is that process's memory (about 2 MiB), not xtask's
  (17 to 32 MiB by profile: a debug `xtask` holds 17 MiB at start, the relocations of an
  executable that links the whole workspace, and grows with it), which the smallest Rust
  commands (`rules unreviewed`, about 16 MiB) peak under. It was once a mode of `xtask` itself;
  the nightly's bench job failed when the floor passed the command's peak (#1749). It shares no
  code with the `xtask` library, which would bring that memory back. `cargo xtask` builds only
  the `xtask` binary (`default-run`), so `run_isolated` builds `bench-measure` when it is not
  next to xtask. The language server is spawned directly: its time ends at its first
  diagnostics, and it peaks far above the floor.
- The `memory_*` tests of `measure` and `lsp` measure this process's own mark, which the other
  tests of a plain `cargo test` (threads of one process) move: each runs itself again in a child
  process of the test binary, alone (`bench::measured_alone`), under `cargo test` and nextest alike.
- `XTASK_BENCH_INJECT_SLEEP_MS` is test-only: a sleep inside every measured run's timed window.
  `tests/bench.rs` proves that it makes the check fail.
- CI: [`bench.yml`](../.github/workflows/bench.yml). "The last results" (`--previous`, named after the branch in the messages)
  are the last results of the workflow's comparison base, `BASE_BRANCH`: `development`
  (its nightly and manual runs), on the run's CPU model, which `bench_reference.py` writes to
  `previous/bench.json` as an array, newest first. Only the rust engine is given last results:
  the python engine is a fixed PyPI wheel no change here touches, so a 10% rule against its last
  result measured the runner (one CPU model's runs differed by up to 27%, every command together)
  and it is held to the oracle baseline of its CPU alone. Re-record the baseline only from a CI run
  on its runner class, in a change of its own.

## Invariants

- The library (`src/lib.rs`, `src/layers.rs`) computes; `src/main.rs` reads files, runs cargo and
  prints. `src/corpus/` follows the same split inside its module: `generate`, `yaml`, `rng`,
  `workspace`, `faults` and `coverage` compute; `corpus/cli.rs` writes workspaces, runs the oracle
  and prints (main.rs only dispatches to it). `bench` keeps the same split inside `src/bench/`:
  `report` and `check` compute, the other modules run processes. Tests drive the library with
  synthetic metadata, no workspace needed.
- The corpus generator's output is a function of its options alone (own PRNG and YAML emitter, no
  clock, environment or file); `tests/corpus_generate.rs` records its digests.
- `src/corpus/approved.rs` holds the approved classes of difference `corpus faults --check --engine
  rust` applies (moved from the retired `validate diff` and `lint diff`, #1142); `src/files.rs` the
  file helpers the kept commands share.
- The workspace to check is found at run time (`CARGO_MANIFEST_DIR` as `cargo run` sets it, else
  the working directory), and the table is `xtask/layers.toml` under the root `cargo metadata`
  prints. Never compile a path in with `env!`: a target pool that last served another worktree can
  hold a binary built there (root `AGENTS.md`, "Parallel agents").
- No panics: errors go through `anyhow` to exit status 2 (the workspace lints apply here too).
- New commands follow the same shape: a stub that fails names the work item that implements it.

## The TOML value allow-list

[`src/toml_values.rs`](src/toml_values.rs)'s `ALLOWED` is the written list of modules that may name
`toml::Value`, `toml::Table` or `toml::map`: each entry is a file and the reason it reads or writes
TOML text. A new module joins it only when it converts the text once, at that boundary, into a typed
struct or a `Json`. A crate-local converter between `Json`, `serde_json::Value` and `toml` is a
finding, not an entry. Entries whose reason says "known exception" are debt, listed so the check
passes today and shrinks as they move off `toml::Value`.

## Test

```bash
cargo nextest run --profile fast -p xtask
cargo xtask check-layers
cargo xtask check-toml-values
cargo xtask verify-scope
cargo xtask check-languages
```

- Every git repository a test builds runs git with automatic maintenance and gc
  off (`GIT_CONFIG_COUNT`: `maintenance.auto=false`, `gc.auto=0`):
  either works under `.git` in the background after a commit, and a copy of `.git` made meanwhile
  failed (#934). A state's copy leaves git's `*.lock` files out and fails loudly otherwise.
- A test never spawns `cargo xtask` (or `cargo run`) on this workspace: under `cargo nextest
  run --workspace` the spawned cargo builds xtask alone, with other features than the test build,
  and recompiles much of it (#948).
- `src/toml_values.rs` unit tests: fixture sources for a hit, an allowed hit, a commented and a
  literal hit, test modules and files, and stale or missing entries; `tests/toml_values.rs` runs the
  check on the repository itself.
- `src/languages/tests.rs`: a fixture repository of one language with every artefact and layout
  role, then without each one in turn (each must fail alone), both shapes of a file-or-directory
  role, the catalog's condition, and the exceptions (waived, stale, unowned, an unknown role);
  `tests/language_wiring.rs` runs the check on the repository itself.
- `src/layers.rs` unit tests: synthetic tables and metadata, including a deliberate upward
  dependency on the repository's own table, which must fail.
- `tests/cli.rs`: the binary through `crates/testdata/cmd_cases.rs` (`tests/cmd/*.trycmd`,
  fixtures in `tests/cmd/<case>.in/`).
- `src/coverage.rs` unit tests:
  synthetic llvm-cov exports and dashboard inputs. The test-strength
  measures are described in `docs/internal/test-strength.md`.
- `tests/workspace.rs`: the binary in a two-crate workspace of its own with an upward edge, run as
  `cargo run` and as a plain binary: it must check that workspace, not the repository.
- `tests/corpus_generate.rs`: the generator's recorded digests, counts, coverage of platforms and
  features, layouts, slug file names, no literal secret. `src/corpus/*` unit tests: the YAML
  emitter, the PRNG's reference values, the catalogue's parser, selectors, operations and verdicts.
  The oracle runs only in `cargo xtask corpus faults --check` (ci.yml's `corpus` job).
- `tests/corpus_runner.rs`: the runner's pass/fail guards (a mismatch, a dirty base, a silence
  that checked nothing, `clean`, `coverage --check`) through a fake oracle script (Unix only).
- `src/lsp.rs` unit tests run `lsp parity` in-process on a few fault kinds; `src/codegen.rs` unit
  tests write the committed artifacts and the engine catalog into a scratch layout and check them.
- `tests/bench.rs`: `bench` end to end on a stand-in `opentide`: a measured run, then an injected
  slowdown that `--check` must fail; `tests/cmd/bench.trycmd` holds `--check` to fixed reports.
- `tests/lint_policy.rs`: every member inherits `[workspace.lints]`, except the crates allowed
  `unsafe` (`UNSAFE_CRATES`), whose copies must equal the workspace table with
  `unsafe_code = "deny"`; `opentide-spec` is one of them (ADR 0021) without writing `unsafe`, and
  a test holds the others equal to `verus/src/unsafe_gate.rs`'s `UNSAFE_PACKAGES`, the packages
  the gate lets write the keyword.
- `verus/src/unsafe_gate.rs` unit tests (`cargo test -p xtask-verus`): an `allow`, `expect` or
  `warn` of `unsafe_code` and an `unsafe` keyword fail outside the exempt crates, in `tests/`,
  `benches/`, `examples/` and `build.rs` as in `src/`; `std_specs.rs` may allow it only as exactly
  `cfg_attr(verus_keep_ghost, allow(unsafe_code))`; comments and strings are not code.

## Do not

- Weaken a check to let a crate through: change the table, with the reason, in a reviewed change.
- Make a stub exit 0.

## Work items that change this crate

UC-0.4 (#802) check-layers; #2237 check-languages; UC-0.6 (#804) corpus; UC-1.8 (#814) codegen; UC-2.1 (#816) the `load` benchmark; UC-X.2 (#844) coverage, parity; UC-0.8 (#806) bench; UC-1.6 (#812) `vocab`; UC-6.3 `vocab ingest` and `spec-fields`; UC-0.3 (#801) wired the checks into one
CI; #1142 retired the oracle comparisons (`golden`, `compare`, `mcp`, `config`, `registry`,
`validate`, `lint`, `payloads`, `schema`, `vocab diff`). Lints and tests: [`crates/AGENTS.md`](../crates/AGENTS.md).
