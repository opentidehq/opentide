---
title: Test strength
description: How strong the verifier is — Rust line coverage per crate with its gates and mutation testing, once, as a time-boxed experiment (UC-X.2, #844); the parity dashboard was retired with the Python implementation (UC-6.2).
---

# Test strength

> Status: **implemented** by UC-X.2; mutation testing ran once, as a time-boxed experiment (below, [#844](https://github.com/opentidehq/opentide/issues/844)),
> plan [§5.4 "Strength"](https://github.com/opentidehq/opentide/blob/docs/unified-core-plan/docs/internal/unified-core.md#54-layered-tests). Three measures: coverage floors per
> crate, mutation testing, and the parity dashboard, retired since (UC-6.2).

Coverage says which code the tests run; mutation testing says whether they would notice that code
changing. The parity dashboard said how far each command had come against the Python oracle.

## Fuzz targets

The fuzz targets are functions in [`crates/opentide-fuzz`](https://github.com/opentidehq/opentide/blob/development/crates/opentide-fuzz/README.md)
(epic [#2759](https://github.com/opentidehq/opentide/issues/2759)). `cargo nextest run` replays every
saved input of every target (the language corpora, hand-written seeds and the regressions fuzzing
found) and runs two seconds of seeded random inputs for each, so a bug fuzzing found stays fixed on
every pull request. The README lists the targets, how to add one, how to replay with
`OPENTIDE_FUZZ_TARGET` and `OPENTIDE_FUZZ_CORPUS`, `known.toml` and each target's `FORMAT`.
coverage.yml sets `ARBTEST_BUDGET_MS=0`: coverage does not move with random inputs.

## Coverage

**The rule** ([#5255](https://github.com/opentidehq/opentide/issues/5255), epic
[#5254](https://github.com/opentidehq/opentide/issues/5254)): every line of code is run by a test, is
deleted, or says beside it why it cannot run. It holds for the Rust workspace and for `src/opentide`.

Coverage does not say that an answer is right. In 276 fixes of December 2026, tests had already run
code that the fix changed. So a new test for an old line has to fail when the line is broken:
`scripts/mutants-check.sh` tries that on Rust ([`mutants`](../../.agents/skills/mutants/SKILL.md)
section 6 says how to write such tests).

### A line no test runs

Take the first of these that holds:

1. **Nothing calls it, or nothing can reach it and the code reads as well without it.** Delete it.
2. **An input reaches it.** Write the test, at the level the code is used. Most error paths are here: a
   stand-in tenant that refuses, a file that is not there, a document that does not parse.
3. **It cannot run.** Write the reason on a line of its own, directly above it:

```rust
match kind {
    Kind::Rule => rule(),
    // uncovered(unreachable): `load` returns rules only
    _ => unreachable!(),
}
```

A reason excuses the one statement, match arm or item below it, to its end. It may go on over the next
comment lines. In Python the comment opens with `#`. There are three causes:

| Cause | It says | Not for |
|---|---|---|
| `unreachable` | A type, an earlier check or an invariant rules the line out, and the compiler cannot see it. Name what does | A case that is only unlikely |
| `process-ends` | The process is killed or replaced there, before it can write its counts | A child that exits by itself: end it normally (below) |
| `machine` | The machine has to fail in a way no test can bring about, as a disk that fails while it is written | A file or a server that is not there, or refuses: a test can make both |

There is no cause for "not tested yet": the crate's floor says how much that is. A line is not
unreachable because it is proved: a proof says nothing of the definition it proves, and an example does.

These are errors: an unknown cause, a reason of fewer than three words, a comment that looks like a
reason and does not read as one, and, in Rust, a reason above code that runs. When a test starts to run
a line, its reason goes.

### Which lines count

- **Test code does not**: the `tests`, `benches` and `examples` folders, and what `#[cfg(test)]` or
  `#[test]` marks, a module's own file too.
- **A line with no code of its own does not**: only brackets, `;`, `,` and `?`, or only an attribute.
  llvm-cov counts such a line with whatever ends or expands there.
- **The message of an `assert!` does not**, nor of its `_eq`, `_ne` and `debug_` kin. It is made only
  when the check fails, so no passing test can run it. `panic!` and `unreachable!` count.
- **A `const fn` does.** Where only the compiler calls it, call it from a test.
- **A line that logs does.** Its fields are evaluated only while logging is on, so the test turns
  logging on and reads what was written.
- **A build script does not**, since it runs before the tests are built. Keep in `build.rs` what calls,
  and put what decides in a module that a test can call.
- **Code for another system does not**, since the counts are taken on Linux. The nightly's macOS and
  Windows jobs test it.

### The checks

| | |
|---|---|
| `cargo xtask coverage reasons` | Reads every reason, Python's too, and holds each crate's number of them to `[reasons]` in [`xtask/coverage.toml`](https://github.com/opentidehq/opentide/blob/development/xtask/coverage.toml). The two are equal: raise a number by hand in the change that adds the reason, and say why in the pull request; `--lower` lowers those that are too high. It runs no test and takes a second. A test of `xtask` runs it on any change to Rust, and one of the package's holds Python's reasons on any change to Python |
| `cargo xtask coverage gate --lcov FILE` | Holds each crate to its floor, in [coverage.yml](https://github.com/opentidehq/opentide/blob/development/.github/workflows/coverage.yml)'s job **Rust coverage gates**, nightly and on demand. It also fails on a wrong reason, and on a crate with no line measured |
| `cargo xtask coverage new --lcov FILE --base REV` | Holds each line the working tree adds to `REV` to the rule itself, whatever the crate's floor. It needs the counts of the changed crates' tests, from any number of reports (`--lcov` again), and fails on a changed crate or a new file that they say nothing of. Counts taken in this checkout before the last edit of a changed file are refused |
| `cargo xtask fuzz-floors --base REV` | Fails a pull request that lowers a floor, unless it has the label `fuzz-floor-lowered` and gives the reason on a line that starts with `Coverage floor lowered:` |
| Python | `fail_under = 100` in `pyproject.toml`, in ci.yml's `python` job. `pragma: no cover` excuses nothing |

**Floors.** `[floor]` in `xtask/coverage.toml` holds each crate that is not at 100% to what it measured,
in whole percent, with 0.2 points or more left under the measure. A few lines run on some nights and not on
others (a test that draws at random, or races a clock), up to 0.1% of a large crate in five nightlies. At 100
there is no slack: a line that only some runs reach needs a test that always reaches it. A crate without an entry is held to 100, and so is a new one. The gate's report names
the floors that can rise: raise them in the change that adds the tests.

**On a pull request** ci.yml's job **Tests / Coverage of the change** runs `coverage new` on the counts of
the run's own test shards: no test runs twice. Three things follow:

- The shards leave out [the slow tests](https://github.com/opentidehq/opentide/blob/development/.github/AGENTS.md).
  A line that only a slow test runs needs a quick one too.
- The bindings `opentide-native` and `opentide-node` are named and not judged (`--not-measured`), since the
  Python and Node suites run them without counters. The nightly's floors hold them.
- The nightly holds every crate's floor, whatever a pull request measured.

A `[[ghost]]` entry (`crate`, `reason`) names a crate that holds only Verus ghost code, which a normal
build erases, or no code at all. It passes only while the run measures no line of the crate.

One instrumented build ([cargo-llvm-cov](https://github.com/taiki-e/cargo-llvm-cov)) is measured by
three suites: every Rust test of the workspace, the whole Python suite, since only Python calls the
functions of the PyO3 binding `opentide._native`, and the Node package's tests, for the same reason.
Only the GitLab lint tests are left out: they need binaries the job does not install and reach no Rust.
Doctests are not measured (cargo-llvm-cov needs nightly for them).

Locally, for one crate (the workflow's step "Instrumented tests" has the whole measurement):

```bash
cargo install cargo-llvm-cov --locked && rustup component add llvm-tools-preview
cargo llvm-cov nextest -p opentide-kql --lcov --output-path target/lcov.info
cargo xtask coverage new --lcov target/lcov.info --base "$(git merge-base origin/development HEAD)"
```

To see what a whole crate misses, take a nightly's report (the artifact `rust-coverage`) and check out
the commit it measured. `--measured-in` says where the tests ran:

```bash
cargo xtask coverage gate --lcov lcov.info --list opentide-kql \
  --measured-in /home/runner/work/opentide/opentide
```

A child process the tests start counts only when it exits normally: a killed process writes no
profile. The language server's test client therefore ends its server with `exit` and waits for it
(`crates/opentide-lsp/tests/common/mod.rs`); before that change the stdio tests' coverage was lost
and `opentide-lsp` measured 66.8% instead of 91.8%.

## Fuzz reach

How deep the fuzz targets reach into each crate, as lines, measured the way coverage
are (epic [#2759](https://github.com/opentidehq/opentide/issues/2759), #2763). The nightly runs it
(#2764); nothing here runs on a pull request.

| Command | What it does |
|---------|--------------|
| `cargo xtask coverage fuzz [--out DIR] [--corpus DIR] [--target NAME ...]` | Replays `opentide-fuzz`'s saved inputs under `cargo llvm-cov nextest -p opentide-fuzz --test replay` with `ARBTEST_BUDGET_MS=0` (no random input: reach must not move between runs), with `OPENTIDE_FUZZ_CORPUS` set when `--corpus` (or the variable) names a folder. It runs once for each target (`OPENTIDE_FUZZ_TARGET`) on one instrumented build, then once for all, and writes `reach.json` and `reach-by-target/<target>.json` under `--out` (default `target/fuzz-reach`) |
| `cargo xtask coverage gate --fuzz reach.json [--previous old.json]` | Holds the reach to the `[fuzz]` table of [`xtask/coverage.toml`](https://github.com/opentidehq/opentide/blob/development/xtask/coverage.toml) and prints the crates that fell |
| `cargo xtask coverage gaps --reach reach.json --suite lcov.info [--top 20]` | Per crate, the files with most lines the test suite runs and the replay does not, as Markdown for the job summary |

- **`reach.json`**: per workspace crate (the harness excluded), `lines`, `reached` and, per file,
  its lines, its reached count and the reached lines as `[first, last]` ranges. The sums are those
  of `cargo llvm-cov report --json --summary-only` for the run over all targets, which is the last
  run, so its profiles are still where `cargo llvm-cov report -p <crate>` reads them: the figure
  for a crate is that command's. The ranges come from the same run's `--lcov`, which counts
  lines a little differently (a file's ranges need not hold exactly its `reached` lines).
- **`reach-by-target/<target>.json`**: `{"version": 1, "target": "kql", "files": {"crates/opentide-kql/src/lib.rs": [[3, 4], [9, 9]]}}`:
  the lines that target's inputs run, by path from the workspace root. The nightly's summary
  counts each target's files, lines and crates from it.
- **The gate**: `[fuzz] ratchet = 2` lets a crate's reach fall at most 2 points (of its share of
  lines, compared exactly) below the previous `reach.json`; `[fuzz.floor]` gives each crate a floor
  in percent that starts at the first measured value, rounded down, and only rises: raise it in
  the change that raises the reach, never lower it. `cargo xtask fuzz-floors` fails a pull request that lowers one. A crate that has a floor, or was measured
  before, and has no line measured now fails (the replay no longer reaches it).
- **The gaps** are a set difference, per line: lines in the suite's `lcov.info` (coverage.yml
  uploads it as `rust-coverage`) that ran, minus the lines `reach.json` says the replay ran. Files
  under `tests/`, `benches/` and `examples/` and `tests.rs` files are left out; inline `mod tests`
  lines cannot be told apart in LCOV and count.

```bash
cargo xtask coverage fuzz --out target/fuzz-reach
cargo llvm-cov report -p opentide-kql --json --summary-only | jq '.data[0].totals.lines'   # reach.json's opentide-kql
cargo xtask coverage gate --fuzz target/fuzz-reach/reach.json --previous old/reach.json
```

The grown corpus is never committed: the nightly carries it as a workflow artifact and passes it
through `OPENTIDE_FUZZ_CORPUS` (`--corpus`).

## Mutation testing

Proved functions are not mutated by the nightly: a function carrying `#[verus_spec]` or
`#[verus_verify]` in a crate `xtask/verus.toml` lists is excluded by name, generated from the source
by `scripts/ci/nightly_mutants.py exclude-args` (never a hand list), because its contract is held
by the proof and a surviving mutant of its body is no bug the unit tests must kill
([#4116](https://github.com/opentidehq/opentide/issues/4116)); Verus is their oracle, in a second
nightly run of its own ([#4122](https://github.com/opentidehq/opentide/issues/4122), "The proved
code: spec gaps" below). An `external_body` function is trusted, not proved, and is mutated.

Mutation testing ran once over two whole crates, as a time-boxed experiment (#844, November
2026), to measure how strong the tests of `opentide-schema` and `opentide-workspace` are and to
find the gaps worth a test. This section is that experiment's record; the full list of surviving
mutants is [`mutants-844.txt`](mutants-844.txt). Since December 2026 the nightly runs it on each
night's new code only ([Every night](#every-night), below).

[cargo-mutants](https://mutants.rs) replaces a function body or an operator, one mutant at a time,
and runs the mutated crate's tests. A mutant is **caught** (a test failed), **missed** (every test
passed: it survived), **timeout** (counted as detected) or **unviable** (it did not build; not
counted). The **score** is detected (caught + timeout) over viable (caught + timeout + missed).

### What ran

| | |
|---|---|
| Tool | cargo-mutants 27.1.0, nextest, the settings of [`.cargo/mutants.toml`](../../.cargo/mutants.toml) |
| Crates | `opentide-schema` and `opentide-workspace`, each with its own tests only |
| Where | GitHub Actions, run 44336903971 (a branch made for it and deleted after), 32 shards |
| Time box | 105 minutes of mutation per shard (`timeout --signal=INT`), 120 per job |
| Mutants | 6,651, 208 a shard (203 in the last). The shards are contiguous slices of the files: 0 to 20 are `opentide-schema`'s (4,368), 22 to 31 `opentide-workspace`'s (2,075), and shard 21 holds the end of one and the start of the other |

**The `opentide-schema` score is partial.** Of the 32 shards, 24 finished. Six (0, 1, 4, 8, 15, 20, all `opentide-schema`) reached the time box
while building a mutant, and two (13, 14) were stopped by a runner shutdown, not the box. Every
shard of `opentide-workspace` finished; 13 of the 21 `opentide-schema`-only shards did, so its score
covers 2,704 of at least 4,368 mutants. The stopped shards' surviving mutants are still in the list below
(cargo-mutants prints each one as it finds it), but their caught and unviable counts are not known. A mutant
takes a build of the crate and a run of its tests, about 30 s on a runner, so 208 mutants a shard
is near the limit of the box.

### Scores

From the 24 shards that finished (a shard prints its counts only when it ends):

| Crate | Mutants tested | Caught | Timeout | Missed | Unviable | Score |
|---|---:|---:|---:|---:|---:|---:|
| `opentide-workspace` (shards 22 to 31: all of it but its part of shard 21) | 2,075 | 1,467 | 10 | 351 | 247 | **80.8%** |
| `opentide-schema` (13 of its 21 whole shards) | 2,704 | 2,011 | 9 | 390 | 294 | **83.8%** |
| Shard 21 (both crates) | 208 | 141 | 4 | 37 | 26 | 79.7% |

Counting every shard's surviving-mutant lines, the finished and the stopped ones: **901 survivors**,
524 in `opentide-schema` and 377 in `opentide-workspace`, and 32 timeouts.

### The survivors, triaged

cargo-mutants runs only the mutated crate's tests. Much of what these crates do is held by the
tests of the crates above them, above all the command line's snapshots (`opentide-cli`'s
`cli_snapshots`), so a survivor here is first a mutant that *this crate's* tests do not hold.

| Kind | Schema | Workspace | Verdict |
|---|---:|---:|---|
| `JsonSchema` implementations | 51 | | Held elsewhere: `cargo xtask codegen --check` compares the generated schemas, not a test of the crate |
| `IntoPyObject` implementations | 8 | | Held elsewhere: the Python suite, through `opentide._native` |
| `Display` and `Debug` implementations | 3 | 5 | Equivalent where only a debug format changes; the rest are in the gap list |
| A whole function body replaced (`vec![]`, `None`, `true`, `""`, `()`) | 158 | 113 | Gap: a function no test of the crate calls with an input that tells |
| Comparisons, `&&`/`\|\|`, `!`, match arms and guards | 234 | 212 | Gap, mostly: a branch no test takes both ways |
| Arithmetic and shifts (`+` to `*`, `-` to `/`, a unary `-` deleted) | 68 | 42 | Gap or equivalent: many are positions and lengths the snapshots hold |
| A struct literal's field deleted | 2 | 5 | Gap: a default no test tells from the value |
| **Total** | **524** | **377** | |

The largest files: `opentide-workspace`'s `validate/mod.rs` (102), `validate/objects.rs` (54),
`fs.rs` (35), `validate/annotate.rs` (26) and `lint/mod.rs` (25); `opentide-schema`'s `python.rs`
(53, the PyO3 surface, held by the Python suite), `harfanglab/yara.rs` (43), `generate/schema.rs`
(38) and `configuration/types.rs` (34).

Fixed in #844: **23 survivors**, each killed by a test that fails with the mutant (checked by a
cargo-mutants run on the functions, and by hand):

- `Context::error_count -> 0` (`opentide-schema`'s `from_node.rs`): with it, a model's
  `mode="after"` validator ran on a model whose fields had already failed, and reported a second
  error. `an_after_validator_waits_for_the_fields`.
- 22 in `opentide-workspace`'s `validate/mod.rs`, the checks a user sees, which only the command
  line's snapshots held (tests in `crates/opentide-workspace/tests/validate.rs`):
  - the cross-rule name checks (`title_duplicates`, `exabeam_names`, `name_duplicates`: Graylog
    titles, Exabeam names, Google SecOps rule names), each finding on its own rule's file;
  - `Check::name` and `Check::parse`, `Validation::exit_code` and `checks_json`;
  - `compile_findings` and `nearest_key_line`: a compiler's refusal at its block, at a key the
    block lacks and at a key it has.

The other survivors are listed in [`mutants-844.txt`](mutants-844.txt); the 819 that are neither
killed here nor held elsewhere were followed by file in
[#1614](https://github.com/opentidehq/opentide/issues/1614). That issue answered every one of them
with a test, a reason, or a note that the code is gone (the sections below).

### Re-run for #1614 (2026-12-02)

The code moved a lot after #844, so [#1614](https://github.com/opentidehq/opentide/issues/1614)
started again from `development` (`fcd706c`, cargo-mutants 27.1.0, `--in-place --cap-lints false
--timeout 90`, `opentide-workspace`'s own tests, 4 cores, about 30 s a mutant). A whole crate does not fit
that budget, so it ran what the issue puts first, `opentide-workspace`'s `validate/`:

| Run | Mutants tested | Caught | Missed | Unviable | Score |
|---|---:|---:|---:|---:|---:|
| `validate/scope.rs`, `states.rs`, `names.rs`, whole (160) | 160 | 143 | 10 | 7 | 93.5% |
| The functions of `validate/mod.rs`, `objects.rs` and `annotate.rs` that survived in #844 (stopped after 109 of 401: the first third of the filter's order) | 109 | 102 | 6 | 1 | 94.4% |
| **Both** | **269** | **245** | **16** | **8** | **93.9%** |
| Check run, the functions the new tests touch (after them) | 63 | 60 | 3 | 0 | 95.2% |

Of the 16 survivors, **11 are killed** by tests that fail with the mutant, and **5 are equivalent**, each with
its reason in [`mutants-844.txt`](mutants-844.txt). A second run over the functions the tests touched (63
mutants: 60 caught, 3 missed) found nothing else to kill: its three survivors are equivalent too.

- Killed: `Scope::has_filter`, `has_file_targets` and `object_types`, a bare `--file` name selecting only
  files of that name, the `.`/empty target, a folder named like a shard, a linked folder under the state
  folder, and `plugin_blocks`'s ownership and replacement tests: unit and integration tests in
  `validate/scope.rs`, `validate/states.rs` and `tests/validate.rs`. `workers` (a core count the runner's
  machine decides) is now `workers_on(cores, items)`, which a test gives each case.
- Equivalent: `Scope::full` (it is `default()`), `Scope::has_filter`'s `&&` (a narrowed scope always holds
  a target or a type), `Scope::names_path`'s `<=` (both branches are the set's membership),
  `id_uniqueness`'s second `||` (the row and the row it repeats share a UUID), `plugin_blocks`'s code test
  (no other issue code is reported at a plugin platform's block), and, from the second run, `validate`'s
  `memo: None` and `stop: None` (each does nothing without the other).

The old list reproduced: every #844 survivor of these functions that the re-run reached survived again,
with one exception (`scan`'s `>` to `<`, since held by another test), so the list's per-file counts in
[#1614](https://github.com/opentidehq/opentide/issues/1614) held for the files it had not reached. The
sections below reach them all: the platform models, then the rest of both crates.

### The platform models (#1614, 2026-12-03)

The second section of [#1614](https://github.com/opentidehq/opentide/issues/1614),
`opentide-schema`'s platform models (`src/objects/platform/`), had 181 #844 survivors that no other suite
holds (11 more are `JsonSchema` implementations, which `cargo xtask codegen --check` holds). The
re-run matched each one to today's code by file and description, since the line numbers moved, and ran every
mutant with a matching description: 219 mutants (cargo-mutants 27.1.0, `--in-place --cap-lints false --timeout 120`,
4 cores, about 60 s a mutant), with the tests the change adds. The first 188 ran with the
crate's unit tests and its `graylog` and `google_secops` integration tests; the other 28, every
survivor, and three mutants found under a new function name ran with all of its tests. Two independent
reviews after the merge found that matching by description is not enough: it missed mutants whose code
had only moved to another function since #844, and it took a different operator left in the old
function for the one that moved. Every line was then traced through its source text at the #844 run's
commit (`8d8e77f`) to the mutant at the same place today; the 13 mutants that had not run there ran
under their new names (the record's 12 moved lines, and the other operator of `14 * 1440`), and the
next changes killed them:

| Run | Mutants tested | Caught | Timeout | Missed | Unviable | Score |
|---|---:|---:|---:|---:|---:|---:|
| The functions of the 181 survivors, with #2571's tests | 219 | 203 | 3 | 12 | 1 | 94.5% |
| After the three tests the run asked for | 219 | 206 | 3 | 9 | 1 | 95.9% |
| The moved mutants at today's place, after the reviews' tests | 13 | 13 | 0 | 0 | 0 | 100% |

Of the 181 lines, **169 are killed**, **9 are equivalent** and **3 are gone**:

- Killed: tests in each platform's own module (`bitdefender`, `harfanglab/yara.rs`, `graylog/`,
  `google_secops/`, `sysdig`, `exabeam`, `sentinel`, `sentinel_one`, `elastic`, `datadog`, `deprecation`,
  `falco_text`) and in `tests/graylog.rs` and `tests/google_secops.rs`. YARA's
  `blank` is held by an exact table of comments, strings and regular expressions; the Bitdefender
  checks and the YARA-L meta by tables of each relation, severity and value; Graylog's condition by its
  depth limit on both sides of the cap. Twelve lines moved to another function since #844 and are held
  there (the line says where): the YARA-L window bounds, empty `group_by` and sliding direction
  (`match_window_findings`, `match_group_by`, `match_pivot`), Elastic's `new_terms` and
  `machine_learning` keys (`type_block_codes`), the Exabeam name length (`NameTable::findings`),
  Graylog's error range (`scan`) and `TreatAsThreat`'s `"Suspicious"` (now an arm of `from_node`).
- Equivalent, each with its reason in [`mutants-844.txt`](mutants-844.txt): the five `legacy_keys` and
  `fill_legacy_keys` mutants (every `LEGACY_KEYS` list is empty, so they are unreachable until a platform
  declares a legacy key), Bitdefender's `scalar_text` Int arm,
  `values`' `any` guard and `action_scope_findings`' filter (each reads only what the
  checks before it let through), and YARA-L's `scalar_text` Bool arm (`repr::node` writes a boolean the same way).
- Gone: three mutants whose code no longer exists in any function: `first_paths` (replaced by a
  comparison of positions), `tokenize`'s loop bound (now a `while let`) and `required`'s `"splunk"` arm
  (now an exhaustive match on `PlatformId`, where deleting an arm does not compile).

### The rest of the record (#1614, 2026-12-03)

The other sections of [#1614](https://github.com/opentidehq/opentide/issues/1614) ran the same way.
Each record line was traced through its source text at `8d8e77f` to the mutant at the same place
today. That mutant then ran with cargo-mutants 27.1.0 (`--in-place --cap-lints false --timeout
120`), together with the tests the change adds. Every survivor was then killed by a test or explained.

Each change also had an independent review. It re-ran a sample of the kills, traced every line marked
"gone" back to `8d8e77f`, and tried to build an input that tells each "equivalent" mutant from the
code. These reviews found mutants marked equivalent or gone that a test can tell apart, and each is
now killed:
- [#2574]: `alias_anchor`'s `+ 1`, through an empty signature under an aliased Bitdefender block.
- [#2577]: `editor_findings`' `cwd`, reachable through the public `lint_file`; `write_atomically`'s
  first guard (`ENAMETOOLONG`); `text_fields`' indent.
- [#2578]: seven of the TOML reader's depth bounds. toml_edit's own limit of 80 applies to each
  dotted key and inline nesting separately, so a document still reaches `MAX_DEPTH`.

| Section | Lines | Killed | Equivalent | Platform-only | Gone | First run: missed of tested | After the change's tests |
|---|---:|---:|---:|---:|---:|---|---|
| `opentide-workspace` `validate/`, beyond the first re-run ([#2574]) | 154 | 139 | 1 | 1 (wasm) | 13 | 28 of 141 | the 2 explained |
| `opentide-workspace`, every other file ([#2577]) | 186 | 149 | 11 | 26 (24 Windows, 2 wasm) | 0 | 45 of 184 (2 timeouts caught) | the 11 equivalents, the 26 platform-only, and `list_item_label` (now the code, [#2573]) |
| `opentide-schema` `generate/` and `python.rs` ([#2576]) | 146 | 100 | 4 | 0 | 42 | 41 of 120 | the 4 equivalents |
| `opentide-schema`, every other file ([#2578]) | 137 | 121 | 14 | 0 | 2 | 23 of 160 (16 delete-field mutants outside the record included) | the 14 equivalents |

The whole record now reads, over its 905 lines:

| Killed | Equivalent | Platform-only | Gone | Already held by the re-run | Held elsewhere |
|---:|---:|---:|---:|---:|---:|
| 712 (23 in #844, 689 in #1614) | 46 | 27 | 60 | 1 | 59 |

- **Bugs.** Three mutants were bugs, not test gaps, and their fixes are in the code:
  - a placeholder in a compact YAML list was labelled after the wrong key ([#2573]);
  - an absolute path was written `//ws` in messages ([#2575]);
  - a Windows drive or share was written with mixed separators, `C:/\/ws` ([#2579], from #2575's review).
- **Platform-only.** These lines are compiled only for Windows or for `wasm32`, so no Linux run builds
  them. A Windows line names the test that holds it on the Windows nightly; no mutation run has
  verified those tests. A line with no test says why: timing, or a mutant that does not compile there.
- **Gone.** The code no longer exists in any function, for these reasons:
  - [#2574]: `model_codes`' scan of the message text, which #2471 replaced with `SchemaError::codes`.
  - [#2576], 17 lines: the deprecation shims that #2511 removed.
  - [#2576], 25 lines: `python.rs`'s return-value mutants, which no longer compile. `PyResult` is an
    alias cargo-mutants does not read as a `Result`. #844 built `opentide-schema` without its
    `python` feature, so those mutants never compiled.
  - [#2578]: `configurations_directory`'s slice, which `rsplit_once` and `trim_end_matches` replaced.
- **Held elsewhere** and not annotated, as #1614 scoped them: the 51 `JsonSchema` implementations
  (`cargo xtask codegen --check`) and the 8 `IntoPyObject` ones (the Python suite; three of
  `python.rs`'s moved lines were killed there too, in `tests/test_models/test_native_models.py`).

[#2573]: https://github.com/opentidehq/opentide/pull/2573
[#2574]: https://github.com/opentidehq/opentide/pull/2574
[#2575]: https://github.com/opentidehq/opentide/pull/2575
[#2576]: https://github.com/opentidehq/opentide/pull/2576
[#2577]: https://github.com/opentidehq/opentide/pull/2577
[#2578]: https://github.com/opentidehq/opentide/pull/2578
[#2579]: https://github.com/opentidehq/opentide/pull/2579

### Running it again

By hand, for a crate or for what a change touches (settings in `.cargo/mutants.toml`):

```bash
export CARGO_TARGET_DIR=<a target pool that holds the workspace's build>
cargo mutants -p opentide-workspace --in-place --cap-lints false
git diff origin/development... > /tmp/change.diff
cargo mutants -p opentide-workspace --in-place --cap-lints false --in-diff /tmp/change.diff
```

`--in-place` mutates the checkout (leave it alone until the run ends: cargo-mutants restores each
file) and builds in `CARGO_TARGET_DIR`; `--cap-lints false` keeps the build's own flags. Together they
reuse a warm build; without them, cargo-mutants copies the tree and builds the workspace from
scratch. A whole crate takes hours; `--shard k/n` splits it, `-f <file>` and `-F <regex>` narrow it.

A pull request runs no mutation testing (since 2026-12-12): the nightly mutates each night's diff
([`mutants`](../../.agents/skills/mutants/SKILL.md) section 6).

### Every night

[`mutants.yml`](../../.github/workflows/mutants.yml), on a schedule of its own (21:41 UTC) and through
[`scripts/ci/nightly_mutants.py`](../../scripts/ci/nightly_mutants.py), runs cargo-mutants on the
Rust lines that changed since the commit the last night tested, never on the whole workspace, and
never on a pull request or a push: mutation testing costs runner-hours (1 to 120 s a mutant), and a
day's merges bring thousands of mutants (5,064 in the 24 hours to 2026-12-03).

- **The window.** The report leaves the commit it tested as the `mutants-state` artifact (kept
  90 days); the next night's plan diffs from it (`git diff -M <base> <head> -- '*.rs'`, then
  `cargo mutants --list --in-diff`). A night that did not run, or none of whose shards reported, or
  whose issues GitHub refused, leaves no gap: the base stays where it was, and the next window covers
  both nights. A state that exists but cannot be read fails the
  plan rather than falling back. Without any state (the first night, or 90 days without a run),
  the base is the last commit a day before the head.
- **Whole files, the newest code first, and none forgotten.** A night has room for about 1,000 minutes
  of mutants, and a busy day brings five times that. So the plan takes the files that fit, each
  whole: those that changed since the last night first, the cheapest first, then the carried ones, the
  oldest first. After four days a carried file goes ahead of all of these, the largest first, in half
  the shards: behind the night's small files it would never fit, and with every shard a busy week's
  files would keep the nights from all new code. A file's mutants are then all tested at once, while its author remembers it. Before 2026-12-23 every
  file got a random part of its mutants, and most files came back night after night: 14% of
  December's new mutants were tested.
- **Sharded by cost, time-boxed, in parallel.** A mutant's cost depends on its package: about
  5 s in `opentide-core`, 35 s in the analysis or the connectors, 77 s in `opentide-cli` (run
  47460346599, whose shard 1 drew `opentide-cli` mutants by count and reached a sixth of them).
  So the plan estimates each package's time from its seconds per mutant (the last report's
  measurements in `mutants-state`'s `costs`, else the seeds in `nightly_mutants.py`, 40 s for a
  package nothing measured) and cuts shards of at most 72 minutes of mutants: the 100-minute box,
  less 15 for the build and the baseline, less 15% for the estimate's error. A package over that
  gets shards of its own (`--package P --shard k/n`); the others share shards, largest first
  (`--package A --package B`, which also keeps a slow package's build out of their baseline). At
  most 16 shards, all at once; only a single file
  that needs more than all of them makes them longer, and the plan's summary names it. `shards.json` in the
  plan's artifact holds each shard's packages and estimate; the report's summary sets each
  estimate against the time the shard took, and the report folds the night's seconds per mutant
  into `costs` (a package's earlier cost weighing as at most 100 mutants, so a change shows within
  days). Each shard runs `cargo mutants --in-place --in-diff ... <its packages and part> --shuffle`
  under `timeout --signal=INT` for 100 minutes, which keeps what it tested; `--shuffle` makes that
  a random sample, not the start of the list. Generated code (each grammar's `src/generated/`, the
  binding's models) is excluded in `.cargo/mutants.toml`.
- **What a night did not finish is carried.** The state lists each file that did not fit
  (`deferred.json`) and each with a planned mutant no shard tested (`planned.json`: the box ended,
  or its shard was lost), with the base it was diffed from; the next night diffs that file from
  that base again, under its new name if it was renamed. One lost shard costs its own files only.
  A file is dropped only when it is gone. After 7 days it is late: it gives way to the others, takes
  the room a quiet night leaves, and the night's report names it. A night with late files and no
  finding files them only when no report is open.
- **One report a run, of new survivors only.** A survivor in code the Linux test build leaves out (under a
  `cfg` for another platform, `not(test)` or a feature off by default, or a module declared under
  one; code under `cfg(test)` is compiled by the unit tests, so it counts) is listed in the run's
  summary, not filed: no Linux test can catch it. Every other survivor has a key: its file,
  function and description, not its line, so a later edit above it does not make it new, and
  twins (one `==` twice in a function) told apart by their order among all of the file's
  mutants, not the night's. Each issue labelled `mutants` carries its survivors' keys in a hidden
  marker. A survivor whose key an issue holds, open or closed, is never filed again; closing an
  issue as equivalent keeps it closed. The new ones are one issue, "Mutation testing report <date>",
  by file and function, each file with the pull requests that wrote the lines (`git blame`, the
  squash merge's `(#N)`): survivors of one function often have one cause, and until 2026-12-25 an
  issue per pull request made ten or twelve of a night. Past 300 the report says to check the run
  first, as a broken one is likelier than that many gaps. An issue has room for over 300 rows and
  holds the keys of those it lists alone: the files of the others are carried, and the next night
  reports them. The report also names each test that failed the unmutated baseline and passed on a
  re-run. It is closed once every row has its answer; the next run that finds something opens a new
  one. One report runs at a time.
- **A runner shutdown is a memory or disk loss, not the time box.** "The runner has received a
  shutdown signal" in a shard's log, with cargo-mutants' `ERROR interrupted`, is the runner's agent
  dying (out of memory, out of disk), and the upload step never runs, so that shard's outcomes are
  gone and the report carries its files to the next night. It
  happened in #844's run (shards 13 and 14) and on 2026-12-05 (run 47460346599, shard 9, 30
  minutes in). The cause found: a mutant that loops while allocating. `run_of_tables ->
  Some(0)` in `opentide-schema`'s `configuration/merge.rs` grows its test process by about 200 MB a
  second, and with eight tests at once (`NEXTEST_TEST_THREADS`) the runner's 16 GB last seconds.
  So each test process runs under an **address-space cap** (`MUTANTS_TEST_AS_MB`, 2048): the
  shard passes `--cargo-test-arg=--profile=mutants`, and nextest's `mutants` profile
  ([`.config/nextest.toml`](../../.config/nextest.toml)) wraps every test in
  [`scripts/ci/mutants-test-wrapper.sh`](../../scripts/ci/mutants-test-wrapper.sh) (`prlimit --as`).
  A runaway allocation fails, its test fails, and the mutant is **caught** in seconds. This cap
  wraps the tests only; the whole workspace's tests
  (7,221) pass under it but one, `opentide-lucene`'s million-field long run (2.8 GB of address
  space), which has a larger cap of its own in the profile. The baseline runs under the cap too,
  so a test that needs more fails the baseline and with it the whole shard: run
  `cargo nextest run --workspace --profile mutants` with `MUTANTS_TEST_AS_MB=2048` when a test
  grows, and raise a cap only with the worst case, eight times it, in view of the runner's
  memory. **The compiler has a cap of its own** (`MUTANTS_RUSTC_AS_MB`, 6144,
  [`scripts/ci/mutants-rustc-wrapper.sh`](../../scripts/ci/mutants-rustc-wrapper.sh), which the
  shard sets as `RUSTC_WRAPPER`): a mutated `const fn` can loop while rustc evaluates it, and
  `cap_lints` turns the lint that would stop it (`long_running_const_eval`) into a warning. Run
  50943077015's shard 7 died of `replace += with *= in SyntaxKind::set` twice, the second time on a
  re-run. Capped, the build fails and the mutant is **unviable**. A loop that
  allocates little never meets the cap, so a mutant's build also has ten minutes
  (`--build-timeout 600`; it counts as a timeout, so as detected). The largest ordinary rustc,
  `opentide-cli`'s unit tests, takes about 4.5 GiB; one that outgrows the cap fails the baseline's
  build (`cargo mutants exited 4`), so raise the cap then. The weekly replay
  (`engine-fuzz-weekly.yml`) has the same two limits. The time limit alone would not do:
  `opentide-cli`'s ordinary rebuilds take up to 206 s, longer than the runner lasted. The shard also prints every outcome (`--caught --unviable`: a lost shard's log names
  what it tested, and the mutant after the last line was the one in flight), a memory and disk
  line every five minutes, and the free space before and after the same clean-up of the image
  `coverage.yml` does.
- **Never a failure for a survivor.** cargo-mutants' missed (2) and timeout (3) exits and
  the time box's (124, or 137 for its kill) are a shard's success; only another exit (a build or
  baseline failure) fails it.
- **Only development's nights file issues and move the base.** Run workflow on mutants.yml on
  another branch tests and summarises, and files nothing.

An issue's mutant is closed by a test that fails on it, or as equivalent with the reason (an
`exclude_re` in `.cargo/mutants.toml` keeps a recurring one out; `#[mutants::skip]` does not compile
here, as the workspace has no `mutants` dependency). The working loop is the
[`mutants`](../../.agents/skills/mutants/SKILL.md) skill.

### The proved code: spec gaps

A function Verus proves has a contract, and the proof says the code meets it. It does not say the
contract is *enough*: a contract that says too little (an `ensures` that drops the result's value,
a loop `invariant` weaker than the loop needs, a `requires` that is never used) lets a wrong body
verify. Mutation testing finds that, with Verus as the oracle instead of the unit tests (#4122): a
mutant of a proved function that **still verifies and still passes the package's tests** is a
**spec gap**, and the contract (or a test) is missing the thing the mutant changed.

`mutants.yml` runs it beside the tests' night, in the same jobs (the matrix's kind `spec`), with the
same time boxes, shards and packing, and a base of its own (`nightly_mutants.py plan
--kind spec`, `report --kind spec`):

- **What is mutated.** Exactly the functions the tests' night leaves out: `exclude-args --select`
  prints the same patterns the exclusion generator writes as `--re` instead of `--exclude-re`, read
  from the sources (`#[verus_spec]`, `#[verus_verify]`, an `impl` that carries it, never
  `external_body`). Code inside `verus!` is a macro and is not mutated. With nothing proved, the
  plan lists nothing: an empty `--re` would select every mutant. cargo-mutants (27.1.0) holds a
  deleted struct field (`delete field x from struct S expression in f`) to neither argument, so the
  plan and the report of both nights read the patterns on its list again (`in_the_night`).
- **The oracle.** cargo-mutants' test command is `$CARGO` (cargo-mutants runs `cargo-mutants mutants`
  itself, not as a `cargo` subcommand, so it can be set): `scripts/ci/mutants-spec-cargo.sh` passes
  every build to cargo, and for the test phase first runs `cargo run -p xtask-verus -- -p <crate>`
  (the proof of the mutated crate, on the mutated tree, in place) and only then the nextest run.
  A mutant that fails to verify is *caught* (by the proof); one that verifies runs the tests, and
  one the tests also pass is *missed*, a spec gap. The baseline is the same two steps on the
  unmutated tree, so a crate that does not verify fails the shard, as any failing baseline does.
  A proof that *could not run* (Verus did not start or did not finish, a crate with no proof)
  catches nothing: `xtask-verus` exits 1 only when cargo counts errors in the crate's own code, the
  shard is red with status 70 and its window is tested again the next night.
- **What a night costs.** A mutant's seconds are its crate's proof (`[seconds]` in
  `tests/bench/verus.toml`) plus the crate's tests (the seeds above), so a spec-gap shard holds
  fewer mutants than a tests' one; the plan measures them as the other night does
  (`spec-gaps-state` carries the costs and the files the box did not reach).
- **The issue.** The night's one report, whose first part, "Proved code", lists the gaps, and whose
  title counts them ("2 proved-code gaps in 1 file"). `report` leaves each kind's findings and
  `nightly_mutants.py file` files both. A release whose scope is locked still takes a report with a
  gap (`run_report.py`). The gaps have a hidden marker of their own (`spec-gap-keys`: a spec gap and a tests' survivor of the same line are two
  findings) and a command that reruns it (`mutants-spec-cargo.sh` as `$CARGO`).
- **Answering one.** Strengthen the contract until the mutant no longer verifies (the result's
  value in `ensures`, a loop `invariant` that pins the state, a `requires` the change breaks), or
  add the test that fails on it, or show it equivalent with the reason (an `exclude_re` in
  `.cargo/mutants.toml`). Then run it again, by hand, with the issue's command, and expect the
  mutant caught.

Equivalent mutants are likelier here than in the tests' night: a proof can be indifferent to a
change that the tests also cannot see (an index into a spec-only view, a counter a `ghost` block
reads). They are triaged the same way, by a reason in the issue.

### Every week: the replay's own score

The nightly asks whether a package's unit tests notice a change. `engine-fuzz-weekly.yml` (#2783)
asks the same of the fuzz replay alone: cargo-mutants mutates a sample of each parser crate (at most
30 mutants a crate, drawn by the ISO week, `--shuffle`d, in shards packed as the nightly's, after a
canary mutant the replay must catch) and judges each by
`cargo nextest run -p opentide-fuzz --test replay` over the saved inputs and the nightly's corpus. A
survivor is code the replay reaches without noticing a change, or does not reach. The report lists them
and files the new ones as one issue, labelled `fuzz-mutants` (the keys of the nightly's
`mutants` issues are other gaps, so the two never hide each other); an issue is answered as a
`mutants` one is, with an input or an oracle in the replay in place of a unit test. cargo-mutants'
`--test-package` judges the mutants but not its baseline, so the workflow runs the replay on the
unmutated tree first and skips the other (`--baseline skip`).

The sample leaves out what no target can reach, since a mutant there only ever survives and its row
comes back every week (#3604): code under a `cfg` the replay's build drops (it builds the crate as a
plain dependency, so `#[cfg(test)]` statements inside a function are left out and
`#[cfg(not(test))]` code is kept; cargo-mutants skips `#[cfg(test)]` items itself), and the list
`UNREACHED` in `scripts/ci/weekly_fuzz.py`: `opentide-parse`'s `conformance.rs` and the crates'
`debug_*` helpers that only their tests and the corpus gate call, each entry a file and its
functions with the reason. A helper a target calls stays (the `gate` check's `debug_kinds`, each
`debug_lex` and `debug_roundtrip`, and `debug_tree` under Kibana KQL's `debug_parse`); the tests
fail on an entry a non-test caller in another crate reaches. The nightly still mutates all of it,
judged by the crate's own tests.

### Where the survivors came from, and the two answers (2026-12-08)

By 2026-12-08 the nightly had filed 771 survivors in its `mutants` issues. 433 (56%) were in
`opentide-fuzz`, and 258 of those in its generators (`src/generate/`), where 136 were a deleted
`match` arm or a guard set to `true` or `false`: a generator's choice between alternatives, which
no test of its output notices, since without the arm the draw falls to the wildcard and still
writes a valid query. The other half of the night's issues came from pull requests that had not
run cargo-mutants on their diff, though the definition of done asked for it: none of the four
behind #3240 to #3243 had.

- **Generators: `choose!`, `dispatch!` and a census.** `crates/opentide-fuzz/src/generate/choose.rs`
  makes a choice from the same bytes as the `match` it replaces and records, in test builds, which
  alternative each site took and how each guard went. One census test per generator file draws a
  range of seeds and fails on an alternative never taken, a guard never seen both holding and
  failing, or a site never reached, naming the line: every choice of the file is held by one
  deterministic test, where a shape test per arm held one. A test of the crate fails a file of
  `generate/` that chooses without a census. cargo-mutants does not
  mutate a macro's arguments, so an arm stays a `format!` or a call and any logic moves to a named
  function, which is mutated as before. A conversion keeps the generator's output byte for byte
  (a digest of a few thousand outputs per stack or dialect, before and after), so every saved seed
  and regression replays as it did. `generate/query/esql.rs` was first: its 16 sites became
  `choose!` and its command dispatch `dispatch!`, from 201 mutants to 154, none of them an arm or
  a guard: 110 from the code as it was, and 44 new ones, a body replaced in each of the 22
  functions its arms moved to, all 44 caught.
- **Pull requests: no counts line (since 2026-12-12).** A step of `PR gate` once failed a pull
  request that changed mutated Rust without a `cargo mutants --in-diff` counts line. The runs it
  asked for, sharded across agent sessions for the CLI and the connectors, held merges back for
  hours, so it was removed: the nightly mutates every night's diff and files what survives.

### What is mutated: the census's digest and the oracles (2026-12-09)

The night after the generators moved to `choose!` (#3291) filed 27 survivors, 26 in
`opentide-fuzz`: 16 in the generators, 10 in the fuzz targets. The generators' rows were no longer
arms or guards but what the conversion moved into named functions: a body replaced
(`interval_term` → `String::new()`, `call_stage` → `"xyzzy"`, `is_any` → `true`) and operators
(`collect`'s `||`, `predicate`'s `+`). The census saw each reached; nothing read what it wrote.
Over the 42 `mutants` issues filed by then, `opentide-fuzz` held about 460 of 760 rows: 274 in the
generators and about 150 in the targets and `oracles.rs`.

- **The census pins what its draws write.** Each census hands every output to
  `Written::add` and pins the digest (FNV-1a over each text's length and bytes, the same on every
  platform). A mutant that changes any text the draws write fails it, whether or not another test
  reads that text, in the generator's own functions and in every helper it calls. The 16
  generator rows of #3291, run against the 18 censuses alone: 10 caught. The other 6 were rules
  over the catalogue that today's catalogue never tests (Falco's `bare` filter, YARA's member
  walk, YARA-L's arity): each is now a function with a test on crafted input, and `is_any`, true
  of every type, is gone (the digests unchanged). Run again with those tests: 0 missed (71 mutants
  of the four files' functions in question, 27 of the YARA walk alone). It costs nothing:
  the censuses already drew those texts (0.8 s for all 18). An intended change to a generator's
  output fails the census too, with the digest to pin, and the pull request says the output
  changed. The fixtures the generators' pools compile in are `-text`, so a Windows checkout writes
  the same texts.
- **The fuzz crates and `xtask`'s tools are not mutated** (`.cargo/mutants.toml`'s
  `exclude_globs`); `xtask`'s gates are, since a weak one passes unseen. The rest never ships. The targets and `oracles.rs` went first: an oracle is a test, so a mutant that weakens
  it (`editor_check` → `()`, a reach mark's `>` → `>=`) behaves as the oracle does while the engine
  is right, and the answers to such rows fed each check one made-up observation. An oracle is held
  by its review and by the faults the fuzzer finds, a generator by its census. The rest followed on
  2026-12-23: 656 of December's 1,827 listed survivors were in code that never ships.
  `opentide-cassette` stays, since it keeps secrets out of recordings.

## Parity dashboard (retired)

The dashboard (`cargo xtask parity dashboard`, `docs/internal/parity.md`, the `parity` workflow)
tabled, per command, which engine ran it and how its compare run stood against the Python oracle.
UC-6.2 ([#841](https://github.com/opentidehq/opentide/issues/841)) made the Rust core the only
engine, so every row would have read the same: it was retired with the Python implementation.
What it summarised is CI's `Golden compare` job (`cargo xtask golden check --engine rust`): every
golden case against the oracle's recording, through the approved-diffs ledger. That job, the recordings and the
ledger were retired in turn ([#1142](https://github.com/opentidehq/opentide/issues/1142)): the CLI's
Rust-owned snapshots hold its behaviour.
