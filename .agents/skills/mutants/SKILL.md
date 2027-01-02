---
name: mutants
description: Mutation testing of opentide's Rust with cargo-mutants - what a mutant, a survivor and the score are, the settings in .cargo/mutants.toml, running it by hand on a file, a function or a diff (in place, on a warm target pool), how the nightly plans, shards, time-boxes and reports each night's new code, and how to answer an issue labelled mutants - kill each survivor with a test in the mutated package, or show it is equivalent, gone or platform-only - and prove it with a second run. Use when a mutants issue is assigned, when the nightly's mutants jobs or scripts/ci/nightly_mutants.py change, or when writing tests that a mutant would break. Pull requests run none (nightly only).
license: EUPL-1.2
metadata:
  author: opentidehq
---

# cargo-mutants: do the tests notice?

Coverage says which lines the tests run. [cargo-mutants](https://mutants.rs) says whether the tests
would **notice** those lines changing: it makes one small change at a time (a *mutant*), rebuilds,
and runs the tests. If every test still passes, the mutant **survived**, and the code it changed is
code no test holds. The method, the history (#844's experiment, #1614's clean-up) and the nightly
are recorded in [`docs/internal/test-strength.md`](../../../docs/internal/test-strength.md); this
skill is the working loop.

## 1. Words

| Outcome | Meaning | Counts as |
|---|---|---|
| **caught** | a test failed with the mutant | detected |
| **timeout** | the tests, or the build (ten minutes in the nightly), ran past the time limit (a loop that no longer ends) | detected |
| **missed** | the build passed and every test passed: a **survivor** | not detected |
| **unviable** | the mutant does not build | not counted |

**Score** = (caught + timeout) / (caught + timeout + missed). The workspace's record so far: 80.8% to
83.8% on #844's first whole-crate run, 93.9% to 100% after the tests #1614 added.

What it mutates (cargo-mutants 27.1.0, pinned in `mutants.yml`):

- **Return values.** A whole body replaced by a value of its type: `()`, `0`/`1`/`-1`, `true`/`false`,
  `String::new()`/`"xyzzy".into()`, `None`/`Some(..)`, `Ok(..)`, `vec![]`, `Default::default()`.
- **Binary operators.** `==`↔`!=`, `&&`↔`||`; `<` to `==`, `>`, `<=` and `>` to `==`, `<`, `>=` (and
  `<=`, `>=` likewise); `+` to `-`/`*`, `-` to `+`/`/`, `*` to `+`/`/`, bit operators and shifts, and
  the compound assignments.
- **Unary operators.** `!x` and `-x` lose their `!` or `-` ("delete !").
- **Match arms.** An arm is deleted when a wildcard arm would take its input.
- **Match guards.** A guard is replaced with `true` and with `false`.
- **Struct literals.** A field is deleted from a literal that has any `..base` (`..Default::default()`,
  `..Self::warning(..)`).

Items under `#[cfg(test)]`, `#[test]` functions and `unsafe` functions are never mutated. Generated
code is excluded in [`.cargo/mutants.toml`](../../../.cargo/mutants.toml).

## 2. The settings

[`.cargo/mutants.toml`](../../../.cargo/mutants.toml) applies to every run, by hand or nightly:

- `test_tool = "nextest"`: **doctests are not run**, so a mutant that only a doctest catches is
  reported missed. Hold behaviour in a unit or integration test.
- `additional_cargo_args = ["--locked"]`.
- `cap_lints = true`: a mutant that only trips a lint (an unused variable) still builds and is tested.
- `exclude_globs`: each grammar's `src/generated/` and the binding's generated models, the fuzz
  crates and `xtask`'s tools ("What is not mutated" below). The nightly's plan reads this list too: a night
  whose diff touches only excluded Rust tests nothing.
- `exclude_re`: mutants no Linux test can observe, each with its reason (`paths::prefix_of`, see
  "Platform-only" below).

**What is not mutated, and why.** The fuzz crates (`opentide-fuzz`, `opentide-fuzz-engine`) and
`xtask` never ship: a survivor there says only that a tool's tests are weak, and 36% of December
2026's rows were theirs. `xtask`'s gates stay in (`unsafe_gate.rs`, `fuzz_floors.rs`, `layers.rs`):
a weak gate passes, and nobody sees it. The settings name each file of `xtask` left out, so a new one
is mutated. `opentide-cassette` does not ship either, but it keeps secrets out of
recordings, so it stays. A fuzz oracle is a test, held by its review (what bug does each check
catch?) and by the faults the fuzzer finds; a generator's choices are held by its census (habit 6).
Exclude nothing else this way without the same argument, in review.

**Only the mutated package's tests run.** A mutant in `opentide-schema` is tested by
`opentide-schema`'s own tests, not by the command line's snapshots and not by the Python suite. A test that
kills it belongs in the package that holds the code. This is the most common reason a survivor is a
real gap even though "the CLI tests cover it".

## 3. Running it by hand

Install the pinned version once (a prebuilt binary when there is one):

```bash
cargo binstall -y cargo-mutants@27.1.0 || cargo install --locked cargo-mutants@27.1.0
cargo binstall -y cargo-nextest || cargo install --locked cargo-nextest   # test_tool = "nextest"
```

Without `cargo-nextest` the baseline fails. `--test-tool cargo` is the fallback (it runs doctests
too, so its counts can differ from the nightly's).

Run it **in place**, on a warm target pool ([`rust`](../rust/SKILL.md), "worktrees and target
pools"):

```bash
export CARGO_TARGET_DIR=<the pool that holds this worktree's build>
# What would run (fast: reads the source only)
cargo mutants --list -p opentide-schema -f crates/opentide-schema/src/configuration/merge.rs
# One file, narrowed to functions by name (a regex on the mutant's full name)
cargo mutants --in-place --cap-lints false -p opentide-schema \
  -f crates/opentide-schema/src/configuration/merge.rs -F 'merge_values|run_of_tables'
# What a branch changed, less what the nightly leaves out (proved functions)
scripts/mutants-check.sh --list
scripts/mutants-check.sh -p opentide-workspace
```

- `--in-place` mutates the checkout itself and builds in `CARGO_TARGET_DIR`. With `--cap-lints false`
  the build keeps the pool's `RUSTFLAGS`, so a warm pool rebuilds only the mutated crate: 30 s to a few
  minutes a mutant on a 4-core runner. `opentide-cli`, the analysis and the connectors are the slow
  ones (a broad `-F` over `opentide-cli` took 37 minutes for 22 mutants), so narrow `-F` to the
  functions you touch. Without both flags, cargo-mutants copies the tree and builds the
  workspace from nothing.
- **Leave the checkout alone while it runs.** Each file is restored after its mutant. A run that is
  interrupted (Ctrl-C, a killed container, an outer `timeout`) can leave one mutated: check
  `git status` and `git grep -n 'changed by cargo-mutants'` before you commit. While a run is in
  progress the tree is dirty with one mutated file: a hook or a reminder that says "uncommitted
  changes, commit and push" is seeing the mutant. Never commit then.
- **A broad `-F` finds more than the issue lists.** Survivors outside your rows but in your files are
  worth killing in the same PR (as "found while fixing, not filed"); otherwise the nightly files them.
- `-F/--re` and `-E/--exclude-re` match the name `--list` prints (`file:line:col: replace X with
  Y in function`); `-f/--file` and `-e/--exclude` match file globs. `--shard k/n` splits a run.
  Name quirks:
  - A whole-body replacement reads `replace f -> T with X`, with no `in`: use `-F 'replace f ->'`.
  - An operator in a `const` or `static` item has no `in <fn>` suffix at all (`replace * with +`).
  - A filter that matches nothing only logs `WARN No mutants found under the active filters`, and
    the run ends without an error. Check the `Found N mutants` line before you read a run as clean.
- Everything after `--` goes to the test tool: `-- --test regexp_operators`, or `-- --lib --bins` to
  skip a package's integration binaries. A filtered run proves `caught`, never `missed`: a mutant
  that survives it needs the full run before you call it a survivor.
- **Disk.** A warm pool for this workspace grows past 50 GB, and "No space left on device" looks
  like a build error. Delete `$CARGO_TARGET_DIR/debug/incremental` and the large executables in
  `$CARGO_TARGET_DIR/debug/deps`; they rebuild.
- `mutants.out/` (gitignored) holds `missed.txt`, `caught.txt`, `timeout.txt`, `unviable.txt`,
  `outcomes.json` and a log and a diff per mutant. cargo-mutants updates these files while it runs.
  `--iterate` skips what the last run caught; it is a shortcut, so do the last run without it.
- Exit codes: 0 all caught, 2 some missed, 3 some timed out, 4 the baseline failed (fix the tests
  first), 1 usage, 70 internal error.

## 4. The nightly

`mutants.yml` (one plan, one matrix of shards, one report, every night at 21:41 UTC), through
[`scripts/ci/nightly_mutants.py`](../../../scripts/ci/nightly_mutants.py), runs cargo-mutants on the Rust lines that changed since the commit the last night tested (`mutants-state`), never
on the whole workspace and never on a pull request. Section "Every night" of `test-strength.md` is
the full contract. In short:

1. **Plan.** `git diff -M <base> <head> -- '*.rs'`, then `cargo mutants --list --in-diff`. The night takes whole files, as many as fit:
   those carried for over four days first (in half the shards), then those that changed since the last night, the cheapest
   first, then the other carried ones. They are cut
   into shards by time: each package's seconds per mutant (measured by the last report, kept in
   `mutants-state`'s `costs`) times its mutants, at most 72 minutes a shard. A slow package gets
   shards of its own (`--package P --shard k/n`), fast ones share (at most 16 shards a kind).
   The plan's summary lists each shard's packages and estimate; `shard-args` turns `shards.json`
   into a shard's arguments.
2. **Shards.** Each runs `cargo mutants --in-place --in-diff ... <packages, part> --shuffle
   --timeout-multiplier 3` inside a 100-minute box (`timeout --signal=INT`). `--shuffle` makes a box
   that ends early a random sample of the shard. Exit 0, 2, 3, 124 and 137 are success; any other
   exit fails the shard.
3. **Report.** Survivors that the Linux test build cannot compile (a `cfg` for another platform, a
   feature that is off by default) go to the run summary. Every other survivor gets a stable key
   (file, function and description, not the line). The run files **one issue** labelled `mutants` with
   all of them ("Mutation testing report <date>"): the gaps in proved code first, then by file and
   function, each file with the pull requests that wrote the lines, then the flaky baselines. A key
   that any issue holds, open or closed, is never filed again. An issue holds the keys of the rows it
   lists (over 300 fit): the next night tests the files of the others again.
4. **A file is carried until a night finishes it**: one that did not fit, one the box did
   not finish, or one whose shard failed (a build error, or a runner that died). After 7 days the
   report names it; with nothing else to say, only when no report is open. The base moves on, unless
   no shard reported or the issue was refused: then the next night tests the whole window again.

Only `development`'s nights file issues and move the base: a Run workflow of mutants.yml on another branch
files nothing. A report of more than 300 survivors says to check the run first.

**A shard that dies is not a time-box problem.** `The runner has received a shutdown signal` well
before 100 minutes means the runner VM was lost, most likely to memory or disk (a mutant that loops
while it allocates: run 47460346599's `run_of_tables -> Some(0)` grew a test by 200 MB a second).
Raising `MUTANTS_MINUTES` or `timeout-minutes` does not help. Since #2725 each test process runs
under an address-space cap: nextest's `mutants` profile (`.config/nextest.toml`, passed as
`--cargo-test-arg=--profile=mutants`) wraps every test in `scripts/ci/mutants-test-wrapper.sh` with
`MUTANTS_TEST_AS_MB` (2048), so a runaway mutant fails its test and is caught. The baseline runs
under the cap too: a test that needs more fails the baseline (exit 4) and so the whole shard, and
gets its own wrapper in that profile (opentide-lucene's million-field test has 4096 MiB). Each rustc
is capped as well (`MUTANTS_RUSTC_AS_MB`, 6144, `scripts/ci/mutants-rustc-wrapper.sh`): a mutated
`const fn` can loop in the compiler, and its failed build makes it unviable. By hand, pass
`--cap-lints false`, under which rustc's `long_running_const_eval` lint stops such a mutant. The shard
log names every outcome (`--caught --unviable`) and prints memory and disk every five minutes, so a
lost shard still shows how far it got. The report recovers either way: the shard's files are carried.

**A shard is red only for its own error, and the step is a script.** The step is
`scripts/ci/mutants-shard.sh`, whose every exit `tests/test_ci/test_mutants_shard.py` runs against a
stand-in for cargo-mutants: 0, 2, 3, 124 and 137 are green and leave `status`; 1, 4 or any other is
red, with the failing baseline tests named as annotations. The tests run without `GITHUB_OUTPUT` and
the other step files (a test that wrote a malformed line there failed run 47961310901's shard 14
after the box). A failing baseline (4) is run once more when more than ten minutes of the box are
left, the build being warm: a pass the second time is a `::warning::` naming the test, twice is red
(run 47728115977's one-off stdio test). A new rule about a shard's exit goes in the script and its
test, never back into the workflow's YAML.

**A test that cannot run under the cap is found on the pull request.** nextest's `ci` profile wraps
the tests in the same three wrappers as `mutants` (held equal by `tests/test_ci/test_nextest_cap.py`;
the pull requests' `pr` profile inherits them), and ci.yml's `cargo nextest` step sets the same `MUTANTS_TEST_AS_MB`: no added time (the
wrapper only sets a limit), so a test that maps more than the cap (a 4 GiB zeroed `Vec`, a million
fields) fails the PR that adds it. Give such a test its own `--as-mb` wrapper in **both** profiles.

A shard that **does** reach the box is a cost problem: its mutants were slower than the plan
estimated. `--shuffle` makes what it reached a sample, and the rest are carried. The report's
summary sets each shard's estimate against the time it took, and folds the night's seconds per
mutant into the next plan's costs, so a package that got slower is planned for within a few nights.
If one keeps overrunning, check its seed or measured cost, not the box.

### Spec gaps: the proved functions' night

The tests' shards leave out the functions Verus proves (`exclude-args`). The matrix's kind `spec`
mutates exactly those (`plan --kind spec`, `exclude-args --select`, `report --kind spec`) on its own base (`spec-gaps-state`), shards
and time box (#4122). Its oracle is not the tests alone: cargo-mutants runs as `cargo-mutants
mutants` with `$CARGO` set to `scripts/ci/mutants-spec-cargo.sh`, which runs the proof of the
mutated file (`cargo run -p xtask-verus -- -p <crate> --file <file>`) before the tests: what calls
the function knows its contract alone, so no other module can refuse the mutant. A mutant that no
longer verifies is caught, **one that verifies and passes the tests is missed: a spec gap**, in the
report's "Proved code" part, with its own key marker (`spec-gap-keys`). By hand, without `MUTANTS_PROOF_FILES`, it proves the whole crate. A mutant costs at most its crate's proving time (`[seconds]` in `tests/bench/verus.toml`) plus its tests, so the plan seeds
each crate's cost from both. By hand: set `OPENTIDE_REAL_CARGO="$(command -v cargo)"` and
`CARGO="$PWD/scripts/ci/mutants-spec-cargo.sh"`, `MUTANTS_PROOF_FILES=<file>`, with Verus on `PATH`
(`scripts/verus-install.sh`), and run `cargo-mutants mutants --in-place -p <crate> -f <file>` (the
issue's own command). Answer one as in section 5, except that the kill is usually in the
**contract** (see the [`verus`](../verus/SKILL.md) skill, "Spec gaps"): the verdicts below read the
same, with "a test fails on it" meaning "it no longer verifies, or a test fails on it".

### The weekly replay

`engine-fuzz-weekly.yml` (`scripts/ci/weekly_fuzz.py`) runs a sample of each parser crate's mutants
against the fuzz replay alone (`--test-package opentide-fuzz`, with `OPENTIDE_FUZZ_CORPUS` the
nightly's `fuzz-corpus` artifact), and files its survivors under the label `fuzz-mutants`. By hand:

```bash
OPENTIDE_FUZZ_CORPUS=<a folder of <target>/<input>> cargo mutants --in-place -p opentide-kuery \
  --test-package opentide-fuzz --baseline skip -F 'replace cut' -- --test replay -E 'test(/_saved$/)'
```

`--baseline skip` because cargo-mutants' baseline runs the mutated crate's tests, which have no `replay`:
run the replay once on the unmutated tree first, or every mutant counts as caught. A `fuzz-mutants`
issue is answered like a `mutants` one (section 5), by growing what the replay holds: a seed in
`crates/opentide-fuzz/seeds/<target>/`, an oracle in the target, a generator that reaches the code,
or a known answer.

**A fuzz-mutants row answered by a known answer: add the unit test's input as a known seed.** A
row that is one check's verdict on one construct (a CIDR call's arm, a field name in a message, a
token's role, a label completion offers) keeps every property of every input, so no oracle tells
it; the crate's unit test that catches it does, by its exact answer. Give the replay that answer
(`crates/opentide-fuzz/README.md`, "Known answers"): the test's input as the language target
reads it (the mode byte `0`, the setting's three bytes, the text) in
`seeds/<target>/known/<name>` (a check a query gets only inside a Tide object, under its
`configurations`, as `tide`'s: the mode byte `0`, then the object file), a `<name>.expected.json`
beside it naming the offsets to ask hover and signature help at (`at`) and completion at
(`complete`), then
`OPENTIDE_FUZZ_UPDATE_ANSWERS=1 cargo nextest run -p opentide-fuzz --test replay <target>_saved`
writes the answer: the findings (code, severity, range, message, suggestion), the tokens and their
roles, and the requests' answers. Read it as a review would (it is what the code says now: a wrong
answer is a bug to fix, not to write down), then prove the kill with the by-hand run above, which
reads the known seeds through `<target>_saved`. The update is refused under `CI`.

**The sample leaves out what no target can call** (#3604): code under a `cfg` the replay's build
drops (the crate is built as a plain dependency, so a `#[cfg(test)]` statement inside a function
is out and `#[cfg(not(test))]` code is in), and `UNREACHED` in `weekly_fuzz.py`, a file and its
functions with the reason each: `opentide-parse`'s `conformance.rs` and the `debug_*` helpers only
the crates' tests and the corpus gate call. A row of such code is answered "Gone (not sampled any
more: <reason>)". An entry is for code no target reaches, never for a survivor the replay misses:
before adding one, look for every caller outside a test, in the crate too (the tests check other
crates' callers only). A helper a target calls stays (the `gate` check's `debug_kinds`, each
`debug_lex`, `debug_tree` under Kibana KQL's `debug_parse`).

## 5. Answering a `mutants` issue

The issue is one run's report. It lists each survivor by file and function, with a link to the file at
the night's commit, the command that runs a file's again, and each mutant's diff when they fit (in the
collapsed block). Line numbers move; match by function and description. One missing test case often
explains all of a function's rows.

For **each** survivor, give one verdict:

| Verdict | When | What the PR shows |
|---|---|---|
| **Killed** | A test can tell the mutant from the code | The test, in the mutated package, that fails with the mutant and passes without it |
| **Bug fixed** | The mutant shows the code is wrong (the mutant behaves *better*, or both are wrong) | The fix, its regression test, and a changelog fragment if a user sees it |
| **Gone (removed here)** | The mutant shows the code is redundant (a `max` that cannot matter, an unreachable branch, a guard a later check repeats, an offset whose value does not matter). **The first answer to a mutant that looks equivalent** | The removal, and why behaviour cannot change. It is a production change: the review checks the argument |
| **Equivalent** | No input can tell them apart, **and** no simpler code exists without the mutated operator (say why not) | The reason: why the two are the same for every input (e.g. "every `LEGACY_KEYS` list is empty"), and what holds its key (below) |
| **Gone** | The code no longer exists on `development` | Where it went, or the PR that removed it |
| **Platform-only** | Observable only on another platform: `cfg(windows)` or `wasm32` code, or code that compiles everywhere but only Windows can reach (std yields `Component::Prefix` only there) | A `cfg(windows)` test, a `cfg(not(windows))` companion for the Linux behaviour, and a tightly anchored `exclude_re` with its reason, checked with `--list` (`prefix_of`, #2728) |

Write a test that kills the mutant, not one that only runs the line:

- **Assert the value, not its shape.** `assert_eq!(f(x), Some(3))`, not `assert!(f(x).is_some())`:
  `Some(0)`/`Some(1)` mutants survive the second.
- **Take each branch both ways.** For `&&`↔`||` and a match guard, use inputs where exactly one side
  holds. For `<` vs `<=`, test the boundary value itself.
- **Make arithmetic visible.** `+ 1` → `- 1`/`* 1`: use an input where the result differs (a
  non-zero, non-one operand) and assert the position or length. Include **zero** when the operand
  is a `usize` offset: test builds check overflow, so `0 - 1` panics and the mutant is caught
  (`plain_scalar("x\n", 0, 0)` killed a `b + 1` → `b - 1` that looked equivalent).
- **Delete-arm mutants.** Pass an input that only that arm takes, and check what the wildcard would
  have done differently.
- **`Debug`/`Display` replaced with `Ok(())`.** If the format is user-visible or a test helper reads
  it, assert the string. If only a debugger ever sees it, call the mutant equivalent.
- **Name the test for the behaviour** (`a_run_of_tables_stops_at_the_first_scalar`), not the mutant.

Then **prove** it. Run cargo-mutants on the functions you touched (`-F 'fn_a|fn_b'`). Every survivor
you mark killed must now be `caught`. Put the run's counts in the PR body, as #1614's PRs did
(#2574, #2577, #2578).

### Equivalent mutants and skipping

- **An equivalent mutant is redundant code: remove the code, not the report.** If no input can
  tell the mutant from the code, the mutated operator, guard or arm does nothing, and a simpler
  form without it exists almost every time: drop a guard that a later `get`/`checked_*` repeats,
  compute a `max`/`min` once instead of clamping twice, start a scan at the byte instead of
  `i + 1` when the byte is stepped over anyway, use `split_once`/`strip_suffix` instead of index
  arithmetic with two bounds. The mutant then no longer exists, on any night, under any key. #3381
  removed nine "equivalent" mutants this way (#3363, #3367, and the ones #3309 and #3315 had only
  explained), every test unchanged. Call a mutant equivalent only when you can say why no simpler
  form exists.
- **A comment holds nothing.** A comment beside the code explaining why a mutant is equivalent
  does not stop the nightly: the line is mutated again whenever the code around it changes, and
  filed again. #3315 commented `parens.rs:81`'s `i + 1`; the next night filed it as #3367.
- **No `#[mutants::skip]`.** The workspace has no `mutants` crate dependency, so the attribute does
  not compile (the `cfg_attr(test, ...)` form fails the same way under `cargo test`). What holds an
  equivalent's key: **only a row of an issue the nightly filed** (open or closed), so answer a
  nightly row on its issue and close the issue as completed once every row has a verdict. An
  equivalent found anywhere else (a PR's own run, a by-hand run over a whole file) is in no issue,
  so nothing holds it: remove the code, or give it a tightly anchored `exclude_re` (below). A
  renamed function gets a new key, and comes back.
- A mutant that will come back every night under a **new key** (generated-like code, a `Debug` impl
  no one reads) can go in `.cargo/mutants.toml` as an `exclude_re`, with a comment giving the reason.
  The regex matches the name `cargo mutants --list` prints. Anchor it tightly, because an
  `exclude_re` that matches too much hides real gaps. Treat it as a decision for review.
- **Equivalent means the output is the same**, not the work. A mutant that changes only allocation
  or speed (kql's `tables`) is equivalent for the tests; say so as such ("output-only; a performance
  guard") so a reviewer can decide whether a benchmark should hold it.
- Before you call a `+`/`-` mutant equivalent, look for an input that overflows (debug builds panic).
- Before you call a mutant equivalent, try to build an input that tells them apart. #1614's reviews
  turned several "equivalent" mutants into kills ([`test-strength.md`](../../../docs/internal/test-strength.md),
  "The rest of the record").

### The PR

- One PR per report, or per file group when several sessions split one
  ([`orchestration`](../orchestration/SKILL.md)). `Closes #N` only when every survivor of the issue
  has a verdict in this PR. Otherwise use `Refs #N` and list the rows.
- Close the report once every row has its verdict: the next run opens its own.
- The body has a table: mutant | verdict | test or reason, then the proving run's counts.
- Tests alone need no changelog fragment. A fixed bug that a user sees needs one.
- Review: tests are code, so the change gets an independent review
  ([`orchestration`](../orchestration/SKILL.md) section 4).

## 6. Before review: how strong are this change's tests?

**Mutation testing is the nightly's, never a pull request's** (since 2026-12-12). A pull request
runs no cargo-mutants, needs no counts line, and `PR gate` checks none: the `--in-diff` run each
pull request owed, sharded across sessions for the CLI and the connectors, held the Sysdig
pull requests back for hours, and the nightly (section 4) mutates every night's diff anyway and
files what survives. The bar for the tests does not move: write them to kill mutants in the first
place (the habits below), so the nightly files nothing.

An author may still run it by hand before the merge, on the whole change or on one function they
doubt:

```bash
scripts/mutants-check.sh --list                   # the mutants the nightly would run: builds nothing
scripts/mutants-check.sh -p <crate> -F '<fn>'     # minutes; without arguments, all of them
```

[`scripts/mutants-check.sh`](../../../scripts/mutants-check.sh) is cargo-mutants on the committed
diff against development with the nightly's own exclusions. Expect about one mutant per ten new
production lines. Optional, and never a reason to hold a merge: what it misses, the nightly files.

### Write the tests to kill mutants in the first place

One night (#2872: 638 survivors, 2026-12-06, run 47592237533) shows what tests written without this in mind miss.
Mostly in the fuzz harness, written fast, with tests that ran the code but did not check it:

| Share | Mutant | The test that was missing |
|---|---|---|
| 34% | A whole body replaced by a value (`()`, `Ok(())`, `None`, `0`, `String::new()`, `"xyzzy"`, `vec![]`) | Any assertion on the function's exact result. The function ran under a smoke test, or not at all |
| 21% | A `match` arm deleted | One input per arm, checked against what the wildcard arm would have returned |
| 22% | `&&`↔`\|\|`, `==`↔`!=`, a guard set to `true`/`false`, `!` deleted | Inputs where exactly one side of the condition holds, both ways |
| 7% | `<`↔`<=`, `>`↔`>=`, `<`→`==` | The boundary value itself, and one on each side |
| 14% | `+`→`-`/`*`, `-`→`+`/`/`, shifts and bit operators | Operands that are not 0 or 1, and an asserted offset, length or exact number |

So, while writing the code, for each function you add or change:

1. **Assert what it returns, exactly.** `assert_eq!(f(x), expected)` on a value no default could
   produce. A test that only checks "did not panic", `is_ok()`, `is_some()` or `!is_empty()` misses
   most of them: it tells `None` apart, not `Some(0)` from `Some(3)`.
2. **One case per branch.** Every `match` arm, `if` and guard gets an input that only it takes;
   name the test for that case.
3. **Pin each condition and boundary.** For `a && b`: (true, false) and (false, true). For
   `i < n`: `i == n - 1` and `i == n`.
4. **Use telling numbers.** Offsets and lengths of 2 or more, multi-byte text where positions are
   bytes, and zero where an underflow would panic.
5. **A checker must be seen to fail.** Validators, lints and every check a user runs: a test
   with a known-bad input that asserts it is **reported**, beside the known-good one. A check that
   can become `Ok(())` unnoticed finds nothing. The fuzz crates are not mutated
   (section 2, "What is not mutated"); an oracle's review asks the same question: name the bug each
   check catches.
6. **Generators make their choices with `choose!` and `dispatch!`, and a census holds them.**
   A choice written as `match d.below(4) { 0 => …, _ => … }` gives one mutant per arm that no
   test of the output notices: without the arm, the draw falls to the wildcard, which still
   writes valid text. By 2026-12-08 the nightly had filed 771 survivors: 433 in `opentide-fuzz`,
   258 of those in the generators, 136 of those a deleted arm or a guard (#3239: 43 of 65). `crates/opentide-fuzz/src/generate/choose.rs` has the two macros: the same
   draw from the same bytes, recorded in test builds. Each generator file has one census test,
   `every_alternative_of_every_choice_is_written` (`generate/query/esql.rs` is the model), which
   draws a range of seeds and fails on any alternative never taken, any guard not seen both
   holding and failing (a guard mutated to `true` still takes its arm; only its never failing
   shows it), or any site never reached, naming its line. A test of the crate
   (`every_file_that_chooses_has_a_census`) fails a file of `generate/` that chooses without a
   census. The nightly no longer mutates the crate (section 2): the census is what is left to hold it. A guard the seeds never make fail (a depth limit) needs draws that drive it: buffers
   of one repeated byte take the same alternative again and again. Keep the census near a third
   of a second: a few thousand buffers, never a slow test. So:
   - A choice between alternatives is `choose!(self.d; 12 => …, 2 if guard => …, else 1 => …)`,
     its weights the `weighted` table's or one slot each of `below(n)`, and a dispatch on a drawn
     name is `dispatch!(name; "eval" => …, else => …)`.
   - **An arm is a `format!` or a call.** cargo-mutants does not mutate inside a macro's
     arguments, so a condition, a loop or arithmetic in an arm would go untested: it moves to
     a named function (`fn and(&mut self)`), which is mutated and tested as any other.
   - Beyond the census, assert what the census cannot: that the output parses, that escaping
     holds, that a flaw is the flaw named. Not one golden output.
   - **A false guard falls to the last alternative**, where a `match` falls to the next arm whose
     pattern takes the value. They agree only when no arm between the guarded one and the last
     takes its draw (`1 if a => …, 1 | 2 => …, _ => …` does not convert as written): check each
     guarded site.
   - **The census pins what its draws write.** It hands each output to `written.add(&text)` and
     pins the digest as its third argument (`0x81fd_1833_e6fc_92c0`): a mutant that changes any
     text the draws write fails it, whether or not another test reads that text. That is what
     ends the rows for whole bodies replaced (`String::new()`, `"xyzzy"`, `true`), operators and
     conditions outside a macro, in the file's own functions and in the helpers it calls
     (#3291: 10 of its 16 generator rows caught by the censuses alone). A change meant to alter what a generator
     writes fails it too, on purpose: the message gives the new digest. Pin it in the same commit
     and say in the PR that the generator's output changed (the inputs the fuzzer draws from the
     same bytes, saved seeds included, change with it). A refactor that keeps the digest has kept
     the bytes: that is the proof a `match` converted to `choose!` writes what it wrote.
   - **A rule over the catalogue is a pure function with its own test.** A census sees today's
     catalogue only: a filter for names it does not hold yet (`falco::bare`), a walk's guard for
     members it has none of (`yara::writable`, `collect`), an arity no function has yet
     (`yaral::arity`) changes nothing the draws write, so no digest pins it. The other 6 rows of
     #3291 were these. Give such a rule a name and a test on crafted input (`collect` reads its
     members through a closure for that); a rule that holds for every input (`is_any`, true of
     every type) goes.
   - **A pure helper is not held by the census either.** The rule above is not only for filters
     written inline: `cql::plain` and `catalog::callable` were already functions, yet `c == '_'`
     survived, because the catalogue holds no name that starts with `_` or a digit. A helper that
     decides over catalogue data, or a condition inside a `get_or_init` closure (`kql`'s row filter,
     `||` of three reasons), needs its own test on crafted input, one case per side
     (`left_out(true, false, ..)`, `(false, true, ..)`, `(false, false, "a-b")`). #3361 had
     both: 3 of its 6 fuzz rows.
   - **No code after a loop that always returns, no normalisation the next step repeats.** A
     fallback that no input reaches (`weighted`'s last line: `at` is below the sum of the
     weights, so an item always takes it) and a trim the callee does anyway (`swap_names` trimmed
     quotes that `slugify` drops) change nothing the draws write, so they survive as mutants whatever
     the census does. Write the code without them (`split_last`: the last item is what is left; no
     trim), and let the digest, unchanged, prove the bytes are the same.
   - **Harness code that writes nothing is tested directly.** The census sees only what a generator
     writes. `random.rs`'s `Watchdog` writes nothing and ends the process, so `> deadline` and
     `disarm` survived. Split the decision from the effect: the deadline test is a pure function of
     `(running, now, deadline)` and is tested at the deadline and one nanosecond after it
     (`overdue`), the message is a function (`overdue_message`), and the action is a closure passed in
     (`Watchdog::start_with`), so a test arms, disarms and waits past the deadline with a channel in
     place of `abort`. Never read a real clock for a boundary.
   - What a census hands to `written.add` is everything the draws produce (`{:?}` of a
     workspace, of a fault and the value it broke), and the draws only read compiled-in data that
     is the same on every platform: a fixture a generator's pool compiles in is `-text` in
     `.gitattributes`, so a Windows checkout does not turn it to CRLF.
7. **Test in the package that holds the code.** A test in another crate never runs against its
   mutants (section 2).

## Anti-patterns

- A test in another crate (the CLI's snapshots, the Python suite) as the answer to a survivor: the
  nightly will keep filing it, because cargo-mutants never runs that test.
- `assert!(x.is_some())`, `assert!(!v.is_empty())` or a snapshot of unrelated output written to
  "touch" the line.
- Calling a mutant equivalent without a reason, or with "the CLI covers it".
- Calling a mutant equivalent when the code it mutates could be removed, or answering one with a
  comment in the code (#3315's comment on `parens.rs:81` became #3367 the next night).
- Answering a miss from a `-- --lib` run, or proving with a `-F` that leaves out functions the
  diff changed.
- A broad `exclude_re` (`"tree.rs"`, `"replace .* with"`) to make an issue go away.
- Raising the nightly's time box because a shard's runner died.
- Committing after an interrupted `--in-place` run without checking `git status`, or while a run is
  in progress because a hook reported uncommitted changes.
- Reading `Found 0 mutants` (a filter that matched nothing) as a clean run.
- Expecting mutants in proved code: cargo-mutants does not mutate inside `verus!` (a macro), and
  the functions that moved out of it as `#[verus_spec]` (#4116) are
  excluded by name: each shard passes `scripts/ci/nightly_mutants.py exclude-args --diff --shard`,
  one `--exclude-re` per file of the diff in its packages, and the plan filters its list by the same
  patterns (cargo-mutants compiles 10 MiB of them at most: #5958), generated from the `#[verus_spec]` and
  `#[verus_verify]` functions of the crates `xtask/verus.toml` lists (an `external_body` one is
  trusted, not proved, and stays mutated). So `--in-diff` of a change that only touches a proved
  function lists 0. The proof is the check there (`cargo xtask verify`); the unproved glue around it
  is what a run reports. A by-hand run does not exclude them: a survivor there in a proved function
  is not a bug (its contract is held by Verus; #4122 makes Verus the oracle for them).
- Holding a pull request for a mutants run: the nightly mutates its diff (section 6).
- A generator choice written as `match d.below(n)` or `match *weighted(…)`, or logic inside a
  `choose!` arm where no mutant can reach it.
- A comment that says a branch is equivalent, where a simpler form of the code has no such branch
  (#3367 re-filed what #3315 had only commented): simplify the code.
- A shape test per arm of a generator: the census holds every arm; a test asserts a property.
- A census that hands nothing (or a summary, a count) to `written.add`: the digest pins only what
  it is given.
- Re-pinning a census's digest in a pull request that means to keep what the generator writes.
- A test written to a row in `xtask` or a fuzz crate: they are not mutated (section 2).
