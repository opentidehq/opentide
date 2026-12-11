---
name: mutants
description: Mutation testing of opentide's Rust with cargo-mutants - what a mutant, a survivor and the score are, the settings in .cargo/mutants.toml, running it by hand on a file, a function or a diff (in place, on a warm target pool), how the nightly plans, shards, time-boxes and reports each night's new code, and how to answer an issue labelled mutants - kill each survivor with a test in the mutated package, or show it is equivalent, gone or platform-only - and prove it with a second run. Use when a mutants issue is assigned, when the nightly's mutants jobs or scripts/ci/nightly_mutants.py change, or when checking how strong the tests of a change are before review.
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
| **timeout** | the tests ran past the time limit (a loop that no longer ends) | detected |
| **missed** | the build passed and every test passed: a **survivor** | not detected |
| **unviable** | the mutant does not build | not counted |

**Score** = (caught + timeout) / (caught + timeout + missed). The workspace's record so far: 80.8% to
83.8% on #844's first whole-crate run, 93.9% to 100% after the tests #1614 added.

What it mutates (cargo-mutants 27.1.0, pinned in `nightly.yml`):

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
- `exclude_globs`: each grammar's `src/generated/` and the binding's generated models, and the
  fuzz targets' oracles (`opentide-fuzz`'s `src/targets/**` and `src/oracles.rs`; "What is not
  mutated" below). The PR gate reads this list from the file, so a pull request that changes only
  excluded Rust owes no counts.
- `exclude_re`: mutants no Linux test can observe, each with its reason (`paths::prefix_of`, see
  "Platform-only" below).

**What is not mutated, and why.** A fuzz target's oracle is a test: it states what the engine
under test must do. A mutant that weakens it (a check replaced by `()`, a comparison loosened)
changes nothing while the engine is right, so only a planted bug in the engine could kill it; the
tests written to answer such rows fed each check one made-up observation and found nothing. They
were about 150 of the 460 rows the nightly filed in `opentide-fuzz` in its first six weeks. An
oracle is held by its review (what bug does each check catch?) and by the faults the fuzzer finds.
The rest of the harness stays mutated: the generators (their census pins what they write: habit
6), `known.rs`, `saved.rs`, `random.rs` and the engine crate `opentide-fuzz-engine`. Exclude
nothing else this way without the same argument, in review.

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
# What a branch changed
git diff origin/development... > /tmp/change.diff
cargo mutants --in-place --cap-lints false -p opentide-workspace --in-diff /tmp/change.diff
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

`nightly.yml`'s `mutants-plan`, `mutants` and `mutants-report` jobs, through
[`scripts/ci/nightly_mutants.py`](../../../scripts/ci/nightly_mutants.py), run cargo-mutants each
night on the Rust lines that changed since the commit the last night tested (`mutants-state`), never
on the whole workspace and never on a pull request. Section "Every night" of `test-strength.md` is
the full contract. In short:

1. **Plan.** `git diff -M <base> <head> -- '*.rs'`, then `cargo mutants --list --in-diff`, cut into
   shards by time: each package's seconds per mutant (measured by the last report, kept in
   `mutants-state`'s `costs`) times its mutants, at most 72 minutes a shard. A slow package gets
   shards of its own (`--package P --shard k/n`), fast ones share (at most 16 shards, 12 at once).
   The plan's summary lists each shard's packages and estimate; `shard-args` turns `shards.json`
   into a shard's arguments.
2. **Shards.** Each runs `cargo mutants --in-place --in-diff ... <packages, part> --shuffle
   --timeout-multiplier 3` inside a 100-minute box (`timeout --signal=INT`). `--shuffle` makes a box
   that ends early a random sample of the shard. Exit 0, 2, 3, 124 and 137 are success; any other
   exit fails the shard.
3. **Report.** Survivors that the Linux test build cannot compile (a `cfg` for another platform, a
   feature that is off by default) go to the run summary. Every other survivor gets a stable key
   (file, function and description, not the line) and is grouped by the pull request that wrote its
   line (`git blame`). The report files one issue labelled `mutants` per PR, at most ten a night,
   plus one "N more changes" issue. A key that any issue already holds, open or closed, is never
   filed again.
4. **The base moves only when every shard reported.** A shard that failed (a build error, or a
   runner that died) leaves the base where it was, so the next night tests the whole window again.
   Files the box did not reach are carried for 7 days.

Only `development`'s nights file issues and move the base: a Run workflow of nightly.yml on another branch
files nothing. A night with more than 300 new survivors files them as one issue.

**A shard that dies is not a time-box problem.** `The runner has received a shutdown signal` well
before 100 minutes means the runner VM was lost, most likely to memory or disk (a mutant that loops
while it allocates: run 47460346599's `run_of_tables -> Some(0)` grew a test by 200 MB a second).
Raising `MUTANTS_MINUTES` or `timeout-minutes` does not help. Since #2725 each test process runs
under an address-space cap: nextest's `mutants` profile (`.config/nextest.toml`, passed as
`--cargo-test-arg=--profile=mutants`) wraps every test in `scripts/ci/mutants-test-wrapper.sh` with
`MUTANTS_TEST_AS_MB` (2048), so a runaway mutant fails its test and is caught. The baseline runs
under the cap too: a test that needs more fails the baseline (exit 4) and so the whole shard, and
gets its own wrapper in that profile (opentide-lucene's million-field test has 4096 MiB). The shard
log names every outcome (`--caught --unviable`) and prints memory and disk every five minutes, so a
lost shard still shows how far it got. The report recovers either way, because the base stays put.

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
`crates/opentide-fuzz/seeds/<target>/`, an oracle in the target, or a generator that reaches the code.

## 5. Answering a `mutants` issue

The issue's table lists each survivor with a link to its line at the night's commit, a command to
run them again, and each mutant's diff (in the collapsed block). Line numbers move; match by
function and description.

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

- One PR per issue, or per file group when several sessions split one issue
  ([`orchestration`](../orchestration/SKILL.md)). `Closes #N` only when every survivor of the issue
  has a verdict in this PR. Otherwise use `Refs #N` and list the rows.
- The body has a table: mutant | verdict | test or reason, then the proving run's counts.
- Tests alone need no changelog fragment. A fixed bug that a user sees needs one.
- Review: tests are code, so the change gets an independent review
  ([`orchestration`](../orchestration/SKILL.md) section 4).

## 6. Before review: how strong are this change's tests?

**Required for a pull request that adds or changes Rust logic** (a function with a branch, a
comparison, arithmetic or a `match`), test tooling included: `opentide-fuzz`, `opentide-fuzz-engine`
and `xtask` are held to the same bar. Not needed for a change proven behaviour-preserving with
`scripts/ast_equivalence.py` (a rename, a move), a doc or comment change, or a change to tests only
(code under `#[test]` or `#[cfg(test)]` is never mutated). Run cargo-mutants on your own diff before you ask for review, and kill what
survives, so the nightly files nothing:

```bash
git diff origin/development... -- '*.rs' > /tmp/change.diff
# once per crate the change touches
cargo mutants --in-place --cap-lints false --in-diff /tmp/change.diff -p <crate>
```

Every `missed` either gets a test or a written verdict (section 5's table), and the PR body has
the run's counts: `cargo mutants --in-diff: N caught, 0 missed, M unviable`. **`PR gate` checks the
line** (a step of the gate, `scripts/ci/pr_mutants.py`; it costs a pull request no job) on any
pull request that changes Rust under `crates/`, `xtask/` or `bindings/` outside test files. The
counts are cargo-mutants' summary as it prints it, in any order (`missed` is 0 when absent,
timeouts count with the caught), and at least one mutant was tested. The forms it takes:

```text
cargo mutants --in-diff: 41 caught, 0 missed, 3 unviable
cargo mutants --in-diff (-F 'assist::values_at'): 12 caught, 0 missed
`cargo mutants --in-place --in-diff x.diff`: 1 missed, 22 caught, 1 timeouts (equivalent: both arms write the same text)
cargo mutants --in-diff: 20 mutants tested in 3m: 20 caught
cargo mutants --in-diff: not needed: a move, proven with scripts/ast_equivalence.py
```

A mutant a pull request's own run calls equivalent is in no issue, so the nightly files it the
next time the code changes: remove the code (section 5, "Gone (removed here)"), or, where no
simpler form exists, give it its `exclude_re` in the same pull request. `PR gate` fails a
description that calls a mutant equivalent, on the line or anywhere else, when the pull request
leaves `.cargo/mutants.toml` alone: #3354 put its three on the line, #3385 left its three out of
the count and wrote `0 missed`, and the next night filed both again (#3420, #3421). Leaving a
mutant out of the count is the same as calling it caught: the count is every mutant the run
tested.

What the run must cover, or the nightly finds what it skipped:

- **Every function the diff adds or changes.** A `-F` narrowed to some of them leaves the rest to
  the nightly. Name the functions covered in the line.
- **A miss counts only from every test of the package.** The nightly runs the integration tests
  too; a `-- --lib` run reports as missed what an integration test catches, and the author then
  writes a test or a verdict for a mutant that was never alive. Its unit tests are a subset of the
  package's, so a `--lib` run with `0 missed` is a proof (and the cheap one where a package's
  integration tests are slow); a miss from it is not: run that mutant again without `--lib`.
  `PR gate` fails a `--lib` line with a miss or an equivalence.
- **`not needed` only for what is not mutated**: tests, a move or rename proven with
  `ast_equivalence.py`, comments and docs. Code inside `verus!` is not mutated, but its callers
  and everything else the diff touches outside the macro is (#3208 wrote "not run: the kernels
  are inside `verus!`"; the nightly filed 6 survivors in its callers as #3362).
- **The survivors a run finds outside the diff**, in the files it touched, are killed or removed
  in the same pull request or a follow-up: they are filed the next time anyone edits those lines. The check reads the description through the API: after editing it, **Re-run failed
jobs** (never an empty commit, nor a close and reopen). It is not a substitute for the run: a line written without one is found the next night, with the
pull request's number on the issue. A run that is too slow
for the whole diff (`opentide-cli`, the connectors) is narrowed with `-F` to the functions the
change adds or changes, and the body says so. If even that runs past about an hour, stop, give the
functions you covered, and leave the rest to the nightly.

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
   can become `Ok(())` unnoticed finds nothing. The fuzz harness's oracles are not mutated
   (section 2, "What is not mutated"); their review asks the same question: name the bug each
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
   census. A guard the seeds never make fail (a depth limit) needs draws that drive it: buffers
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
- Expecting mutants inside `verus!`: cargo-mutants does not mutate proved code, so `--in-diff` of a
  change that only touches a proved function lists 0. The proof is the check there
  (`cargo xtask verify`); the unproved glue around it is what a run reports. With nothing tested,
  the PR body's line is `cargo mutants --in-diff: not needed: <reason>` (section 6), naming the
  proof that holds the change.
- A `cargo mutants --in-diff` line in a PR description with no run behind it.
- A generator choice written as `match d.below(n)` or `match *weighted(…)`, or logic inside a
  `choose!` arm where no mutant can reach it.
- A comment that says a branch is equivalent, where a simpler form of the code has no such branch
  (#3367 re-filed what #3315 had only commented): simplify the code.
- A shape test per arm of a generator: the census holds every arm; a test asserts a property.
- A census that hands nothing (or a summary, a count) to `written.add`: the digest pins only what
  it is given.
- Re-pinning a census's digest in a pull request that means to keep what the generator writes.
- A test written to a row in the fuzz targets' oracles: they are not mutated (section 2).
