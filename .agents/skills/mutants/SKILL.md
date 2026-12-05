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
- **Binary operators.** `==`↔`!=`, `&&`↔`||`, `<` to `==`/`>`, `+` to `-`/`*`, `-` to `+`/`/`,
  `*` to `+`/`/`, bit operators and shifts, and the compound assignments.
- **Unary operators.** `!x` and `-x` lose their `!` or `-` ("delete !").
- **Match arms.** An arm is deleted when a wildcard arm would take its input.
- **Match guards.** A guard is replaced with `true` and with `false`.
- **Struct literals.** A field is deleted from a literal that has a base (`..Default::default()`).

Items under `#[cfg(test)]`, `#[test]` functions and `unsafe` functions are never mutated. Generated
code is excluded in [`.cargo/mutants.toml`](../../../.cargo/mutants.toml).

## 2. The settings

[`.cargo/mutants.toml`](../../../.cargo/mutants.toml) applies to every run, by hand or nightly:

- `test_tool = "nextest"`: **doctests are not run**, so a mutant that only a doctest catches is
  reported missed. Hold behaviour in a unit or integration test.
- `additional_cargo_args = ["--locked"]`.
- `cap_lints = true`: a mutant that only trips a lint (an unused variable) still builds and is tested.
- `exclude_globs`: each grammar's `src/generated/` and the binding's generated models.

**Only the mutated package's tests run.** A mutant in `opentide-schema` is tested by
`opentide-schema`'s own tests, not by the command line's snapshots and not by the Python suite. A test that
kills it belongs in the package that holds the code. This is the most common reason a survivor is a
real gap even though "the CLI tests cover it".

## 3. Running it by hand

Install the pinned version once (a prebuilt binary when there is one):

```bash
cargo binstall -y cargo-mutants@27.1.0 || cargo install --locked cargo-mutants@27.1.0
```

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
  the build keeps the pool's `RUSTFLAGS`, so a warm pool rebuilds only the mutated crate (about 30 s
  a mutant on a 4-core runner). Without both flags, cargo-mutants copies the tree and builds the
  workspace from nothing.
- **Leave the checkout alone while it runs.** Each file is restored after its mutant. A run that is
  interrupted (Ctrl-C, a killed container, an outer `timeout`) can leave one mutated: check
  `git status` and `git grep -n 'changed by cargo-mutants'` before you commit.
- **A broad `-F` finds more than the issue lists.** Survivors outside your rows but in your files are
  worth killing in the same PR (as "found while fixing, not filed"); otherwise the nightly files them.
- `-F/--re` and `-E/--exclude-re` match the name `--list` prints (`file:line:col: replace X with
  Y in function`); `-f/--file` and `-e/--exclude` match file globs. `--shard k/n` splits a run.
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
   shards of about 150 mutants (at most 16, 12 at once).
2. **Shards.** Each runs `cargo mutants --in-place --in-diff ... --shard k/n --shuffle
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

**A shard that dies is not a time-box problem.** `The runner has received a shutdown signal` well
before 100 minutes means the runner VM was lost, most likely to memory or disk (a mutant that loops
while it allocates). Raising `MUTANTS_MINUTES` or `timeout-minutes` does not help. Find the mutant
and cap the test processes' memory instead. The report already recovers, because the base stays put.

## 5. Answering a `mutants` issue

The issue's table lists each survivor with a link to its line at the night's commit, a command to
run them again, and each mutant's diff (in the collapsed block). Line numbers move; match by
function and description.

For **each** survivor, give one verdict:

| Verdict | When | What the PR shows |
|---|---|---|
| **Killed** | A test can tell the mutant from the code | The test, in the mutated package, that fails with the mutant and passes without it |
| **Bug fixed** | The mutant shows the code is wrong (the mutant behaves *better*, or both are wrong) | The fix, its regression test, and a changelog fragment if a user sees it |
| **Equivalent** | No input can tell them apart | The reason: why the two are the same for every input (e.g. "every `LEGACY_KEYS` list is empty") |
| **Gone** | The code no longer exists on `development` | Where it went, or the PR that removed it |
| **Platform-only** | Compiled only for Windows or `wasm32` | The test that holds it on that platform, or why there is none |

Write a test that kills the mutant, not one that only runs the line:

- **Assert the value, not its shape.** `assert_eq!(f(x), Some(3))`, not `assert!(f(x).is_some())`:
  `Some(0)`/`Some(1)` mutants survive the second.
- **Take each branch both ways.** For `&&`↔`||` and a match guard, use inputs where exactly one side
  holds. For `<` vs `<=`, test the boundary value itself.
- **Make arithmetic visible.** `+ 1` → `- 1`/`* 1`: use an input where the result differs (a
  non-zero, non-one operand) and assert the position or length.
- **Delete-arm mutants.** Pass an input that only that arm takes, and check what the wildcard would
  have done differently.
- **`Debug`/`Display` replaced with `Ok(())`.** If the format is user-visible or a test helper reads
  it, assert the string. If only a debugger ever sees it, call the mutant equivalent.
- **Name the test for the behaviour** (`a_run_of_tables_stops_at_the_first_scalar`), not the mutant.

Then **prove** it. Run cargo-mutants on the functions you touched (`-F 'fn_a|fn_b'`). Every survivor
you mark killed must now be `caught`. Put the run's counts in the PR body, as #1614's PRs did
(#2574, #2577, #2578).

### Equivalent mutants and skipping

- **No `#[mutants::skip]`.** The workspace has no `mutants` crate dependency, so the attribute does
  not compile (the `cfg_attr(test, ...)` form fails the same way under `cargo test`). A one-off
  equivalent is answered in the PR body or on the issue: its key is then held, and the report never
  files it again.
- A mutant that will come back every night under a **new key** (generated-like code, a `Debug` impl
  no one reads) can go in `.cargo/mutants.toml` as an `exclude_re`, with a comment giving the reason.
  The regex matches the name `cargo mutants --list` prints. Anchor it tightly, because an
  `exclude_re` that matches too much hides real gaps. Treat it as a decision for review.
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

Optional, but cheap for a small change. Run cargo-mutants on your own diff before you ask for
review, and kill what survives, so the nightly files nothing:

```bash
git diff origin/development... > /tmp/change.diff
cargo mutants --in-place --cap-lints false --in-diff /tmp/change.diff -p <crate>
```

## Anti-patterns

- A test in another crate (the CLI's snapshots, the Python suite) as the answer to a survivor: the
  nightly will keep filing it, because cargo-mutants never runs that test.
- `assert!(x.is_some())`, `assert!(!v.is_empty())` or a snapshot of unrelated output written to
  "touch" the line.
- Calling a mutant equivalent without a reason, or with "the CLI covers it".
- A broad `exclude_re` (`"tree.rs"`, `"replace .* with"`) to make an issue go away.
- Raising the nightly's time box because a shard's runner died.
- Committing after an interrupted `--in-place` run without checking `git status`.
