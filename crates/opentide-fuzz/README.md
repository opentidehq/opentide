# opentide-fuzz

The fuzz targets of opentide, as functions, and the replay that runs them on every pull request
(epic [#2759](https://github.com/opentidehq/opentide/issues/2759)). Stable Rust, no sanitizer, nothing
shipped.

A **target** is a name, a format and a function:

```rust
pub struct Target {
    pub name: &'static str,
    pub format: u32,
    pub run: fn(&mut arbitrary::Unstructured<'_>) -> arbitrary::Result<()>,
}
```

`run` reads what it needs from the bytes and runs the code under test. **A panic is the failure.**
An `Err` (the bytes were too short or malformed for what the target wants) is not. `opentide_fuzz::all()`
lists the targets and `opentide_fuzz::find(name)` finds one. Three drivers run the same function:
nextest (below), cargo-fuzz through the wrappers in `fuzz/` until #2765, and the engine of #2761.

## The targets

| Area | Targets | What each does with its input |
|------|---------|-------------------------------|
| `lang` | `kql`, `spl`, `esql`, `eql`, `kuery`, `lucene`, `falco`, `cql`, `datadog`, `exabeam`, `yara`, `yaral` | The input's text (up to its first invalid UTF-8 byte) goes through `analyze()`, then hover, completion and signature help at four offsets. No parse may take a repair (`opentide_parse::repairs`) |
| `tide` | `tide` | The same, for a Tide YAML file (raw bytes, or an object from the generators), and its index, outline, links, lens and inlay hints |
| `tide` | `from_node` | An object file (raw, or generated) converted into every model; each error's span lies in the document and a value that converts writes back and reads back equal |
| `tide` | `config` | Configuration TOML: the first byte picks the file, then the buffer, then `\0`-separated field paths placed as findings; hover and completion walk the schemas |
| `tide` | `semantic` | A rule file in a template workspace that enables every platform, through `validate` and the dry run for `PREVIEW` and `RELEASE`. Generated: a rule and a configuration folder drawn together. Over 16 KiB it is skipped. Every issue has a code and a line in the file; the dry run's exit code is 0 to 2 and its payload reads as JSON |
| `tide` | `revisions` | An object file through `revisions::dispatch::{select, read}` (they agree), `load_keeping_repeated_keys` (it loses no entry), and, when it reads, `migration::{path, chain}` and `migrate_to`: a migrated object validates (written and read back it is the same) and migrating twice changes nothing |
| `tide` | `config_resolve` | Configuration folders: `configuration::{toml::parse, resolve, merge_layers, checks}`, `parse_lint_config` and `merge_sharing`. Every finding names a key of the document it is about, the merge keeps every layer's keys |
| `tide` | `vocabularies` | `Vocabulary::{parse, from_file}` and `version::parse_version`: a version reads back from what it prints, a valid vocabulary reads with every key at its versions |
| `tide` | `lint` | A generated workspace (objects with their references drawn over the whole set, a configuration folder, a `lint.toml`, files that are not objects) in a `MemoryFs`: the editor's lint findings (`Workspace::editor_lint`, `lint_file`) are the command line's (`lint`) of the codes the editor keeps, for every file at once and one at a time; every finding has a code and a place in its file; `analyze_blocks`, `block_diagnostics` and `block_diagnostics_parsed` agree and place their findings in the text |
| `tide` | `fix` | The same workspaces through `validate --fix` (`fix::{safe_edits, plan}`, `FixPlan::{diff, write}`, `unified_diff`, `WriteFs::replace`): edits stay inside their spans and nothing else changes, the result parses, the diff applies, a plan is not written over a file that changed, `--dry-run` writes nothing, and fixing twice changes nothing; `lint --fix` renames files and changes no byte, and a second run has nothing left to fix |
| `tide` | `index` | The same workspaces edited: files written, deleted and renamed, `paths.toml` pointed elsewhere or broken. After each edit the workspace invalidated in place (`Workspace::invalidate`) is the one a full load makes (`assemble`), it reads only the files the edit names, and its editor findings are a full load's; documents put in an index (`Index::{overlay, reindex_signals, refresh_references}`) give the index a full load makes |
| `lsp` | `protocol` | `\0`-separated message bodies framed as an LSP session; no handler may answer `-32603` |
| `lsp` | `framing` | The bytes as a client's raw stream, headers included |
| `cli` | `cli` | `\0`-separated arguments through the whole `opentide` command line, in-process in a scratch folder: no `error[internal]`, an exit code of 0 to 2 |
| `cli` | `serve` | The bytes as a client's stdin to `opentide serve`, served to the end with runs that run nothing |
| `connectors` | `extract` | An op byte, then a generated listing (Sentinel, Defender, Elastic: keys and strings from the platforms' own) through the import plans, the renderers, `sanitize_filename` and `rule_yaml`: every file stem is one safe path component, no two files of a run share a name, every file's YAML reads back, and a document written as YAML reads back as itself |
| `connectors` | `share` | MISP's `decode`, the sharing ledger (any bytes load, save and load as the same ledger; put records come back), `share/document::load` (a body written as YAML loads as itself) and the vulnerability service's `parse_payload` and `parse_epss`; no failure repeats the body or the key |
| `connectors` | `credentials` | `credentials::resolve`, `Tenant::from_setup` and `entra::source`, Google SecOps credentials (a key as JSON or a path, ADC), `tls::read_bundle`, `proxy::parse`, and `opentide_compile::git` on a repository of two commits with the CI platforms' variables, a GitHub event file and any rev spec: errors are typed and no planted secret is in a message |
| `core` | none yet | |

## Oracles

A panic finds crashes; `src/oracles.rs` states what a right answer is (#2767). Each oracle panics with
what it saw and returns when the statement holds, and each has a unit test that hands it a crafted bad
answer.

| Oracle | Statement | Used by |
|--------|-----------|---------|
| `lossless(text, tree)` | the tree prints back the input | every language target but SPL (#2791: its parser is private): the tree's text; for YARA only a tiling check, its CST token spans laid end to end |
| `tokens_tile(text, spans, cover)` | sorted, in bounds, on characters, no overlap; no gap with `Cover::Whole` | every language target (highlight tokens, `Sparse`; KQL's and YARA-L's lexemes, `Whole`); a token's range is also held to its span's place |
| `ranges_valid(text, ranges)`, `spans_valid` | both ends in the text, start <= end, on characters in UTF-8 and UTF-16 | every language target: diagnostics and tokens |
| `deterministic(key, f)` | the same input, the same answer; run twice on 1 input in 16 (chosen by the input's bytes) | every language target |
| `linear_work(what, n, count, budget)` | a work counter grew by at most `c*n + k` (`oracles::budgets`) | KQL and ES\|QL parses, EQL steps, SPL nested scans (debug), `scans_from_the_start` for all |
| `round_trip(load, render, x)` | what is rendered loads back equal | `from_node` |
| `idempotent`, `reparses`, `edits_in_spans`, `no_secret`, `same_codes` | a fix twice is a fix once; output parses; edits change only their spans; a planted secret does not come out; two paths give the same codes | for the surface targets (`round_trip`: `from_node`, `revisions`; `idempotent`: `revisions`, `fix`; `edits_in_spans`: `fix`; `same_codes`: `lint`; #2774, #2775) |

Counters are thread-local: a target reads them on the thread that did the work. The envelope check
stays in `serve`.

## Generators

`opentide_fuzz::generate` (public, documented: #2775 builds on it) draws Tide objects and configuration
folders from an `Unstructured`, through `Draw`:

| Module | What it draws |
|--------|---------------|
| `generate::objects` | a rule (`rule::1.0`, `rule::1.1`) with a block for up to four of the 14 platforms, a threat vector, a detection objective; `valid` builds one that reads without a finding, `finish` breaks one field of one in five and writes the YAML |
| `generate::config` | a configuration folder: `deployment.toml` (statuses, strategies, promotion, responders), `sharing.toml` (MISP connectors), a file for up to four platforms with tenants (`strategies`, `manual`, a `setup` of `$NAME` and `${NAME}` references, an Elastic stack's `url`, `space` and `version`) and modifiers; one folder in five has a field wrong; `lint` draws a `lint.toml` apart |
| `generate::vocab` | a vocabulary document and the versions its keys name |
| `generate::workspace` | a workspace in memory (`ROOT`, `/ws`): up to four rules, three threats and three objectives with the fields that name another object drawn over the whole set (`detection_model`, `chaining`, an objective's `threats`, a signal's `parent`: mostly objects that exist, some a UUID nothing holds, some in another case), a UUID used twice now and then, vocabulary words in a spelling a safe fix corrects, schedules the engine advises against, file names lint expects or not, a byte-order mark or `\r\n`, files that are not objects, a configuration folder, a `lint.toml` and a `paths.toml`; `linked`, `valid_file_text` and `Names` draw one object over a workspace, for a target that edits one file at a time |
| `generate::fault` | `inject`: one field made wrong (removed, another type, `null`, empty, an unknown name, out of range, an unknown key, repeated) |
| `generate::render` | a JSON tree as YAML (every scalar style) and TOML |
| `generate::pools` | the platform blocks of the repository's own fixtures (valid for the models), by platform, and the bundled vocabularies' names |

`tests/generators.rs` holds them to their word: every valid object reads without a finding through its
revision, every valid folder resolves without one, about one in five has a fault, and the models find
most faults. A generator that drifts from the models fails there, not in a target.

The `lint`, `fix` and `index` targets read no mode byte: every byte is a choice of `generate::workspace`. Their seeds are named for the check they reach (`filename-mismatch`, `planned-two-files`, `overlay-new`, ...): `every_seed_reaches_what_its_name_says` holds each to its name, and `the_spread_reaches_every_check` fails when a check is reached by no input of a fixed spread (a check that returns early on every input). `cargo test -p opentide-fuzz --lib -- --ignored write_seeds` writes the seeds again after a change to the generators.

A target that takes generated input reads a **mode byte** first: `0` (or no byte) is raw, the rest as the
target always read it; any other value draws from the generators. See `targets::tide::objects::mode`.

## Replaying

```bash
cargo nextest run -p opentide-fuzz                       # every saved input, and 2 s of random ones for each target
CI=1 cargo nextest run -p opentide-fuzz --profile ci     # what the pull request gate runs
OPENTIDE_FUZZ_TARGET=kql cargo nextest run -p opentide-fuzz
```

Each target has two tests:

- **`<target>_saved`** runs every saved input. They are, for a target `<t>`:
  `crates/testdata/corpus/<t>/` (each file *without its first line*, a metadata tag that is not
  query text: in SPL it opens a comment that never closes) and
  `crates/testdata/conformance/external/<t>/`, read where they are; `seeds/<t>/` (written by hand);
  `regressions/<t>/` (one for each bug the fuzzer found); and `$OPENTIDE_FUZZ_CORPUS/<t>/` when that
  variable is set. A failure names the file. An input slower than 30 s fails too. A target with no saved input at all (only `tide`, today) fails the test, so a renamed folder cannot pass with nothing in it. `OPENTIDE_FUZZ_TARGET` naming no target, or `OPENTIDE_FUZZ_CORPUS` naming no folder, fails loudly.
- **`<target>_random`** runs [arbtest](https://docs.rs/arbtest) on random bytes, for two seconds
  (`ARBTEST_BUDGET_MS`; `0` skips the run: coverage.yml sets it, since coverage must not move with
  random inputs). Under `CI` it is not a time but a count: 400 inputs whose seeds follow from the
  target's name, the same on every run and every runner, so a pull request gate passes or fails the
  same code the same way (about two seconds for the slowest target; the budget is ignored but for `0`).
  A failure prints its seed:
  `ARBTEST_SEED=0x… cargo nextest run -p opentide-fuzz <target>_random` runs that one input again.

`OPENTIDE_FUZZ_TARGET=<name>` limits a run to one target (the other targets' tests pass at once).

Git holds only `seeds/` and `regressions/`. The corpus a fuzzer grows is never committed: the nightly
(#2764) keeps it as a workflow artifact, and you replay a downloaded copy with
`OPENTIDE_FUZZ_CORPUS=<folder with one folder a target>`.

nextest runs each test with stdin closed. A command line can be a server on stdio (`serve`,
`mcp start`), so replay the `cli` target under nextest, not under `cargo test` in a shell whose stdin
is a pipe that never closes.

## `known.toml`: a bug found and not yet fixed

A target that finds a bug adds a row and files the issue; the fix is its own pull request.

```toml
[[known]]
target = "kql"
input = "known/kql/columns-first-mut"   # a path from this crate's folder
issue = 1234
```

The input is **expected to fail**: `<target>_saved` runs it apart from the others and fails when it
passes (with the file, the issue and what to do). The fix moves the input to `regressions/<target>/`,
removes the row and adds a unit test that names the fault. `fix` has one today (`known/fix/lint-fix-converge`, #2844).

### A fault class tolerated until its bug is fixed

A bug open for a while turns every random run red on the same fault. A `[[class]]` row in `known.toml`
says that target's runs may go on past it, so they can look for others:

```toml
[[class]]
target = "kql"
code = "lossless"          # the name of a check, or a diagnostic code
issue = 1234
reason = "the tree drops a byte after a lone surrogate escape"
```

- A tolerated failure prints a line to stderr (a class row hides every failure of its code in that target's random runs, not only the known input's). An oracle fails through `known::fail(code, message)`, which returns instead of panicking when the
  running target has a row for the code. A target or an oracle can ask `known::tolerated(target, code)`.
- The running target and its strictness are a thread-local `known::Scope`, not a global: `random` opens a
  tolerant one, and the replay opens a tolerant one for seeds and corpora and a **strict** one for each
  known input and each `regressions/` input. With no scope open, nothing is tolerated, so each check's own
  tests are strict.
- A known input must still fail, tolerated or not, and `every_class_row_has_a_known_input_that_reproduces_it`
  fails when a class has no `[[known]]` input of its target that fails with a message containing its
  `code`. The fix removes both rows and moves the input to `regressions/<target>/`.

## `FORMAT`

`Target::format` is the version of how `run` reads its bytes: which byte picks a file, how a field
is split, what a `\0` means. Saved inputs are bytes, so a change to the reading changes what they
exercise. A change to how a target reads its bytes bumps its `format` and converts its saved inputs in
the same pull request. A saved bug's input must still fail with the bug put back (check it by hand:
revert the fix, run `<target>_saved`, restore the fix). Every target is at format 1 but `tide`, `from_node` and `semantic`, at format 2 (#2774): they read a mode byte first, and a saved input of format 1 is the same bytes after a `0`.

## Adding a target

1. Write `fn name(u: &mut Unstructured<'_>) -> arbitrary::Result<()>` in the area's module under
   `src/targets/` and list it in that module's `TARGETS` with `format: 1`. Read the bytes with
   `input::rest` (all of them) or `input::text` (the valid UTF-8 prefix) while the target is one
   function of raw input; later targets build their input from `u` with generators.
2. Add `name: name_saved, name_random;` to `target!` in `tests/replay.rs`
   (`every_target_has_its_two_replay_tests` fails until you do).
3. Put hand-written seeds in `seeds/<name>/`. A language's corpus is read from `crates/testdata`.
4. For cargo-fuzz, until #2765: a `fuzz/fuzz_targets/<name>.rs` wrapper and its `[[bin]]` in `fuzz/Cargo.toml`.

A target is a function of its input alone: no clock, no environment, no files outside a scratch folder.
