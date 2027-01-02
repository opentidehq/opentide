---
title: "Throughput"
description: "How fast each language's parse and analysis run, in wall time and in instructions, how that is measured and held (the throughput bench, cargo xtask throughput, ADR 0014), and how it compares with the vendors' own libraries."
---

# Throughput

Each language is measured in two modes, on two input sets:

- **Modes:** `parse` (the language's own parse alone) and `analyze` (`opentide_analysis::analyze`:
  the parse, every check, the semantic tokens).
- **`corpus`:** `crates/testdata/corpus/<lang>/`, short queries. These give the per-call floor an
  editor pays on every keystroke.
- **`external`:** the real public rules under `crates/testdata/conformance/external/`, plus the
  accepted queries of a reference parser's `cases.tsv`. These give bytes a second on realistic input.
  A text is a file or one `cases.tsv` row. Exabeam's external set leaves out its `.rule.exabeam`
  files, which belong to the Correlation Rule profile, not the Search profile the bench analyses.

[ADR 0014](../internal/adr/0014-analysis-performance.md) is the pattern that keeps these numbers
down, and says how to measure them.

## Wall time

`cargo bench -p opentide-analysis --bench throughput`: a release build with LTO, 1 thread, and
ADR 0014 §6's method: a 3 s warm-up, then at least 15 rounds and 5 s, the median. The numbers below come from one 4-vCPU Linux
machine on 2026-11-18. Time varies with the machine and its load, so compare runs on one machine
only.

| Language | Corpus, parse µs/call | Corpus, analyze µs/call | External, parse MB/s | External, analyze MB/s | External texts, bytes |
|---|---:|---:|---:|---:|---|
| KQL | 5.7 | 38.4 | 21.6 | 3.5 | 15, 39,092 |
| ES\|QL | 6.2 | 28.2 | 21.0 | 5.4 | 12, 2,844 |
| EQL | 6.7 | 17.9 | 26.8 | 8.9 | 12, 2,978 |
| Kibana KQL | 4.4 | 17.1 | 7.1 | 2.9 | 55, 650 |
| Lucene | 4.8 | 16.2 | 8.8 | 3.4 | 335, 6,654 |
| SPL † | 10.3 | 32.4 | 17.1 | 4.5 | 14, 12,328 |
| CQL † | 21.5 | 25.8 | 10.6 | 9.0 | 45, 55,062 |
| Falco † | 10.6 | 15.4 | 11.4 | 0.2 | 241, 30,955 |
| YARA † | 31.4 | 47.0 | 4.0 | 3.0 | 50, 206,242 |
| Exabeam † | 20.1 | 41.6 | 6.6 | 3.7 | 4, 794 |
| YARA-L † | 14.4 | 26.4 | 22.3 | 10.3 | 79, 243,055 |
| Datadog ‡ | 3.9 | 8.7 | 17.3 | 9.1 | 2,895, 148,278 |
| S1QL § | 2.1 | 6.4 | 39.9 | 15.9 | 12, 1,189 |
| Sigma § | 5.4 | 13.8 | 28.8 | 9.5 | 46, 75,221 |

How to read the table:

- **Two-column ratio.** Where the external parse rate is high and the analyze rate low, the time
  goes on analysis, not parsing. That cost grows with the input: KQL spends about 700 µs on an
  external rule against a 40 µs floor on a corpus query, Falco about 640 µs a rule. It is the
  analysis's own work on long input, not per-call setup, and it is what step 4 of #1571 goes after.
- **Parse entry points (marked †).** Every language's parse is now its crate's plain `parses`
  (#1584). The † parse figures above were taken before that, through `debug_kinds`, which also
  formats every kind's name (a quarter to two fifths of its time) and, for YARA, parsed twice: they
  understate those languages' parse speed until the table is next recorded. YARA's `parses` drains
  `yara-x-parser`'s events and builds no tree, where the other languages' build their rowan tree,
  so its parse figure is not like for like with theirs.
- **Datadog (‡)** was measured on 2026-11-26, on another machine, when the language was added;
  Lucene measured 5.2, 11.6, 10.3 and 4.2 on the same run, so the row compares with the
  others to within that machine's difference. Its external set is Datadog's 2,895 published
  queries (`published.jsonl`, one text per query, 51 bytes on average).
- **S1QL (§)** was measured on 2026-12-19, on another machine, when the language was added; KQL
  measured 4.4, 22.3, 35.8 and 6.3 on the same run, so the row compares with the others to within
  that machine's difference. Its external set is SentinelOne's 12 published rule bodies (the
  `s1ql` and `subQuery` members of its detection-as-code examples, 99 bytes on average).
- **Sigma (§)** was measured on 2026-12-19, on another machine, with the SigmaHQ subset vendored
  (`conformance/external/sigma`, the `.broken` twins left out: 46 rules, 75,221 bytes). The same run
  measured the Datadog row at 1.8, 3.4, 17.5 and 8.8, YARA-L at 6.0, 20.4, 47.7 and 12.3 and KQL at
  6.3, 31.4, 24.6 and 5.0, so the row compares with the others to within that machine's difference.
  The row's budgets in `tests/bench/instructions.toml` were recorded on the same set.
- **Small inputs.** Kibana KQL's and Lucene's external queries are short (12 and 20 bytes on
  average), and Exabeam's set is 794 bytes, so their MB/s is dominated by the per-call floor.

## Instructions: the gate

`cargo xtask throughput --check` also counts the first use of each embedded dataset, in the `datasets` bench (`crates/opentide-analysis/benches/datasets.rs`, held under `[datasets]`: [docs/internal/datasets.md](../internal/datasets.md)), and a deploy plan's modifiers, 1 000 rules × 10 tenants × 5 modifiers through `opentide_compile::modifiers::rule_for_tenant` (`crates/opentide-compile/benches/modifiers.rs`, held under `[modifiers]`, `--language modifiers` for that table alone: [docs/internal/modifiers.md](../internal/modifiers.md), #3401). It builds the same bench with its symbols kept, then counts each
language's instructions with callgrind (valgrind required). For every language, mode and input set
it runs the bench's `--count`: two warm-up passes, then one pass inside a function of its own,
whose instructions callgrind alone counts (`--toggle-collect`). Each pass is counted three times (`--runs`), and
the lowest is held to [`tests/bench/instructions.toml`](../../tests/bench/instructions.toml):

- **Over budget.** An instruction count more than 1% over its budget fails, an allocator-call
  count more than 2 calls and 0.1% over fails, and so does a count with no budget, or a budget no
  pass counted any more.
- **Under budget.** A count as far under its budget is a notice on the run. A gain is as much a
  change of the budgets as a rise: the pull request that made it records them again (below), so that
  the gain is kept and the next regression is measured from it. It does not fail, because a gain
  that merged unrecorded would then fail every later pull request. The nightly's
  [drift check](#drift) fails while one stays unrecorded.
- **The band.** 1% (`DRIFT_TOLERANCE` in `xtask/src/throughput.rs`) where the budgets were
  recorded, which the file's environment line names. There two runs differ by under 0.1%, so a
  step of 1% is the code's, and a 1% to 3% rise cannot add up with the next one. On another
  environment (a local run on another glibc or valgrind) the band is the wider 3% (`TOLERANCE`),
  since the environment itself moves every count by several percent; such a run says so and
  compares nothing it can pin.

Instruction counts do not depend on the machine's load, which time does. Only the bench binary's
own instructions are counted: glibc (malloc, the string routines) and the loader are left out. Their
counts move with the glibc version, with the CPU glibc picks a routine for, and with the allocation
order each process's hash seeds give: counted with them, one run of a pass differed from the next by
1.5%, and CI's runner from a local run by up to 3.3%. Without them, runs differ by under 0.1%.

What an allocation costs inside malloc and free is then out of the instruction count, so each pass
has a second budget, `<mode>_<set>_allocations`: how many times the counted pass enters `malloc`,
`calloc`, `realloc` or the aligned allocators, whoever called them. Callgrind counts it as the
number of times each allocator's first instruction runs (`--dump-instr=yes`), not from its call
arcs: whether callgrind records `__rust_alloc`'s tail jump into `malloc` as a call of its own
depends on where the code lies. On #1624, the arcs over the warm-up and counted passes of CQL's
and Falco's corpus analyses rose by 7,312 and 10,049 while their allocations fell. An instruction
runs as often however it is reached, and the count covers the counted pass alone, as the
instructions do. On #1624's base and head it is the same for every CQL and Falco parse and falls
by 96 to 741 for each analysis, as #1624's own change does.

The new budgets are a third of the old for a parse, which does no one-time work, and lower still
for an analysis: the arc count also took in the warm-up's one-time work (catalogs, compiled
queries) wherever it allocated through a call site the counted pass shares, and every Rust
allocation goes through the same few. glibc's calls between its own allocators count too
(`posix_memalign` with a small alignment and `realloc` of a null pointer go through `malloc`), but
Rust's system allocator makes neither, so one Rust allocation is one entry.

The count does not vary from run to run (ten runs of Exabeam's corpus analysis gave one count).
From machine to machine, the earlier arc count varied once by one call (Exabeam's corpus analysis,
on CI's runner), so a small budget is held within 2 calls: every input set has more analyses
than that, and one allocation more a call fails the check. A budget over 2,000 is held within 0.1%
of itself: 33 calls more in 585,292 are no regression. When the check fails, CI uploads the
callgrind profiles (`target/throughput/`), which `callgrind_annotate --inclusive=yes` traces to a
function. Each pass is counted three times (`--runs`): a record writes the highest, a check takes
the lowest. The budgets file names the valgrind, glibc and architecture it was recorded on, and a
check elsewhere warns. CI's `throughput` job is pinned to
`ubuntu-24.04` (glibc 2.39, valgrind 3.22), where the budgets are recorded, so that its valgrind
counts as it did there.

### Record the budgets

A rise fails the check, with this as its message; a fall is a notice that asks for the same record.
In the pull request that moved the count:

1. Record on the pinned image, `ubuntu-24.04` with valgrind 3.22 (the budgets file's environment
   line names it), in one of two ways. Both write the highest of each pass's three runs, keep the
   file's environment line, and are the only ways the file is written: never type a number into
   it (a test holds the file to the layout a record writes).
   - **From CI's runner** (no `ubuntu-24.04` host needed). Run the full CI on the branch,
     `gh workflow run ci.yml --ref <branch>`, which runs the `throughput` job on the pinned runner.
     Its check leaves every run of every pass in `target/throughput/counts.json`, and on GitHub
     Actions prints the same document in its log (the lines after `throughput-counts| `, in a
     folded group). When the check failed, download the counts with the profiles,
     `gh run download <run> -n throughput-profiles -D throughput-profiles`; when it passed, no
     artifact is uploaded, so save the job's log, `gh run view <run> --job <job> --log >
     throughput.log`. Then `cargo xtask throughput --record-from <the folder, counts.json or the
     log>`. It counts nothing, and refuses counts taken in another environment than the budgets
     file names, counts of fewer or more runs than a record takes (`--runs`), counts of only some
     languages without `--language`, and a counts file whose count is not its lowest run (a file
     edited by hand). The counts are those of the commit the run checked out (`sha` in the file):
     record from a run of the branch's head, and commit nothing but the budgets after it.
   - **On a host of the image** (a container or VM of it will do; the check says which
     environment it was recorded in), `cargo xtask throughput --record`. It counts every pass three
     times. When the environment line changes, the host is not the pinned image: do not commit
     that file.

   `--language <name>` with either records one language and leaves the others' budgets as they
   are; use it only when nothing but that language's code changed.
2. Put the reason in the pull request: what moved each count, and whether it was intended (the
   tables at the end of this page are the form). A rise nobody intended is a regression: recover
   it instead of recording it.
3. Two pull requests that both record conflict in `tests/bench/instructions.toml`: take the base's
   file and run the record again on the merged tree, never hand-merge the numbers.

CI's `throughput` job runs the check when any crate the analysis is built from changes, when the
bench, the budgets or the command change, and on every push; the table goes to the step summary. A
change that moves a count, up or down, records the budgets again and gives the reason in its pull
request. Only a rise fails the job: a gain that merged unrecorded must not fail every pull request
after it. The drift check below fails every night until it is recorded.

### Drift

A wider band than 1% is room for a count to creep: a few tenths of a percent a merge stay inside it
for weeks, and the next record takes the creep in as the new budget (#2505 re-recorded 41 counts
that had risen by up to 3.0%, none of them in a recent merge: #2507). So the gate's band is the
drift check's (above), and a pull request that moves a count says so where the author knows why. The
drift check is the backstop for what a pull request does not fail on or cannot see: a gain merged
without a record, two pull requests that pass apart and not together, a change of the runner image. `tests/test_ci/test_throughput_drift.py` holds its threshold equal to the
gate's. So each push to
`development` leaves the counts it measured, each beside the budget it was held to
(`target/throughput/counts.json`, uploaded as the `throughput-counts` artifact for 30 days), and
the nightly's `throughput-drift` job (`scripts/ci/throughput_drift.py`) fails when a count stayed
past the gate's band, on the same side of its budget, in each of the last three counted pushes: more
than 1% for an instruction count, more than 2 calls and 0.1% for an allocation count. The nightly
report then files the issue. A count under its budget fails as one over it does: until the gain is
recorded, a regression as large as the gain passes the gate. A record between two pushes starts the
drift over, since each file has its own budget, and a record since the newest push ends it.

A rising count is traced with the Throughput job's table on each push (the count of every row, so the
merge that moved it is the first push whose number stepped) and `cargo xtask throughput --language
<name>`; recover it, or record the budgets again with the reason (above). A falling one is recorded.
A rise the nightly finds is a gap in the gate: say which of the cases above it was in the issue.

## The language server's cold start

The time from spawning the language server to the first diagnostics of a rule it was asked to open
(`start_to_first_diag_ms`), as an editor sees it on start-up, is held in the nightly by bench.yml's
`Benchmarks (language server cold start)` job (#1754). The scripted client of
`scripts/perf/lsp-bench.mjs` (VS Code's recorded capabilities, pull diagnostics) measures four
scenarios, 10 runs each, every run a fresh server (`scripts/perf/cold-start.sh`):

| Scenario | Server | Workspace | Target (#1746) | EPYC 9V74 | EPYC 7763 |
|---|---|---|---:|---:|---:|
| `native_small` | `opentide-lsp`, `--release` | the Tide corpus | 62 ms | 42.5 ms | 55.8 ms |
| `native_large` | `opentide-lsp`, `--release` | 1,000 object files | 127 ms | 66.5 ms | 90.6 ms |
| `wasi_small` | `opentide-lsp.wasm` (`wasm32-wasip1`, `--profile wasi-lsp`) under wasmtime | the Tide corpus | 192 ms, waived | 192.6 ms | 240.2 ms |
| `wasi_large` | the same | 1,000 object files | 350 ms, waived | 419.4 ms | 522.3 ms |

The workspaces are `scripts/perf/make_workspace.py`'s: the Tide corpus as the CLI E2E suite lays it
out, and the corpus's rules copied up to 1,000 object files. The WASI module runs under wasmtime
(`wasmtime run --dir / -S inherit-env`, the version bench.yml installs), the host #1746 measured
with. `WASI_HOST=node` runs it under Node's WASI (`scripts/engine/wasi-run.mjs`) for comparing two
builds on one machine; Node's own start and its compile of the module add about 100 ms, so those
numbers are not comparable with the budgets (on a 4-vCPU Xeon: 276 and 395 ms where #1746 measured
192 and 350 under wasmtime).

`scripts/perf/check_cold_start.py` holds each p50 to `tests/bench/lsp-cold-start.toml` with the
rules of every other benchmark budget, `tests/bench/budgets.toml`'s `[policy]`, which it reads:

- **The target.** The p50s #1746 measured after its fix on one 4-vCPU Xeon
  ([docs/internal/datasets.md](../internal/datasets.md), "Language server") are the targets. A p50
  more than `regression` (10%) above its target fails, when the difference is also above
  `noise_floor_s` (20 ms). The runner class measures WASI above #1746's figures, so those two
  targets carry a `target_waiver`, as `budgets.toml` waives a target the runners miss. The summary
  still shows them.
- **The CPU's own figure.** Each p50 is also held to the one recorded on the report's CPU model
  (`[[cpu_baseline]]`, from CI runs of the job: the table's last two columns) + `regression`. On a
  CPU model recorded nowhere, it is held to the slowest recorded + `cross_cpu_regression` (20%).
  GitHub's runners of one class come on several CPUs: the 7763 measured 1.25 to 1.36 times the
  9V74 here.

A scenario with no report or no reference, a report with failed runs or another run count, and a
report no scenario budgets fail too.

One machine can be slower than another of the same CPU model. When all that fails is a p50 over its
limit, the first job passes, and the job `Benchmarks (language server cold start, second machine)`
decides. It builds and measures all four scenarios on another machine and holds them to the same
budgets. Any other failure fails the first job at once.

Re-record the figures only from a CI run of the job, in a change of its own that says why. Add a
`[[cpu_baseline]]` when a run's summary names an unrecorded CPU. The reports, every sample kept,
are the run's `bench-lsp-cold-start` artifact, and the second machine's are
`bench-lsp-cold-start-again`.
To measure locally:

```bash
cargo build --release -p opentide-lsp
cargo build --profile wasi-lsp -p opentide-lsp --target wasm32-wasip1
scripts/perf/cold-start.sh /tmp/cold-start target/release/opentide-lsp \
  target/wasm32-wasip1/wasi-lsp/opentide-lsp.wasm
python3 scripts/perf/check_cold_start.py tests/bench/lsp-cold-start.toml /tmp/cold-start
```

Numbers from a machine other than CI's runner class (`ubuntu-24.04`, 4 vCPU) are for comparing two
builds on that machine, not for the budgets.

## The language server's messages

What one message costs the server itself, with no pipe, client or process start around it, is
measured by `crates/opentide-lsp/benches/intrinsics.rs`. The server runs in the benchmark's process
over a workspace on disk with one rule open. A round is a keystroke and every request an editor
sends after it, each timed alone, in three kinds: no edit, a key in the query, a key in the rule's
`name`.

```bash
cargo xtask corpus generate --help   # a workspace of any size
cargo bench -p opentide-lsp --bench intrinsics -- /path/to/workspace 10
```

`--count EDIT MESSAGE` runs one message inside `counted`, for callgrind
(`--toggle-collect='*intrinsics::counted*'`): instructions do not move with the machine's load, so
compare two builds by them when the times are close. No budget holds these numbers. What keeps a key
from checking every object is a test of the work done
(`a_keystroke_checks_the_file_it_changed_not_every_object` in `crates/opentide-lsp/tests/protocol.rs`),
and what keeps the narrowed findings right is the comparison with a full run in `checks.rs`.

## Adding a language

A language joins the bench and the gate with one row in the bench's `LANGUAGES` table: its id,
extensions, corpus, external directories, the file names to leave out, and its parse entry point.
Then `cargo xtask throughput --record --language <name>` adds its budgets: a record merges into
the file, so the other languages' budgets stay as they are.

## One walk per analysis

ADR 0014 §5a: one walk of the tree serves a language's checks and its highlight. KQL, ES|QL,
Lucene and Kibana KQL walk with `opentide_parse::walk_once`; EQL, SPL, CQL and YARA-L walk once
with preorder walks of their own, written before it. Falco walks its tree with `walk_once` in
`check.rs`, which hands each element to `highlight::capture`; its checks read libsinsp's AST off
that tree (`lower.rs`) and parse a text again only where the tree cannot stand for it (#1612).
Exabeam already walks its rowan tree once, for the highlight, and its checks read a parse of their
own. That second parse is the cost left there, and moving the checks onto the tree is its own
change.

## Against the vendors

The vendors' own libraries, on the same inputs, through the same calls where a library offers them.
Release builds on one machine. The method is in
[ADR 0014](../internal/adr/0014-analysis-performance.md) §6.

Measured by the orchestrating session's vendor harness on integration 947ad05a1 (2026-11-19), both
libraries on the same machine in one run, release builds, µs per call:

| KQL: 20 Azure-Sentinel detections averaging 708 characters (not this bench's input set) | opentide | Kusto.Language 12.4.1 (.NET 8) |
|---|---:|---:|
| Parse alone | 33.8 µs | 43.2 µs |
| Full analysis (Kusto: ParseAndAnalyze with the schema, plus GetDiagnostics, plus classifications) | 188.6 µs | 254.7 µs |
| Kusto without the classifications (ParseAndAnalyze plus GetDiagnostics) | 188.6 µs | 207.0 µs |

| KQL: one-line query pair (`SecurityEvent \| take 10` and `take 11`) | opentide | Kusto.Language 12.4.1 (.NET 8) |
|---|---:|---:|
| Parse alone | 1.33 µs | 1.85 µs |
| Full analysis (as above) | 6.25 µs | 8.15 µs |
| Kusto without the classifications | 6.25 µs | 6.85 µs |

opentide's analysis always includes its highlight (the semantic tokens), so it is the full row on
both lines. An earlier run, on another machine, had the one-line pair at 9.3 µs against Kusto's
8.7 µs; measured on one machine, opentide is now ahead.

| KQL, the earlier run (another machine) | opentide | Kusto.Language 12.4.1 (.NET 8) |
|---|---:|---:|
| 10,000 analyses in one process, time and peak memory, runtime start-up included | 3.0 s, 27.6 MiB | 4.7 s, 207 MiB |

Caveats:

- None of these rows can be set against the wall-time table above, which is another machine and
  another input set.
- The 10,000-analysis row includes each runtime's start-up (and .NET's JIT), which the per-call rows
  do not, and has not been measured again since.

The other languages' vendor comparisons follow as each is measured (#1571).

## Orders of magnitude

What the numbers mean against other parsers, as rough orders of magnitude, not as measurements.
None of these parsers was run here.

- **Measured here:** only Kusto.Language, above. Kusto.Language is hand-written C#, not generated,
  and opentide's KQL parse takes about a fifth less time on the same detections.
- **Not measured here:** the other vendors' parsers. They are a mix: Lucene's classic query parser
  is JavaCC-generated, Elastic's ES|QL and EQL parsers are ANTLR-generated, and others are closed.
  Whether a generated parser's fixed cost per call (building the lexer, the parser and their caches)
  outweighs opentide's per-call floor (5 to 30 µs to parse a short query) is a hypothesis each
  language's comparison tests, not a result.

## What raised the counts before #2505 recorded them

#2505 re-recorded 41 counts that had risen by up to 3.0% inside the gate's tolerance. #2507 traced
each rise to a push with the Throughput job's table (every push to `development` prints every count,
stable to about 0.01%) and reproduced the two largest on the recording host with callgrind.

| Count | Rise | Push | Verdict |
|---|---|---|---|
| datadog `analyze_*` | +2.6% | #2112 (editor hooks on `QueryEngine`) | Not intended: no analysis code changed, the build inlined the walk differently, and `walk_once` copied every element twice. Recovered by `walk_once` (-2.3%, and esql, kql, kuery, lucene, falco -0.5% to -2.2%) |
| kql `parse_external` | +1.56% | #2275 (reserved words as names) | A binary search per bare name. Recovered 1.1% by skipping names that cannot be reserved; the rest is the check |
| esql `parse_*` | +1.1% | #2126 (`clippy::string_slice`) | Intended: the checked slice replaces a panic on user text (#1946) |
| kql `parse_*` | +0.7% | #2123 (`clippy::string_slice`) | Intended, as #2126 |
| esql `parse_*` | +0.5% | #2020 (migration scaffolding removed) | Code layout; no code on the path changed |
| datadog `analyze_*` | +0.4% / +0.3% | #2244 (typed AST), #2484 | Intended: the accessors step instead of collecting |
| esql `parse_corpus`, kql `parse_external` | +0.9%, +0.2% | #1868 (the unified core landed, 5,069 commits) | Within the tolerance at the landing; not bisected inside it |

## What moved the counts before #2584 recorded them

#2584 re-recorded the budgets after the nightly's drift check found 13 counts more than 1% under
their budget in three counted pushes running. Each step was read from the `throughput-counts`
artifact of every push to `development` from 2026-12-04. The verification PRs rewrote the lexers'
scans in code Verus proves, and the counts fell with them; the allocator calls fell with them
too (kql, spl, cql, datadog, yara). One language's counts rose, ES|QL's, three of them by more than 1% against the old budgets, and the rise is accepted.

| Count | Change | Push | Verdict |
|---|---|---|---|
| kql, kuery `parse_*`, cql, spl and datadog `parse_*`/`analyze_*` | -0.6% to -4.6%, datadog `parse_external` -5.5% | #2678 (the parser toolkit) | Gain; the lexer rewrite's saving was not traced inside the PR |
| spl `analyze_corpus`, cql `parse_*`/`analyze_*` | -3.4%, -0.5% to -2.5% | #2685 (the CQL, SPL, Datadog and Exabeam scanners) | Gain |
| yara `analyze_corpus` | -1.7% | #2680 (positions, YAML spans and text writers) | Gain |
| datasets `vocab-*` | -0.6% to -0.7% | #2682 (the schema group) | Gain |
| datadog `parse_*`/`analyze_*` | -1.7% to -1.8%, then -2.0% to -2.8% | #2740 (`opentide_parse::lex`), #2733 (the Kibana KQL, Datadog and Lucene lexers) | Gain |
| spl `parse_*`/`analyze_*` | -1.9%, then -1.8% | #2745 (backticks), #2749 (the raw-text branch) | Gain |
| kuery `parse_*`/`analyze_*` | -3.0% (`parse_corpus`) | #2733 | Gain |
| esql `parse_*`/`analyze_*` | +0.7% to +2.1% | #2731 (a work bound for every ES\|QL lexer scan) | Intended: `Scans::new` finds the last backtick of a source once, and `quoted_identifier_at` stops there, which removes a quadratic case for a linear bound. Counted at #2731 against its parent: +53.7k instructions in `parse_corpus` and `analyze_corpus` alike, +16.5k in `parse_external` and `analyze_external` (5.4 to 5.8 per source byte), and no allocator call more. The record, made at a later push, sets the esql budgets +0.5% to +2.0% over the old ones |

## What moved the counts since

| Count | Change | Push | Verdict |
|---|---|---|---|
| datadog `analyze_external` | +6.4%, then +2.2% | #3435 (the live tenant's findings), #4138 (the `@ocsf.*` checks) | Intended for what the new checks cost, a regression for the rest: #5198 |
| datadog `analyze_external` | -5.3% | #5198 (the checks) | Gain. Each word was searched twice for `&&` and `\|\|` by a text search whose set-up costs more than a word's length, and each AND made a cursor for every operand and its tokens to find a lower-case `and`. The findings are the same |
| `parse_*`/`analyze_*` of every language on `opentide_parse` | -0.1% to -2.1% | #5198 (room for a parse's events at once) | Gain: the list of events grew by doubling, copied each time |
| falco `analyze_corpus`, `analyze_external` | +1.8%, +1.4% | #5249 (lists expand as Falco expands them) | Intended: a list's name counts only between delimiters, and the text is written anew in one pass for each list, within a limit. It first cost +99% and +57%: each of the 141 names was searched with `str::find`, whose set-up costs more than the search. `contains` now goes first |
| datasets `falco` | -2.1%, 1,927 allocator calls fewer | #5249 | Gain: a list's items are expanded when its name is first read |
| spl `analyze_corpus`, its allocator calls | -1.2%, 301 fewer | #5911 (the nightly's fuzz findings) | Gain: a first stage with no leading `\|` is search terms, so the checks no longer look for a command in it. The record was missed in the pull request, and the drift check found it (#5977) |
| esql `parse_corpus` allocator calls | 10 fewer | #5911 | Gain: a block comment's end is found with no list of the lexer's possible readings |
| kql `analyze_corpus`, `analyze_external` allocator calls | -3.6%, -4.9% | #5974 (a `join` names its columns past both sides) | Gain: the names of both sides are borrowed where `push_all_unique` copied each. The record was missed in the pull request |
| the same | +1.1%, +3.0% | #6104 (`mv-expand` names its number and its lists as Kusto does) | Accepted: every name of the input is copied on each `mv-expand` and `mv-apply`, though only a name that is taken needs them (#6247) |
