---
title: "0020: A fuzzing engine in Rust: LibAFL's core with SanitizerCoverage hooks written here"
description: "crates/opentide-fuzz-engine replaces cargo-fuzz and libFuzzer with LibAFL's core (libafl and libafl_bolts, pinned, no libafl_targets) and SanitizerCoverage hooks in Rust. It is built by cargo xtask fuzz, which runs as RUSTC_WORKSPACE_WRAPPER so that only the crates under test carry coverage, on the pinned stable toolchain with no C compiler and no nightly. AddressSanitizer is dropped. The hooks are the workspace's first hand-written unsafe, bounded to six sites in two files; the engine is Linux-only; cargo-deny excepts one unmaintained advisory (bincode 2, through libafl)."
---

# 0020: A fuzzing engine in Rust: LibAFL's core with SanitizerCoverage hooks written here

| | |
|---|---|
| Status | Accepted; implemented ([#2761](https://github.com/opentidehq/opentide/issues/2761)) |
| Date | 2026-12-05 |
| Decision | [#2759](https://github.com/opentidehq/opentide/issues/2759) (the epic), [#2761](https://github.com/opentidehq/opentide/issues/2761) |
| Issues | [#2759](https://github.com/opentidehq/opentide/issues/2759); the harness it runs, [#2760](https://github.com/opentidehq/opentide/issues/2760); [#2762](https://github.com/opentidehq/opentide/issues/2762) adds restarts, several cores, signatures, dictionaries and minimisation (implemented); the one advisory exception is accepted risk with a tripwire ([`supply-chain.md`](../supply-chain.md), closed [#2786](https://github.com/opentidehq/opentide/issues/2786)) |

## Context

Fuzzing today is cargo-fuzz in `fuzz/`, a workspace of its own on a nightly toolchain, with
libFuzzer (C++) as the engine and AddressSanitizer on. Measured on `development` in December 2026,
in a 4-core container (the epic's *Why*):

- **It reaches little.** The best of 20 targets covers 10.9% of the branches in opentide's crates
  (libFuzzer edge counts, 90 s per target): the connectors 0.4%, the command line 3.2%, the
  language server 9.1%, the parsers 24 to 38%. With the fixed #2272 put back, four 10-minute runs
  (1.9 million inputs) missed it; a 60-line query generator found it in 4 seconds.
- **The sanitizer is the cost.** AddressSanitizer costs 8× in inputs a second, and the workspace
  forbids `unsafe` (`unsafe_code = "forbid"`): the memory errors it finds are in dependencies
  (`ring`, `psm`), which the nightly's cargo-fuzz run never instrumented either.
- **The plumbing is a second system.** `fuzz/` is built by nothing a pull request runs (#2565), needs
  a nightly toolchain that moves under it, and links libFuzzer's C++ runtime.

What a replacement has to do: run on the stable toolchain `rust-toolchain.toml` pins; compile no C
or C++ in the engine, so that a build needs no `cc`, `clang` or `cmake`; instrument only the crates
under test, so that a pull request's run reaches the code it changed; and keep what libFuzzer gave:
edge coverage with hit counts, comparison tracing that solves magic constants, a mutator, and a
corpus.

## Decision

**The engine is LibAFL's core, with the SanitizerCoverage runtime written in Rust, in one binary
that `cargo xtask fuzz` builds and runs. AddressSanitizer is dropped.**

1. **LibAFL, without `libafl_targets`.** `crates/opentide-fuzz-engine` depends on `libafl` and
   `libafl_bolts`, both `=0.16.1` and `default-features = false`, with the features `std` (the
   in-process executor and the on-disk corpus), `derive` and `serdeany_autoreg` (the registry of
   the state's typed metadata, which the `ctor` crate fills at start-up; `ctor` writes link
   sections and runs no C; without it the state panics with "Empty types registry"). It never depends on `libafl_targets`, whose build script compiles C
   with `cc`. `cargo tree -p libafl -p libafl_bolts -e normal,build --target all` lists no `cc`,
   `cmake` or `bindgen`, and the crate builds with `CC=/bin/false CXX=/bin/false`.
   The feedback is edge coverage with hit counts (`MultiMapObserver` over every counter region,
   `MaxMapFeedback`); the objectives are a crash and a run past two seconds; the mutations are
   CmpLog's input-to-state replacement (`ShadowTracingStage`, `I2SRandReplace`) and then havoc.
2. **The hooks are ours** (`src/hooks.rs`). Code built with `-Cpasses=sancov-module` and the
   inline 8-bit counters and compare tracing calls `__sanitizer_cov_8bit_counters_init`,
   `__sanitizer_cov_trace_{cmp,const_cmp}{1,2,4,8}` and `__sanitizer_cov_trace_switch`. Written in
   Rust, they record each counter region (merged when the linker gives every module the same
   bounds, which makes the 771,211 counters of the full target set one region, not one per module) and
   append each comparison's operands to an atomic log, 16,384 entries, that implements LibAFL's
   `CmpMap`. The engine itself is never instrumented, or its hooks would call themselves.
3. **`cargo xtask fuzz` builds with a compiler wrapper.** `fuzz build` runs cargo with
   `RUSTC_WORKSPACE_WRAPPER` set to the xtask binary, profile `fuzz` (release, `debug = 1`, debug
   assertions, overflow checks, `panic = "abort"`) and `--target` set to the host triple. Cargo
   passes `rustc` first, so xtask, seeing `OPENTIDE_FUZZ_WRAPPER`, acts as the wrapper. Every
   workspace crate gets `--cfg fuzzing` (`opentide-lsp` leaves its debug-only handlers and its
   prefetch thread out). The coverage flags go only to crates named `opentide_*`, built with
   `--target` (an explicit target builds build scripts and proc macros for the host, without it),
   that are not proc macros and are not `opentide_fuzz_engine`; `OPENTIDE_FUZZ_INSTRUMENT` narrows
   the set for a pull request that changes some. Third-party crates are built as they always are,
   uninstrumented: the code under test builds its own C (`ring`, `psm`, and `zstd-sys` in
   `opentide-dataset`'s build script) as a release does.

   **The compiler cache.** sccache cannot cache a call that goes through the workspace wrapper:
   cargo runs `sccache xtask rustc ...`, and sccache reads `rustc` and the crate's source as two
   inputs. Measured on the engine with the `kql` target (`fuzz build`, sccache 0.19.0): all 22
   workspace-crate compiles were "non-cacheable (multiple input files)", while the third-party
   crates hit. So when `RUSTC_WRAPPER` is set, `fuzz build` makes xtask the outer wrapper for every
   crate (`OPENTIDE_FUZZ_CACHE` holds the cache's name, `OPENTIDE_FUZZ_MEMBERS` the workspace
   directories), and xtask runs `<cache> rustc ... <flags>`; the flags are then part of the cache's
   key. A rebuild after `cargo clean` hit 237 of 237 cacheable compiles and took 30.5 s, against
   3 min 36 s cold.
4. **AddressSanitizer is dropped.** Our crates forbid `unsafe`; the memory errors a sanitizer finds
   would be in dependencies, and the 8× it costs buys inputs the oracles of #2767 find more
   bugs with. A run still turns panics, overflow (overflow checks are on), debug assertions and
   stack exhaustion into crashes.
5. **The engine is Linux-only.** LibAFL, the hooks and the loop sit under
   `cfg(target_os = "linux")`, and so do the two dependencies; elsewhere `main` says that fuzzing
   runs on Linux and exits 2. The macOS and Windows workspace tests of the nightly never compile
   LibAFL's 64 crates.
6. **The first hand-written `unsafe` in the workspace, bounded.** The crate copies the workspace's
   lint table with `unsafe_code = "deny"` (as `bindings/node` does, and
   `xtask/tests/lint_policy.rs` holds the copy equal), allows `unsafe` per site with a reason, and
   gives each a `SAFETY:` comment and a row in `docs/internal/unsafe.md`. There are six sites in
   two files, and no other crate gains any:

   | Site | What is unsafe |
   |---|---|
   | `hooks.rs`, three `#[unsafe(no_mangle)]` | the exported `__sanitizer_cov_*` symbols (one macro makes eight) |
   | `hooks.rs`, two blocks in `__sanitizer_cov_trace_switch` | the read of the case count and the slice over LLVM's table |
   | `engine.rs`, one block | `OwnedMutSlice::from_raw_parts_mut` over a registered counter region |

   An `unsafe` outside these needs this ADR amended.
7. **Supply chain** (`deny.toml`, `Cargo.lock`). LibAFL's tree adds 64 crates. Licences and bans pass
   with no new `skip`: the tree adds no second version of a crate we ship. One advisory fails:
   RUSTSEC-2025-0141, `bincode` 2.0.1 (its team ceased development), through `libafl`. The
   engine is a tool (`publish = false`, in no wheel, package or binary), `libafl` serialises its
   own state with it, and the exception in `deny.toml` is accepted risk under the policy in
   [`supply-chain.md`](../supply-chain.md) (an unmaintained advisory reached only through a tool
   that ships in no artifact): its reason names the path and the upstream issue,
   [LibAFL#3273](https://github.com/AFLplusplus/LibAFL/issues/3273), and no issue of ours tracks
   it. CI's `-D advisory-not-detected` removes it: the check fails when a `libafl` release without
   `bincode` is locked.

## Consequences

- A pull request's fuzz run, the nightly and the weekly run (#2762 and after) all use one binary
  and one corpus format, built on the toolchain every other job uses: a new rustc release is a
  change of `rust-toolchain.toml`, and `fuzz-smoke` runs when it changes, because the hooks and
  the wrapper's flags are rustc's interface.
- `cargo xtask fuzz smoke` is the engine's own test: a built-in `magic` target (a 32-bit and then a
  64-bit constant behind `arbitrary` draws) that only comparison tracing solves, from a fixed seed
  within 60 s, and `kql` for 30 s with no crash. A change to the hooks that breaks tracing fails
  the first, and one that breaks instrumentation or the loop fails both.
- CmpLog is not complete: a comparison against a constant the input is too short to hold is logged
  but cannot be solved by replacement alone (an input that is exactly the first constant has no
  bytes for the second), so a seed can fail where its neighbours succeed, and `smoke` tries four
  fixed seeds (15 s each, the budget it had) and passes when one solves it. What it is for still
  fails it: `cargo xtask fuzz smoke --no-cmplog` runs the engine without comparison tracing, and
  no seed solves `magic` then.
- Whether `magic` was solved also depended on the instrumented binary's layout, which any change
  to the crate moves (#3059: seed 1 solved it in 0.2 s on one commit and not in 60 s on the next).
  The cause was not CmpLog, which logged the right comparison on every layout, but the pruning
  below: the round that fuzzes did not observe the piece of counters holding the branch the
  solving input takes, unless the seed touched code in the same piece, so that input showed no new
  edge and was dropped (`--no-prune` solved it at once). The linker's placement decided it. A
  pruned round now reads the counters it does not observe after each input and keeps one that hit
  one.
- One engine process stops at its first crash: LibAFL's in-process handler saves the input to
  `<out>/crashes` and ends the process (status 134 on a panic, 55 on a signal). `cargo xtask
  fuzz run` is a supervisor over such processes (the next section).
- **A map costs per input in proportion to its size.** Resetting, classifying the hit counts and
  scanning for novelty touch every counter on every input, about 0.67 ns each, wherever the
  target runs: a target that does nothing costs 510 µs an input at 771,211 counters and 229 µs
  at 330,042 (measured in review). One binary links every target, so `kql` carries the counters
  of the command line, `serve` and the connectors it never reaches (56% of the map). Narrowing
  the set to what `kql` reaches is worth +46% (428 to 627 inputs/s), and
  `OPENTIDE_FUZZ_INSTRUMENT` does it: each set builds in a directory of its own
  (`target/fuzz-instrument/<names>-<hash>`), because cargo's fingerprint does not see the
  variable. A per-target set or a smaller map is for #2762 and #2766 (#2810).
- **The comparison log fills on the parsers and keeps no per-site count.** It holds the first
  16,384 comparisons of a run and drops the rest. Measured on the CmpLog runs of 60 s each
  (seed 1, rustc 1.99.1): `kql` filled it on 250 of 250 runs and dropped 138,000 comparisons a
  run on average; `spl` on 549 of 550 (35,000 dropped); `yara` on 60 of 1,000 (360). So for
  `kql` and `spl` input-to-state replacement sees the first part of each run's comparisons only.
  `libafl_targets` keys by site and bounds each site's entries, so a loop's comparisons do not
  crowd out the rest. `magic` does not show it, and what it costs the parsers' coverage is not
  measured (#2811).
- **Exit statuses.** A timeout ends the process with 55 (LibAFL's handler, after the save); a
  panic aborts (the `fuzz` profile has `panic = "abort"`) and the process dies of SIGABRT, 134 in a
  shell, with the input saved first. Both are intended, and `xtask` reads the saved inputs, not the
  status, to tell a finding from a failed run.
- **The loop must run on the process's main thread.** LibAFL's handler saves the input and ends
  the process from the thread that takes SIGALRM. On the main thread, as in the engine's `main`,
  a timeout leaves exit status 55 and one complete input file with its metadata, every time
  (`src/timeout_test.rs`: 10 of 10 under nextest's `ci` profile, 15 of 15 on a pinned, loaded CPU).
  In a libtest thread the same loop exited 101 and left only an unfinished `.tmp` write, which
  is why that test has no harness (`harness = false`). A target that starts threads of its own
  (the connectors' tokio runtime, `serve`, the language server's sessions) can let one of them
  take the signal, and a timeout there may leave a half-written save (#2838). A run on several cores (#2762) should be one
  loop per process, not per thread, for the same reason.
- Only Linux fuzzes. A contributor on macOS or Windows runs `cargo xtask fuzz` in a container, or
  replays the saved inputs under nextest (#2760), which runs everywhere.
- A change to LibAFL's version is a change of this crate's `Cargo.toml` and a re-read of the
  hooks against its `CmpMap` and `MultiMapObserver`.

## Operations ([#2762](https://github.com/opentidehq/opentide/issues/2762))

What a 30-minute unattended run needs, added to the engine with no new `unsafe` (the six sites
stand) and no new dependency but `serde_json` and `tempfile`, already in the workspace:

- **A supervisor, in the engine binary.** `opentide-fuzz-engine run <target>` starts one `worker`
  process per core (`--cores N`) and starts it again from its on-disk corpus when it ends on a
  crash, at most 100 times in a run (`--max-restarts`), until the time is up or, with
  `--plateau-seconds` (`cargo xtask fuzz run` takes `--plateau-minutes`), until no core has made a corpus entry for that long (an entry is a new edge or a
  new hit-count bucket). It is in the engine, not in xtask, so that its tests run the binary
  (`crates/opentide-fuzz-engine/tests/operations.rs`) and `cargo xtask fuzz run` only builds the
  engine and forwards. Each core has `<out>/cores/<n>/`; the cores read each other's `corpus/` through
  LibAFL's `SyncFromDiskStage` every 3 s; at the end their corpora are merged into `<out>/corpus/`,
  which the next run starts from (the grown corpus is never committed: the nightly carries it as an
  artifact, #2764).
- **A signature for each failure.** A panic hook writes `<sha>.json` beside the input LibAFL saves
  (the same name: LibAFL's hash of the bytes): the kind, the message, the location, and a grouping key
  (`signature`) made of the location and the message with its string literals, numbers and `0x`
  values taken out (an assertion prints the whole input, and an index its value, which would split one
  bug into many). A panic in the standard library or a dependency takes the first frame of ours from
  the backtrace. A run past 2 s of CPU time, or blocked past 20 s on the wall clock, is `timeout`
  and memory past the cap is `out-of-memory`; a death with neither (a stack overflow) has the
  signature `crash: ...` from a probe. The supervisor keeps the smallest input for each signature
  in `<out>/crashes/`. Under the default cap, memory that grows quickly can show as a `timeout` (a
  target that holds 4 GB and swaps waits on the disk before it is large, and the wall clock ends
  it): read a `timeout` signature with that in mind and rerun it with `--rss-limit-mb` lower.
- **The limits are the engine's own thread.** A monitor polls every 25 ms for a run past its time
  and for a resident set past 4 GB (`--rss-limit-mb`; `VmRSS` of `/proc/self/status`, as libFuzzer's
  `-rss_limit_mb` does, not `RLIMIT_AS`, which counts the address space thread stacks reserve). It
  writes the signature, saves the input itself and exits with 55: LibAFL's handler cannot be
  entered from another thread (run from the monitor's, it dies with a double crash and saves nothing;
  observed on 0.16.1). A run's time is the process's CPU time since it began
  (`CLOCK_PROCESS_CPUTIME_ID`, through `rustix`), at most 2 s (#3796): a loaded runner or a
  descheduled process stops that clock, so linear work is not a timeout because the runner
  stalled, and a loop still burns CPU. The process's clock and not the run thread's, so that work
  a target hands to threads of its own counts (#2838). A run blocked without using CPU (a
  deadlock) is ended at ten times the limit on the wall clock, 20 s. LibAFL's own timer, on the
  wall clock, stays as a backstop, a second after that.
- **Dictionaries.** `opentide_fuzz::dictionary` gives each of the 12 language targets a `Tokens`
  dictionary read from the engines' compiled-in tables (the highlight `KEYWORDS`, the catalogs'
  function names, and a short list of the boolean and comparison words no capture names);
  `TokenInsert` and `TokenReplace` join the havoc mutations.
- **`cmin`, `triage`, `replay`.** `cmin` runs each input once (in `trace` children that survive
  an input that kills them) and keeps, for each edge, the smallest input that covers it; it counts
  the edges before, among the kept inputs, and again after re-running them. `triage` groups the
  crashes under a folder by signature and shrinks one of each (chunk deletion, an `ddmin`) through
  `probe` children. `replay` runs the `<target>_saved` tests of #2760 over a run's corpus
  (`$OPENTIDE_FUZZ_CORPUS`, now reading a run's `<target>/corpus/`).
- **Pruning the map** (`--no-prune` turns it off). The cost of an input is in proportion to the
  counters observed (the review of #2796 measured 0.67 ns each, and `kql` carries the counters of
  every target). A worker therefore runs in rounds: a scan round loads the corpus over every counter,
  cut into pieces of 256; the round that fuzzes observes only the pieces some input touched;
  after 100,000 inputs the next scan looks at every counter again. That scan only runs the corpus,
  so it cannot find code that only an input outside the corpus reaches; the round therefore reads
  the counters it does not observe after each input (one OR over them, a few microseconds, against
  0.67 ns each to observe them), and an input that hit one is written to the corpus and ends the
  round, so that the scan after it observes that piece (#3059). The corpus is on disk, so each
  round loads it again. Measurements are in the pull request.
- **The comparison log is bounded per site** (#2811; `--cmp-per-site`, 4). LLVM's hooks name no call
  site, so a site is stood in for by what repeats at one: the constant of a constant comparison
  (a `switch` logs every case at every call; a hot `x == CONST` logs one constant with a new `x`
  each time) or the operand pair of any other; each gets 4 entries between clears. The worker prints
  how full the log was.
- **Only a traced run is logged** (#4664). LibAFL reads the log of the tracing stage's run, one for
  each turn of a corpus entry, so the hooks are off in every other run, and past the log's capacity
  they return before they look the site up. On a 268 KB `datadog` text the hooks had been 40% of a
  run's CPU time (0.79 s, 0.47 s without), and such texts were reported as timeouts nine times.
- **Coverage is not deterministic.** The same 598 `kql` inputs covered 6,296, 6,298 and 6,302 edges in
  three fresh processes (a `HashMap`'s order, a thread's timing), so `cmin` reports the count of the
  kept inputs in the pass that chose them (equal to the first pass's, by construction) and the count
  of the second run, and a difference of a few edges is the run-to-run noise.

## The nightly ([#2764](https://github.com/opentidehq/opentide/issues/2764))

`.github/workflows/engine-fuzz.yml`, on a schedule of its own (never on a pull request, so it gates
nothing; `workflow_dispatch` takes `minutes` and `targets`):

- **Classes.** `xtask/fuzz.toml` gives each target a class: `deep` (4 cores, 30 minutes, never
  stopped early), `structured` (4 cores, 20 minutes, 5 minutes' plateau) and `decoders` (2 cores,
  10 minutes, 3 minutes' plateau). `crates/opentide-fuzz/tests/classes.rs` holds the file to
  `opentide_fuzz::all()` in the pull request gate. `scripts/ci/nightly_fuzz.py plan` packs each
  class's targets into shards of at most 75 minutes of wall time (300 core-minutes on a runner of
  4 cores): 39 targets in 15 shards, about 3,300 core-minutes.
- **Jobs.** `plan` (reads the last corpus's run, `actions: read`), `engine` (builds `xtask` and the
  engine once, for every shard: `OPENTIDE_XTASK`, `OPENTIDE_FUZZ_ENGINE`), one `fuzz` job per shard
  (`xtask fuzz run <target> --cores N --minutes M --plateau-minutes P`, then `cmin --out`,
  then `triage --json` when a crash was kept; a crash does not fail the shard, a run that could not
  complete without keeping one does), `merge` (the corpus), `reach` (below) and `report` (the
  issues). Only `report` holds `issues: write`: `reach` replays fuzz inputs, so it has a read-only
  token.
- **Reach and its gate (#2889).** After `merge`, `reach` runs `cargo xtask coverage fuzz` over the
  merged corpus on one runner (#2763) and `cargo xtask coverage gate --fuzz` on its `reach.json`
  against the floors and the ratchet of `xtask/coverage.toml`'s `[fuzz]` table, with the last
  night's `reach.json` as `--previous` (the `fuzz-reach` artifact of the run the corpus came from;
  none the first night, so the floors alone). A crate that falls below a floor or more than the
  ratchet fails the job, and so the nightly. `reach.json` and `reach-by-target/` are the `fuzz-reach`
  artifact (30 days), uploaded whether the gate passed or not, and the step summary holds the
  gate's table and each target's files and lines reached.
- **The corpus is never committed.** The merge uploads the minimised corpus as the `fuzz-corpus`
  artifact (30 days). The next night's plan finds the newest one still kept on the same branch
  through the artifacts API, the shards download it (`actions/download-artifact` by run id) and pass
  each target's folder to `fuzz run --seeds`, besides the target's `seeds/` and `regressions/`. A
  target no shard reached keeps its last corpus, so a failed shard loses nothing. The first night,
  or one after the artifacts expired, starts from the seeds.
- **Crash issues.** One issue per fault that no open issue labelled `area:fuzzing` holds. A fault is
  a target and the check its crash's message names (`[datadog_trimmed]`; for a rewritten query the
  rewrite, `[lone_cr/…]`), else the place of the panic, else `triage`'s signature. A signature holds
  the text around the failure, so one fault has many: on 2026-12-24, 17 issues were seven faults.
  The issue's hidden `fuzz-signature` marker is the key; a closed issue means fixed, so its fault
  files again. The issue is labelled `area:fuzzing` and `bug`. It has the signature, kind, location,
  reproducer and the minimised input in base64 (above 12,000 characters, an artifact of the run
  instead), then the message and input of the fault's other crashes, which can still have another
  cause, and ends "Part of #2759". A later night comments with the inputs it found. Only `development`'s nights file; a Run
  workflow on another branch prints what it would (`report --dry-run`).
- **Not yet.** The summary's inputs a second against a floor (#2890), floors that only rise,
  enforced (#2891), and one engine build per class with only the crates its targets reach
  instrumented (#2892; the review of #2796 measured +46% inputs a second for `kql`). The last
  needs the reach maps `reach` now uploads.

## Evidence

- The epic, [#2759](https://github.com/opentidehq/opentide/issues/2759), for the measurements above;
  the prototype it quotes ran today's `kql` target for 2 minutes on one core at 1,099 inputs a second
  against 750 for libFuzzer without ASan, and reached 98% of libFuzzer's coverage when both corpora
  were scored by the libFuzzer build (94% by each engine's own count), on rustc 1.97.
- This change's measurements (rustc 1.99.1, 4 cores, `CARGO_INCREMENTAL=0`, the full target set
  instrumented: 771,211 counters in one region):
  - **Tree.** `cargo tree -p libafl -p libafl_bolts -e normal,build --target all` lists no `cc`,
    `cmake` or `bindgen`; libafl adds 64 crates, and `cargo deny check` (0.20.2) passes with one
    exception, RUSTSEC-2025-0141 (accepted risk, supply-chain.md). Engine, libafl, hooks and `magic` build with
    `CC=/bin/false CXX=/bin/false AR=/bin/false` in 38.7 s. `kql` cannot: `zstd-sys` is a host
    build-dependency of `opentide-dataset` (absent from `cargo tree -e normal`), and `ring` is
    in the normal tree through the connectors: both are code under test building its own,
    uninstrumented C.
  - **`cargo xtask fuzz smoke`.** `magic` solved in 0.3 to 0.8 s (seed 1, with the seed file
    `seeds/magic/zeros`; without a seed file seed 1 and 2 solve in under 1 s and seed 3 does not
    in 60 s: replacement cannot lengthen a 4-byte input to hold the second constant); `kql` 30 s
    clean at about 400 inputs/s; the command takes 35 s once built, 6 min 19 s with a cold build.
  - **`cargo xtask fuzz run kql --minutes 2 --seed 1`.** 120 s, 46,438 inputs, 386 inputs/s,
    corpus 925, edges 2,477 to 4,516.
  - **sccache** (0.19.0). Through the workspace wrapper, all 22 workspace-crate compiles
    "non-cacheable"; with xtask as the outer wrapper a rebuild after `cargo clean` hit 237 of 237
    cacheable compiles in 30.5 s, against 3 min 36 s cold.
  - **Throughput of `kql`** (review, seed 5, 30 s): uninstrumented 1,182 inputs/s (846 µs);
    instrumented for the 21 crates it reaches (330,042 counters) 627 (1,595 µs); the full set
    428 (2,336 µs). A no-op target runs 620,000 uninstrumented and 1,961 at the full set.
    The prototype's 1,099 is near this machine's uninstrumented `kql`: its target or its machine
    was lighter, so it does not compare directly.
  - **Coverage.** `cargo llvm-cov nextest -p opentide-fuzz-engine`: 96.8% of lines.
- `docs/internal/unsafe.md` (the six sites), `docs/internal/supply-chain.md` (the exception),
  `xtask/src/fuzz/` (the wrapper and its decision tests), `crates/opentide-fuzz-engine/`.
