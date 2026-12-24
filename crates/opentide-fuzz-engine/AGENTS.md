# opentide-fuzz-engine — agent guide

The coverage-guided fuzzing engine ([ADR 0020](../../docs/internal/adr/0020-fuzzing-engine.md), #2761):
LibAFL's core (`libafl`, `libafl_bolts`, both `=0.16.1`, never `libafl_targets`) with the
SanitizerCoverage runtime written in Rust. A binary, `publish = false`, **Linux only**: elsewhere
`main` prints that fuzzing runs on Linux and exits 2, so the workspace builds everywhere without
compiling LibAFL. Built and run by `cargo xtask fuzz` (`build`, `run <target>`, `list`, `smoke`,
`replay`, `cmin`, `triage`), never by `cargo run`: a plain build instruments nothing. The binary's
commands are `run` (the supervisor), `worker`, `cmin`, `triage`, `list`, and the hidden `probe` and
`trace` that the last two start.

| Module | What |
|--------|------|
| `hooks.rs` | The `__sanitizer_cov_*` symbols: the counter regions (`Regions`, merged), the atomic comparison log (`CmpLog`, a few entries per site between clears, on only for the runs of the tracing stage (`start_log`, `stop_log`; #4664), `GlobalCmpLog` as LibAFL's `CmpMap`). The only `unsafe` besides `engine.rs`'s one block |
| `engine.rs` | One fuzzing process: `MultiMapObserver` over the regions (a 256-byte stand-in map when nothing is instrumented, so tests can drive it), `MaxMapFeedback`, CmpLog's I2S, havoc with the language's dictionary (`Tokens`, `TokenInsert`, `TokenReplace`), `SyncFromDiskStage` over the other cores' corpora (an entry this core has by name is not run again), `--seed`, `stats.json` every 250 ms. Runs in rounds: a scan over every counter (in pieces of 256), then fuzzing over the pieces some input touched, again after 100k inputs (`--no-prune`). Starts from its own `corpus/` and the seeds. Stops at the first objective: LibAFL saves the input and ends the process |
| `guard.rs` | What a failure leaves: the panic hook that writes `<sha>.json` (`Failure`: kind, message, location, the grouping `signature`), the monitor thread for the time limit (2 s of the process's CPU time, and ten times that on the wall clock for a run blocked without using CPU; #3796) and the memory cap (it saves the input and exits 55 itself: LibAFL's handler cannot run from another thread) |
| `supervisor.rs` | `run`: one `worker` process per core in `<out>/cores/<n>/`, started again after a crash (100 at most), the plateau (fuzzing time with no new entry, from each core's `fuzz_ms`: loading does not count), the merge into `<out>/corpus/`, the report |
| `crashes.rs` | `collect`: a worker's crashes into `<out>/crashes/`, the smallest input for each signature |
| `probe.rs` | `probe` (one input in a process of its own: its `Failure` or none) and `shrink` (chunk deletion while the signature holds) |
| `cmin.rs` | The smallest input for each edge; `trace` children print each input's edges |
| `triage.rs` | Crashes grouped by signature, one shrunk input each |
| `targets.rs` | The targets by name (`opentide_fuzz::all()`, and the unlisted `plant-*` ones the tests fail on), and the dictionaries |
| `cli.rs` | The commands and their arguments |

## Rules

- **The engine is never instrumented.** `xtask/src/fuzz/wrapper.rs` gives coverage flags to
  `opentide_*` crates built with `--target`, and never to `opentide_fuzz_engine`: its hooks would
  call themselves. A new crate in this package's tree keeps that true or is named in the wrapper.
- **A failure of the process is a file.** The supervisor reads what the worker wrote: `<out>/cores/<n>/crashes/<sha>` and `<sha>.json`. A file not whole yet is hidden (`guard::partial_of`), so that a process killed while it writes leaves nothing that is read as a crash. A new kind of failure writes its `Failure` the way `guard.rs` does, or `probe` finds one.
- **Tests start the binary** (`tests/operations.rs`, `CARGO_BIN_EXE_...`): a failing target ends its process. The `plant-*` targets fail on an input starting with 7; `plant-bytes` gives each byte value an edge.
- **`unsafe` is bounded** (`docs/internal/unsafe.md`: six sites). `unsafe_code = "deny"` here, with
  an `#[expect(unsafe_code, reason = "...")]`, a `// SAFETY:` comment and a table row per site;
  `xtask/tests/lint_policy.rs` holds the lint table equal to the workspace's otherwise. More
  needs the ADR amended.
- **No C in the engine.** `cargo tree -p libafl -p libafl_bolts -e normal,build` lists no `cc`,
  `cmake` or `bindgen`, and `CC=/bin/false CXX=/bin/false cargo build -p opentide-fuzz-engine`
  succeeds. A LibAFL feature that adds one is refused.
- **Both dependencies stay under `[target.'cfg(target_os = "linux")'.dependencies]`**, and every
  module is `cfg`'d the same way.
- A target is a plain `fn(&mut arbitrary::Unstructured) -> arbitrary::Result<()>`; it names no engine.

## Place

tooling layer, above `opentide-fuzz` (the harness, #2760) and below `xtask` (`xtask/layers.toml`).

## Tests

`cargo test` and nextest both pass: LibAFL's in-process executor is a process-wide singleton, so the
tests that run a loop hold `engine::ONE_LOOP_AT_A_TIME`. A test that registers a counter region
leaks it (the registry keeps the address for the process). `src/timeout_test.rs` has no harness
(`harness = false`): LibAFL's timeout handler saves the input and ends the process from the thread
that takes SIGALRM, which must be the main thread, as the engine's `main` is. It compiles `hooks.rs`
and `engine.rs` in with `#[path]` and answers nextest's `--list`.
