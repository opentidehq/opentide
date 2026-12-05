# opentide-fuzz-engine — agent guide

The coverage-guided fuzzing engine ([ADR 0020](../../docs/internal/adr/0020-fuzzing-engine.md), #2761):
LibAFL's core (`libafl`, `libafl_bolts`, both `=0.16.1`, never `libafl_targets`) with the
SanitizerCoverage runtime written in Rust. A binary, `publish = false`, **Linux only**: elsewhere
`main` prints that fuzzing runs on Linux and exits 2, so the workspace builds everywhere without
compiling LibAFL. Built and run by `cargo xtask fuzz` (`build`, `run <target>`, `list`, `smoke`),
never by `cargo run`: a plain build instruments nothing.

| Module | What |
|--------|------|
| `hooks.rs` | The `__sanitizer_cov_*` symbols: the counter regions (`Regions`, merged), the atomic comparison log (`CmpLog`, `GlobalCmpLog` as LibAFL's `CmpMap`). The only `unsafe` besides `engine.rs`'s one block |
| `engine.rs` | The loop: `MultiMapObserver` over the regions (a one-byte stand-in map when nothing is instrumented, so tests can drive it), `MaxMapFeedback`, crash and 2 s timeout objectives, CmpLog's I2S, havoc, `--seed`. Stops at the first objective (#2762 restarts) |
| `targets.rs` | The targets by name (`magic`, the engine's own check, and `opentide_fuzz::all()`) |
| `cli.rs` | `opentide-fuzz-engine <target> [--seconds N] [--seed S] [--out DIR] [SEED...]`, `--list` |

## Rules

- **The engine is never instrumented.** `xtask/src/fuzz/wrapper.rs` gives coverage flags to
  `opentide_*` crates built with `--target`, and never to `opentide_fuzz_engine`: its hooks would
  call themselves. A new crate in this package's tree keeps that true or is named in the wrapper.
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
