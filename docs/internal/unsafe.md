---
title: Unsafe code
description: Every unsafe block, extern block and unsafe attribute in the Rust workspace, with why it is sound.
---

# Unsafe code

The workspace forbids `unsafe` (`unsafe_code = "forbid"` in the root `Cargo.toml`,
`[workspace.lints]`), and one crate holds any: the fuzzing engine's SanitizerCoverage hooks
(`opentide-fuzz-engine`, [ADR 0020](adr/0020-fuzzing-engine.md)). The two before it, the
tree-sitter FFI (`opentide-syntax`) and the browser build's libc shims (`opentide-wasm`), left
with tree-sitter (#1231). A crate that comes to need `unsafe` copies the workspace's lint table
with `unsafe_code = "deny"`, allows it on each item with a reason, and is listed in
`xtask/tests/lint_policy.rs`, which fails when a copy drifts or another crate leaves the
workspace table. Every member, the PyO3 binding (`bindings/python/`) included, inherits
`forbid`, but three (the third, `opentide-spec`, writes no `unsafe`):

| Crate | Why it copies the table with `deny` |
|-------|-------------------------------------|
| `bindings/node` | napi-rs: each `#[napi]` item expands to a static constructor (the `ctor` crate) that registers it with Node and carries `#[allow(unsafe_code)]`, which `forbid` refuses whatever the item. The crate writes no `unsafe` of its own and has no row below; an `unsafe` there would need its own `allow`, `SAFETY:` comment and row |
| `crates/opentide-fuzz-engine` | The SanitizerCoverage runtime written in Rust: LLVM's instrumentation calls `__sanitizer_cov_*` symbols the crate must export (`#[unsafe(no_mangle)]`) and hands them raw tables. The crate is Linux-only, never published, and not instrumented itself. Each site below has its own `allow`, `SAFETY:` comment and row; ADR 0020 bounds the set |
| `crates/opentide-spec` | Verus's `assume_specification`s (ADR 0021): a proof run expands each to an `unsafe fn` the verifier reads and never runs, and `forbid` refuses the `allow` that run needs; a normal build erases them whole. The one module that holds them, `src/std_specs.rs`, carries `#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]`, so a normal build keeps `deny`. The crate has no `unsafe` keyword and no row below; `cargo xtask verify-scope` fails on an `allow`, `expect` or `warn` of `unsafe_code` in any other file of any package but the other two, on that module without exactly this attribute, and on an `unsafe` keyword outside them |

The `unsafe` napi-rs and PyO3 generate sits in their macros' expansions, which these lints do
not report (code from an external macro); the crates that ship it (`napi`, `pyo3`) answer for it.

Two clippy lints hold every block to account:

- `undocumented_unsafe_blocks` (denied): each `unsafe` block carries a `// SAFETY:` comment.
- `multiple_unsafe_ops_per_block` (denied): each block holds one unsafe operation, so its
  comment answers for exactly one thing.

Neither lint reads an `unsafe extern` block, an `unsafe fn` or an unsafe attribute. Those
carry a `SAFETY` comment by this policy (and an `unsafe fn` a `# Safety` section), and the
table below lists them with the blocks. `xtask/tests/unsafe_listing.rs` fails when an
`unsafe` keyword has no `SAFETY:` comment in the lines just above it.

## Every site

`xtask/tests/unsafe_listing.rs` counts the `unsafe` keywords in each Rust file of the
workspace and of `publishing/` (comments and string literals left out) and fails when a file's
count differs from its rows here. Adding `unsafe` means adding its row, with the reason,
in the same change.

| File | Item | What is unsafe | Why it is sound |
|------|------|----------------|-----------------|
| `crates/opentide-fuzz-engine/src/hooks.rs` | `__sanitizer_cov_8bit_counters_init` | `#[unsafe(no_mangle)]`: the exported symbol | The name is LLVM's, defined nowhere else in the process (the engine links neither libFuzzer nor `libafl_targets`), so no other definition can be bound in its place. The body takes the two bounds as addresses and never dereferences them |
| `crates/opentide-fuzz-engine/src/hooks.rs` | `__sanitizer_cov_trace_{cmp,const_cmp}{1,2,4,8}` (one macro) | `#[unsafe(no_mangle)]`: eight exported symbols | As above: names LLVM defines, not defined elsewhere. They take integers by value and write them to the atomic log, which drops what exceeds its capacity |
| `crates/opentide-fuzz-engine/src/hooks.rs` | `__sanitizer_cov_trace_switch` | `#[unsafe(no_mangle)]`: the exported symbol | As above |
| `crates/opentide-fuzz-engine/src/hooks.rs` | `__sanitizer_cov_trace_switch`, the count | an `unsafe` read through the `cases` pointer | LLVM passes a pointer to a table whose first word is the number of case values; a null pointer returns before the read |
| `crates/opentide-fuzz-engine/src/hooks.rs` | `__sanitizer_cov_trace_switch`, the table | `slice::from_raw_parts` over `cases` | The table is `[count, bit width, count case values]`: `count + 2` words, all initialised by LLVM and constant for the program's life; the length is the count just read plus two, and a count past `MAX_CASES` (so that `count + 2` words exceed `isize::MAX` bytes) returns before the slice is built |
| `crates/opentide-fuzz-engine/src/engine.rs` | `maps` | `OwnedMutSlice::from_raw_parts_mut` over a counter region | Each region is a counter array the instrumented module registered (or the `STAND_IN` static) and owns for the whole process; the registry merges overlapping regions, so no counter is in two slices, and the engine builds the only slice over it. The target increments the counters through raw pointers, outside Rust's aliasing model, as a C sanitiser runtime does |
| `crates/opentide-fuzz-engine/src/engine.rs` | `take_hits` | `slice::from_raw_parts_mut` over a counter run no observer reads | Each run lies in a counter array an instrumented module (or the `STAND_IN` static) owns for the whole process; the observer's maps cover only the pieces this run is not part of (`gaps`), so no counter is in two slices, and the target has returned, so nothing else reads or writes the run while the slice lives |

## Not ours

Code from dependencies is not listed: PyO3's and wasm-bindgen's macro expansions,
and LibAFL's (the engine's `libafl` and `libafl_bolts`). `cargo deny check` (`deny.toml`) gates those crates' licences, advisories and sources.
