---
title: Architecture decisions
description: The architecture decision records (ADRs) of the unified core, one per decision, with the context, the decision, its consequences and the evidence behind it, and how to add one.
---

# Architecture decisions

An architecture decision record (ADR) writes down one decision: why it was needed, what was decided, what follows from it and the evidence behind it. Agents and people read these pages before changing what a decision covers. To change a decision, write a new ADR that supersedes it.

The decisions D-1 to D-8 come from the unified-core plan, [§1 Decisions](https://github.com/opentidehq/opentide/blob/docs/unified-core-plan/docs/internal/unified-core.md#1-decisions) (PR [#789](https://github.com/opentidehq/opentide/pull/789), epic [#790](https://github.com/opentidehq/opentide/issues/790)). Until #789 merges, the plan exists only on the branch `docs/unified-core-plan`, so the ADRs link to it there. Every ADR of the plan is **Proposed** until a maintainer marks it **Accepted** when the plan is approved; an ADR outside the plan (0012 to 0017) carries its own status.

## Index

| ADR | Decision | Title | Status |
|-----|----------|-------|--------|
| [0001](./0001-tide-model-as-rust-code.md) | D-2 | The Tide model is Rust code, with the schema conventions of UC-1.1 ([#807](https://github.com/opentidehq/opentide/issues/807)) | Proposed |
| [0002](./0002-all-logic-in-rust.md) | D-1 | All opentide logic is Rust | Proposed |
| [0003](./0003-cli-is-opentide-cli.md) | D-3 | The CLI is `opentide-cli`, called in-process from Python and npm | Proposed |
| [0004](./0004-merge-language-server.md) | D-4 | language-server merges into this repository with its history | Proposed |
| [0005](./0005-opentide-facade-crate.md) | D-5 | The `opentide` facade crate is the Rust SDK and the only stable API | Proposed |
| [0006](./0006-npm-packages.md) | D-6 | npm: `@opentide/opentide` is both the SDK and the CLI, for Node.js (amended 2026-11-13: not for the VS Code extension) | Proposed |
| [0007](./0007-vscode-extension-stays-separate.md) | D-7 | The VS Code extension stays a separate repository (amended 2026-11-13: WASI-native, the CLI as `wasm32-wasip1`) | Proposed |
| [0008](./0008-connectors-in-rust.md) | D-8 | Connectors are Rust, with a Python plugin hook | Proposed |
| [0009](./0009-revision-registry.md) | UC-1.7 | The revision registry: dispatch on `metadata.schema`, unknown revisions checked against the newest of their family, forward migrations ([#813](https://github.com/opentidehq/opentide/issues/813)) | Proposed |
| [0010](./0010-one-diagnostic-model.md) | UC-2.2 | One diagnostic model for `validate`, the SDK, MCP and the language server, and the decisions on the CLI/editor parity gaps ([#817](https://github.com/opentidehq/opentide/issues/817)) | Proposed |
| [0011](./0011-python-models.md) | UC-1.9 | The Rust models in Python: frozen classes under their Pydantic names in `opentide._native.models`, the Pydantic methods SDK code calls, generated stubs, re-exported by `opentide.models` with deprecation shims and delegation helpers; the CLI keeps Pydantic in `opentide._models` ([#815](https://github.com/opentidehq/opentide/issues/815)) | Accepted (amended 2026-12-02: the Pydantic shape stays in the binding, [#2486](https://github.com/opentidehq/opentide/issues/2486)) |
| [0012](./0012-pure-rust-parsing.md) | Epic #1219 | Pure-Rust parsing replaces tree-sitter: logos, rowan and hand-written parsers on `opentide-parse`, ungrammar typed ASTs, YARA-X's CST for YARA, a depth contract, the differential harness as the gate ([#1219](https://github.com/opentidehq/opentide/issues/1219)) | Accepted |
| [0013](./0013-language-catalogs.md) | #1071 | How a language catalog is shipped, loaded and shared: generated TOML read item by item through `opentide_core::catalog`, built once per process in a `OnceLock`, interning, static tables where they pay ([#1071](https://github.com/opentidehq/opentide/issues/1071)) | Proposed |
| [0014](./0014-analysis-performance.md) | #1571 | The analysis performance pattern: nothing shared copied per call, indexes and prepared data built once per catalog, memos keyed by what they read and bounded, cheap bounds before expensive measures, single-pass walks; measured with callgrind and wall time, held by work counts ([#1571](https://github.com/opentidehq/opentide/issues/1571)) | Proposed |
| [0015](./0015-languages-and-dialects.md) | Datadog RFC §6.2 | When a vendor's syntax is a language, a dialect or a profile: three tests (the tree's shape, the reference, the editor), one `Dialect::for_platform` per crate, profiles chosen by position, and `LanguageId` made `#[non_exhaustive]` in the next major | Proposed |
| [0016](./0016-tide-into-analysis.md) | Plan §4 amendment | `opentide-tide` folds into `opentide-analysis`, not into `opentide-workspace`: the crates that need every query engine stay above the workspace, so `opentide-compile` and `opentide-connectors` never build a parser ([#1965](https://github.com/opentidehq/opentide/issues/1965)) | Accepted |
| [0017](./0017-language-crate-layout.md) | #2239 | One file layout for every query-language crate: `syntax.rs`, `lexer.rs`, `parser.rs`, the `.ungram` and its generated AST, `check.rs` for the one walk, `highlight.rs`, `assist.rs`, the catalog and seven named tests; YARA keeps ADR 0012's subset; `cargo xtask check-languages` holds every language to it ([#2239](https://github.com/opentidehq/opentide/issues/2239)) | Accepted |
| [0018](./0018-python-binding-outside-the-model-crate.md) | #2498 | The Python binding lives in `bindings/python`: generated `#[pyclass]` wrappers around `Arc<model>`, written by `cargo xtask codegen`; no engine crate has PyO3 (`cargo xtask check-layers`); supersedes ADR 0011's classes, methods' home and stub inputs ([#2498](https://github.com/opentidehq/opentide/issues/2498)) | Proposed |
| [0019](./0019-node-arena.md) | #1595 | A document arena for the YAML and Tide tree: one node vector, one child-id vector and one string buffer per document behind a `Copy` borrowed `Node` and an owning `NodeRef`, built through one `TreeBuilder`; the bench workspace's trees fall from 155,747 allocations to about 3,300 ([#1595](https://github.com/opentidehq/opentide/issues/1595)) | Accepted |
| [0020](./0020-fuzzing-engine.md) | #2761 | A fuzzing engine in Rust: LibAFL's core with the SanitizerCoverage hooks written here (`libafl` and `libafl_bolts`, pinned, never `libafl_targets`), built by `cargo xtask fuzz` as `RUSTC_WORKSPACE_WRAPPER` so only the crates under test carry coverage; no C compiler, no nightly, AddressSanitizer dropped; the workspace's first `unsafe`, six sites; Linux only; one advisory excepted ([#2761](https://github.com/opentidehq/opentide/issues/2761)) | Accepted |
| [0021](./0021-unsafe-code-deny-for-verus-specifications.md) | #4117 | `opentide-spec` alone copies the lint table with `unsafe_code = "deny"` (the workspace keeps `forbid`): Verus's `assume_specification` (an `unsafe fn` in a proof run, erased from a normal build) lives in one module, its `std_specs.rs`, with `allow(unsafe_code)` under `cfg(verus_keep_ghost)`; `cargo xtask verify-scope` fails on any other `allow` of the lint and on any `unsafe` outside the two crates that write it ([#4117](https://github.com/opentidehq/opentide/issues/4117)) | Accepted |

No work item has an ADR to come. A work item that makes a decision adds one, taking the number after the highest one in the index when it is written.

## Statuses

| Status | Meaning |
|--------|---------|
| Proposed | Written and under review. Work may follow it, but the decision can still change |
| Accepted | A maintainer approved it. To change it, write a new ADR |
| Superseded by NNNN | A later ADR replaced it. The page stays, with a link to its successor |

Only a maintainer changes a status to Accepted or Superseded.

## How to add an ADR

1. Take the number after the highest one in the index. The file name is that number followed by a short kebab-case slug: `docs/internal/adr/NNNN-short-slug.md`.
2. Copy the template below. Fill every section, and leave the status at Proposed.
3. Add the slug to [`meta.json`](./meta.json) and a row to the index above, in the same pull request.
4. If the ADR records a plan decision (`D-n`), link it from the plan's Decisions table, in the same pull request or the plan's next status update. If it comes from a work item, the work item's issue and pull request link it, and so does the "to come" table above, until the row moves into the index.
5. To change an accepted decision, write a new ADR that names the one it supersedes. A maintainer then marks the old one "Superseded by NNNN". Do not rewrite the old one's Decision section.
6. Run `scripts/validate-docs.sh` and `uv run pytest tests/test_docs -q --no-cov`. Every relative link must resolve, so do not link a page that is not on the branch yet.

### Template

````markdown
---
title: "NNNN: <decision in a few words>"
description: <one sentence: what is decided>
---

# NNNN: <decision in a few words>

| | |
|---|---|
| Status | Proposed |
| Date | YYYY-MM-DD |
| Decision | D-n, or the work item (UC-x.y) that made it |
| Issues | #… |

## Context

What forces the decision: the problem, the constraints, the measurements.

## Decision

What is decided, in the words of its source (the plan's D-n row, or the work item).

## Consequences

What follows from it: what becomes possible, what it costs, which invariants and work items it touches.

## Evidence

Links: plan sections, issues, pull requests, measurements.
````
