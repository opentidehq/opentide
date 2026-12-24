# opentide-analysis — agent guide

The engine's public entry point: an I/O-free orchestrator behind `WorkspaceHost`
(`MemoryWorkspace` in tests) with `analyze`, `analyze_blocks`, `analyze_query`,
`index_workspace`, `highlight`,
`semantic_tokens`, `hover`, `completions`, the catalogs a host installs, and the placement of the
host's configuration findings (`config`). The types its functions use are re-exported, so a host
needs no other engine crate. The language server, the browser build and the Python binding
depend on it.

The `tide` module (`opentide_analysis::tide`, folded in from the former `opentide-tide`, ADR 0016,
#1965) is Tide YAML objects in the editor: schema and vocabulary diagnostics from the bundled
catalog (`data/catalogs/tide/`), the UUID reference graph, query injection (each platform block's
query analysed by its engine, with positions mapped back), outline, inlay hints and templates.

## Place

domain, tier 1: depends on opentide-core, -dataset, -schema, -highlight, -ecs and every query engine. Used
by opentide-lsp, opentide-wasm and opentide-native. The plan folds it into `opentide-workspace`.
Its optional `queries` feature adds `queries` (the queries checks of `validate` and `lint`, on a
`opentide_workspace::Workspace`) and with it opentide-workspace; the module
reads only through the workspace's `FileSystem`. opentide-cli and the facade's `queries` turn it
on; the language server and the browser build leave it off.

## Invariants

- No `std::fs` in `src/`: the filesystem is the host's, behind `WorkspaceHost`.
- Configuration TOML is checked by the host, never here: the engine only places the host checker's findings.
- `analyze` of a Tide object is what an editor publishes beside `opentide validate`'s findings:
  the queries, the highlighting and the symbols, and no other object of the workspace is read
  for it. A platform block's own findings are `analyze_blocks`, which `opentide lint` reads
  (UC-2.6, #821): never fold them back into `analyze`, or the editor shows a fault twice.
- The query-engine registry (`tide::engines`) is re-exported as `opentide_analysis::engines`
  (`ENGINES`, `engine`): crates above this one use that path. A query language with no
  row in `ENGINES` fails the registry's test and `every_query_language_is_analysed`, and
  `analyze` `debug_assert!`s it.
- A query's dialect, profile and stack reach its engine as an `opentide_highlight::Setting`
  through `QueryEngine::analyze_for`: `analyze_query` passes the request's platform and stack with
  the `File` profile, Tide's injections the block's or hunt's (ADR 0015 §4). Each engine maps the
  setting onto its crate's own types; a new language does it in its `Engine`, not in a `match`
  here.
- The Rust models (`opentide-schema`) are the authority for Tide objects, through `opentide-workspace`'s `validate`: the editor reports the same `{code, field_path, severity}` with real source ranges. `cargo xtask lsp parity` holds it to that; `tide_corpus` checks the corpus's indexing and query injection.
- The catalog and templates are generated from the Rust models (`cargo xtask codegen`); regenerate them with the model change. The snippets (`data/catalogs/tide/templates/`) are what `opentide generate templates` writes for the bundled configuration: never edit them by hand (`tests/snippets.rs`, #814).
- No `std::fs` in `src/tide/`; YAML through `opentide_core::node` only (the `tide::yaml` module), the reader `validate` uses: never a second YAML library (#850).
- `opentide_core::ids` is the one UUID rule (#1938): `is_v4` is the object-id check (`is_versioned`, any version 1 to 8, for a rule's `metadata.uuid`, #4225), `is_hyphenated` a scalar's `tide.uuid` kind, `finder` the UUIDs in text.
- `tide::analyze` is what the editor publishes on top of `validate`'s findings; the blocks themselves are `block_diagnostics`, which `opentide lint` reads and the editor does not (UC-2.6, [#821]): a check there that `validate` already makes would show the fault twice. `cargo xtask lsp parity --corpus faults` compares the two and reports a block finding the server published.
- The README's example is a doctest (`ReadmeDoctests`): keep it compiling.

## Test

```bash
cargo nextest run --profile fast -p opentide-analysis
cargo nextest run --profile ci -p opentide-analysis      # adds the corpora and tide_corpus
cargo test -p opentide-analysis --doc
cargo bench -p opentide-analysis --bench analyze         # informational
```

`tests/tide_corpus.rs` indexes and analyses the tide_corpus objects, their queries injected and
checked in their languages. `tests/snapshots.rs` holds insta snapshots (`tests/snapshots/`).
`tests/elastic_detection_rules.rs` is an opt-in sweep, ignored by default
(`OPENTIDE_DETECTION_RULES=<checkout> cargo test -p opentide-analysis --test elastic_detection_rules -- --ignored`).
`tests/query_extraction.rs` checks the queries extracted from every object under
`crates/testdata/` against what YAML loads.

[#821]: https://github.com/opentidehq/opentide/issues/821

## Do not

- Read a file or an environment variable in `src/`.
- Add a check the retired Python models did not make without the decision recorded (plan §3, invariant 3).
- Hand-edit `data/catalogs/tide/`.
- Edit a snapshot or a golden by hand: rerun with `INSTA_UPDATE=always` or `UPDATE_GOLDENS=1` and review the diff.

## Work items that change this crate

- UC-2.1 (#816), UC-2.5 (#820), UC-2.6 (#821): the workspace, query analysis and the server move to `opentide-workspace`.
- UC-0.8 (#806): benchmarks with budgets (`benches/analyze.rs`).
- UC-1.8 (#814): the catalog generated by Rust instead of Python.
- UC-5.1 (#836): the facade re-exports what hosts use instead of this crate.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
