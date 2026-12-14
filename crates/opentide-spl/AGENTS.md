# opentide-spl — agent guide

The Splunk SPL engine: parse, the command, field, macro and CIM data model catalogs
(`data/catalogs/spl/`), declared datasets, diagnostics, highlighting, hover and completion.

The files are the roles of ADR 0017's layout
([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)),
and `cargo xtask check-languages` holds them there. `lib.rs` is the API and its dispatch;
`syntax.rs` the kinds, the rowan language and the `T!` macro (it re-exports `lex`, `parse`,
`GRAMMAR`, `MAX_DEPTH` and `analyze`, where the tests find them; `syntax_tree` is the tree of a query that parses clean, which `opentide-analysis`'s `backtest` reads, #3642); `lexer.rs` the lexer;
`parser.rs` the grammar's entry point and pipeline, with a module per family in `parser/`
(`search.rs`, `expr.rs`, `stats.rs`, `table.rs`, `rest.rs`); `check.rs` the analysis and its
one walk of the tree (the `TreeIndex`), which hands each token to `highlight.rs` for its
capture; `assist.rs` hover, completion and signature help; `catalog.rs` and `catalog_model.rs`
the catalogs; `tests.rs` the crate's unit tests. Domain modules beside them: `index.rs` (the
bundled catalog's lookup index), `scan.rs` (the lexical helpers the text checks share),
`perf.rs`, `search_operators.rs`, `parens.rs`, `cim.rs` and `declared.rs` (the text checks
`check.rs` runs).

## Place

foundation, tier 2: depends on opentide-core, -syntax, -highlight. Used by opentide-analysis and -lsp.

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogs are compiled in (`include_str!`) and parsed once (`OnceLock`).
- SPL findings are `opentide_core::Diagnostic`s with codes from `opentide_core::codes`; no error enum of its own.
- Unknown commands are never silently eaten: an unknown command is a diagnostic.
- Highlighting tokenizes the **authored** text: an implicit leading `| search` is not a source rewrite.

## Test

```bash
cargo nextest run --profile fast -p opentide-spl
```

`tests/grammar_forms.rs` covers the grammar's forms; `tests/lexer_corpus.rs` and
`tests/parser_corpus.rs` the lexer and the parser over the corpus (lossless, the valid fixtures
clean, each command read by its rule, the pinned verdicts); `tests/trees.rs` the corpus trees
(snapshots); `tests/ast_conformance.rs` and `tests/ast_accessors.rs` the trees against
`spl.ungram`; `tests/parser_depth.rs` and `tests/subsearch_depth.rs` the nesting limit on a 1 MB
stack; `tests/long_runs.rs` linear growth on long and broken input (`n` against `4n`). CIM data models come from
`scripts/engine/sync_cim_datamodels.py`. The Splunk oracle runs through `scripts/engine/ci-oracle.sh`.

## Do not

- Rewrite the user's query before highlighting it.

## Work items that change this crate

- UC-2.5 (#820): query analysis wired through `opentide-workspace`.
- UC-0.3 (#801): the Splunk oracle in one CI.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
