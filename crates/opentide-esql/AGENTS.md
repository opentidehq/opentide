# opentide-esql — agent guide

The ES|QL engine for Elastic Security `esql` rules: parse, Elastic's generated function and
command catalog (`data/catalogs/esql/`, `scripts/engine/sync_esql_catalog.py`), stack-version
checks (`analyze_with` with a `StackTarget`), output columns, indices and ECS checks,
highlighting, hover, completion and signature help.

## Place

foundation, tier 4: depends on opentide-core, -ecs, -kuery and -lucene (the queries inside `KQL()` and `QSTR()`; Lucene's regular expressions), -highlight, -parse. Used by opentide-analysis.

## Layout

ADR 0017's layout (`docs/internal/adr/0017-language-crate-layout.md`): `src/lib.rs` (the API and
`Engine`), `src/check/mod.rs` (the one walk and its checks), `src/highlight.rs` (a leaf's capture
and the leaves' highlight), `src/assist.rs` (hover, completion, signature help), `src/tests.rs`
(the unit tests). Domain modules:

- `src/check/gates.rs`: the syntax forms only some release lines accept, and the child readers the
  checks share (`parts`, `tree_children`, `span_of`).
- `src/tree.rs`: the parse memo and the tree-sitter names the analysis reads the tree by.
- `src/version.rs`: the stack versions and release lines.
- `src/reading.rs`: a query as plain data, for the lowering to the detection MIR.
- `src/columns.rs`: the output columns.
- `src/ecs.rs`: the indices `FROM` reads and their ECS checks.
- `src/embedded.rs`: the query inside `KQL("…")` and `QSTR("…")`, its findings and tokens put back at their place in the string, and `query_at` for hover and completion.

## Invariants

- Analysis runs on the pure-Rust parser (`src/lexer.rs`, `src/parser/`, read as a rowan tree through the typed AST of `src/generated/ast.rs` and the parse memo of `src/tree.rs`).
- I/O-free: no `std::fs` in `src/`; the catalogs are compiled in (`include_str!`) and parsed once (`OnceLock`).
- ES|QL findings are `opentide_core::Diagnostic`s with codes from `opentide_core::codes`; no error enum of its own.
- A name the catalog does not know is a diagnostic, not a parse error (Kibana drops an unknown command and runs the rest).
- `analyze` checks every stack elastic-1.0 supports; a target narrows it to one.

## Test

```bash
cargo nextest run --profile fast -p opentide-esql
```

`tests/entry_points.rs` runs every public entry point on a 1 MB stack over million-character tokens and deep input.
`tests/trees.rs` snapshots the tree of each corpus query (`tests/snapshots/`).
`tests/long_runs.rs` holds the analysis to linear growth, `n` against `4n`, on long and broken queries.
`tests/keywords.rs` holds the `KEYWORDS` table to the grammar's keyword kinds, the lexer's fixed
tokens and the highlight.

The engine's ES|QL corpus tests are in `opentide-analysis` (`elastic_corpus`, `external_elastic`,
`live_elasticsearch_probes`).

## Do not

- Turn an unknown function or command into a parse error.

## Work items that change this crate

- UC-2.5 (#820): query analysis wired through `opentide-workspace`.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
