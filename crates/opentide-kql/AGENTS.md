# opentide-kql — agent guide

The Microsoft Kusto (KQL) engine for Sentinel and Defender rules: parse, HIR, the operator,
function and table catalogs (`data/catalogs/kql/`, Azure Monitor and ASIM tables), dialects
(`Dialect`: core, Sentinel, Defender), diagnostics, highlighting, hover and completion. `kql` is Kusto;
Kibana's KQL is `opentide-kuery`.

## Place

foundation, tier 2: depends on opentide-core, -syntax, -highlight. Used by opentide-analysis, -lsp and -compile (`kql_string`).

## Layout

ADR 0017's layout ([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)):
`src/lib.rs` (the API, `Engine`, the `Catalog` of a dialect and a workspace), `src/syntax.rs`,
`src/lexer.rs`, `src/parser/` (with its unit tests and snapshots), `src/kql.ungram` and
`src/generated/ast.rs`, `src/check.rs` (the one walk: the diagnostics, the HIR, the highlight
tokens), `src/highlight.rs` (a token's capture), `src/assist.rs` (hover, completion, signature
help), `src/catalog.rs` (the Azure Monitor and ASIM tables, compiled in; also reachable as
`opentide_kql::tables`) and `src/catalog_model.rs` (their serde model, shared with `build.rs`).
Domain modules:

- `src/schema.rs` and `src/schema/new_tree.rs`: the column pass.
- `src/output.rs`: the columns a query returns.
- `src/shape.rs`: what a query reads and which constructs it uses.
- `src/perf.rs`: the slow-shape warnings.
- `src/rows_model.rs`: the hand-written catalog files' rows.
- `src/literal.rs`: `kql_string`, the one KQL string literal writer (the tenant `let` compile and the exclusions both call it), on KQL's escape table (`kql_escapes`, `opentide_core::escape`), proved with the agreement of `kql_read` and the table's decoder (#2920).
- `src/syntax_util.rs`: helpers on the tree; `src/inspect.rs`: the tokens and the tree as plain
  data for the tests and the corpus gate (hidden, not an API); `inspect::syntax_tree` is the tree of a query that parses clean, which `opentide-analysis`'s `backtest` reads (#3642).

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogs are compiled in (`include_str!`) and parsed once (`OnceLock`).
- KQL findings are `opentide_core::Diagnostic`s with codes from `opentide_core::codes`; no error enum of its own.
- Control commands (`.show`, `.create`) parse, so that the engine can report `kql_control_command_unsupported`.
- `position_to_offset` here is a thin wrapper over opentide-core's (#178): never index the source with an LSP `character`.

## Test

```bash
cargo nextest run --profile fast -p opentide-kql
```

ADR 0017's tests: `tests/lexer_corpus.rs`, `tests/parser_corpus.rs`, `tests/ast_conformance.rs`,
`tests/parser_depth.rs` (the nesting limit of each construct on a 1 MB stack),
`tests/long_runs.rs` (`n` against `4n` on long and broken queries, a `union` of many legs
included, #2402), `tests/keywords.rs` and `tests/trees.rs` (a
snapshot per corpus file and external rule, `tests/snapshots/`).
`tests/oracle_probes.rs` holds the recorded verdicts of Microsoft's own KQL parser;
`scripts/engine/ci-oracle.sh` re-runs that oracle where its reference is installed. The crate's
package is licence-scanned for oracle names (`scripts/engine/license-scan.sh`): never name the
Kusto's library in a file the crate ships. Catalog syncs:
`scripts/engine/sync_kql_learn_signatures.py`, `sync_azure_monitor_tables.py`,
`sync_asim_schemas.py`, `sync_defender_functions.py` (advanced hunting's own functions, the
Defender dialect's), `sync_defender_schema.py` (every advanced hunting table's column names and
types, merged by `rows_model::profile_rows` under the Defender dialect only).

## Do not

- Hand-edit a generated catalog file under `data/catalogs/kql/`: rerun its sync script.

## Work items that change this crate

- UC-2.5 (#820): query analysis wired through `opentide-workspace`; `validate query` offline.
- UC-0.3 (#801): the KQL oracle in one CI.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
