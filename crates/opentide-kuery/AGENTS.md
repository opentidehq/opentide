# opentide-kuery — agent guide

The Kibana Query Language (`kuery`) engine: parse as Kibana's `grammar.peggy` does, Kibana's
literal rules (an unquoted literal ends at an unescaped `not` and whitespace), Lucene syntax that
KQL reads as plain text, ECS checks, highlighting, hover and completion. `kuery` is Elastic's KQL;
Kusto is `opentide-kql`.

## Place

foundation, tier 2: depends on opentide-core, -ecs, -parse, -highlight. Used by opentide-lucene (`parses`), -esql (`elasticsearch`), -tide and -analysis. `analyze` takes the Lucene grammar's verdict (`opentide_lucene::parses`) as an argument: Lucene sits above this crate.

## Layout

ADR 0017's files ([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)):
`lib.rs` the API and dispatch, `syntax.rs` the kinds, `lexer.rs`, `parser.rs`, `check.rs` the one
walk and the checks, `highlight.rs` the capture rule, `assist.rs` hover, completion and `fields`,
`tests.rs` the unit tests. No `.ungram` (ADR 0012's exception: a tree of a few kinds). Domain
modules: `ecs.rs`, the ECS value checks (`ecs_diagnostics`), and `elasticsearch.rs`, the text as
Elasticsearch's own KQL grammar reads it, for ES|QL's `KQL()`: a lexer and a parser of its own into
the same kinds, checked by the same walk (`Reader`).

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogs are compiled in (`include_str!`) and parsed once (`OnceLock`).
- Kibana KQL findings are `opentide_core::Diagnostic`s with codes from `opentide_core::codes`; no error enum of its own.
- Never confuse `kuery` with Microsoft KQL (`kql`): different crates, catalogs and codes.

## Test

```bash
cargo nextest run --profile fast -p opentide-kuery
```

`tests/lexer_corpus.rs`, `tests/parser_corpus.rs` and `tests/parser_depth.rs` hold the lexer and
the parser to the corpus and the nesting limit, through the `debug_lex`, `debug_roundtrip` and
`DEBUG_MAX_DEPTH` hooks. The nightly compares the parser with Kibana's own grammar
(`scripts/engine/ci-oracle.sh kuery`); `tests/elasticsearch_verdicts.rs` holds the verdicts of live
Elasticsearch clusters (`scripts/engine/oracles/elasticsearch/kql_verdicts.py`); `tests/opensearch_dashboards_cases.rs`
ports OpenSearch Dashboards' cases.

## Do not

- Share a parser or a code with `opentide-kql`.

## Work items that change this crate

- UC-2.5 (#820): query analysis wired through `opentide-workspace`.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
