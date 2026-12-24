# opentide-lucene — agent guide

The Lucene classic query syntax as Elasticsearch's `query_string` reads it (Elastic rules with
`language: lucene`) and as Carbon Black Cloud uses it (the Carbon Black dialect, its field
catalog in `data/catalogs/carbon_black/`) and as Graylog uses it (the Graylog dialect, its Graylog Schema field catalogue in `data/catalogs/graylog/`), with Lucene's own regular-expression grammar for
`/regexp/` bodies (`regexp`).

## Place

foundation, tier 3: depends on opentide-core, -ecs, -parse, -highlight, and opentide-kuery (`parses`: a Lucene error that Kibana KQL accepts is one sign of a rule written for `language: kuery`). Used by opentide-esql, -eql, -tide and -analysis.

## Layout

ADR 0017's files ([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)):
`lib.rs` the API and dispatch, `syntax.rs` the kinds, `lexer.rs` (by hand, not logos),
`parser.rs`, `check.rs` the one walk and the checks, `highlight.rs` the capture rule, `assist.rs`
hover, completion and `fields` in each dialect, `tests.rs` the unit tests. No `.ungram` (ADR 0012's
exception: a tree of a few kinds). Domain modules: `tree.rs` (the `Node` view of the tree and
`walk_once`, the walk `check.rs` runs), `regexp.rs` (Lucene's `RegExp` grammar), `ecs.rs` (the ECS
value checks), and the dialects `graylog.rs` (with `graylog_schema.rs`, the Graylog Schema's fields) and `carbon_black.rs` (ADR 0015).

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogs are compiled in (`include_str!`) and parsed once (`OnceLock`).
- Lucene findings are `opentide_core::Diagnostic`s with codes from `opentide_core::codes`; no error enum of its own.
- Boolean operators are upper case only; clauses have no precedence; escapes drop one backslash at a time. These are Lucene's rules, checked after the grammar.
- `regexp` follows Lucene's `RegExp` and its determinization limit, not PCRE.

## Test

```bash
cargo nextest run --profile fast -p opentide-lucene
```

ADR 0017's tests: `tests/lexer_corpus.rs` (the lexemes tile every corpus file and its prefixes),
`tests/parser_corpus.rs`, `tests/parser_depth.rs` (the nesting limit on a 1 MB stack),
`tests/long_runs.rs`, `tests/keywords.rs` (the `KEYWORDS` table against the lexer and the
highlight) and `tests/trees.rs` (snapshots in `tests/snapshots/`).
`tests/lucene_queryparser_cases.rs` holds Lucene's own cases; `tests/external_carbon_black.rs` runs
the converted SigmaHQ corpus. The nightly compares the parser with Lucene's
(`scripts/engine/ci-oracle.sh lucene`, SigmaHQ's rules among its queries) and `src/regexp.rs` with
both Lucenes Elasticsearch ships (`ci-oracle.sh regexp`, which runs `tests/regexp_oracle.rs`). Run
the latter after any change to `regexp.rs`: it takes a minute and needs java.

## Do not

- Treat a lower-case `and` or `or` as an operator.

## Work items that change this crate

- UC-2.5 (#820): query analysis wired through `opentide-workspace`.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
