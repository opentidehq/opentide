# opentide-cql — agent guide

The CrowdStrike Query Language (CQL) engine of Falcon LogScale and Falcon Next-Gen SIEM
(`configurations.crowdstrike.query`, hunts with `system: crowdstrike`, `.cql` files): its
parser (`src/lexer.rs`, whose modes read what CQL lexes by position, and `src/parser.rs`, on
`opentide-parse`, with `cql.ungram`) builds the tree,
`check` runs CrowdStrike's compile-time rules on the tree, reading a node's children
through the typed AST (`ast::`, generated from `cql.ungram`), and `assist` gives hover, completion and
signature help. Catalogs: `data/catalogs/cql/` (`scripts/engine/sync_cql_catalog.py`). Design:
`docs/engine/CQL.md`.

The files are the roles of ADR 0017's layout
([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)),
and `cargo xtask check-languages` holds them there. Its one domain module is `src/cps.rs` (field near misses in CrowdStrike Parsing Standard data and for Falcon events, run from `check.rs`'s walk; rules in the module docs and `docs/engine/CQL.md`); beside the
canonical tests are `tests/productions.rs` (the productions the corpus gate requires, against
the parser) and `tests/linear_ranges.rs` (findings to LSP ranges stay linear).

## Place

foundation, tier 2: depends on opentide-core, -dataset, -parse, -highlight, -ecs. Used by opentide-analysis.

## Invariants

- `src/grammar.rs` states what the parser accepts, and `src/parser.rs` is proved to accept exactly that
  (`cargo xtask verify -p opentide-cql`): a change to what CQL accepts changes both.
- I/O-free: no `std::fs` in `src/`; the catalogs are compiled in (`include_str!`) and parsed once (`OnceLock`).
- CQL findings are `opentide_core::Diagnostic`s with `cql_*` codes from `opentide_core::codes`; no error enum of its own.
- Errors are what LogScale refuses to compile; a field, saved search, lookup file or repository is never reported unknown: they live in the tenant. The one field finding is a near miss of a known name (`cql_unknown_field` for ECS names in CPS data, a warning; `cql_event_field_near_miss` for Falcon event fields, a hint).
- A correlation rule (`Profile::CORRELATION_RULE`) adds `cql_correlate_aggregate`; a hunt or a `.cql` file does not.
- CrowdStrike's `offline_languages` is `["cql"]` in the platform registry (`PLATFORMS`, `crates/opentide-schema/src/platforms.rs`), so `opentide validate`, `opentide validate query --platform crowdstrike`, `opentide lint` and MCP `validate_query` report the `cql_*` codes offline, as the editor and `opentide tui` do. `--live` stays `supported: false` for CrowdStrike (`live_check: false`): there is no live validation.

## Test

```bash
cargo nextest run --profile fast -p opentide-cql
cargo nextest run -p opentide-analysis --test external_cql
```

`src/tests.rs` (the checks), `crates/opentide-analysis/tests/corpus_gate.rs` (one valid and one invalid
fixture per production in `crates/testdata/corpus/cql/`) and `crates/opentide-analysis/tests/external_cql.rs`
(CrowdStrike's public queries, each clean, and a twin with one injected fault). No oracle runs in CI:
CQL is closed source (`scripts/engine/oracles/README.md`).

## Do not

- Hand-edit `data/catalogs/cql/`: regenerate it with the sync script, which refuses a function without a summary written for this repository.
- Copy CrowdStrike's documentation text: the catalogs hold facts only (`NOTICE`).

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
- Items of the plan (`docs/internal/unified-core.md`, §6) that reach every engine crate: UC-0.3
  (#801) one CI with nextest; UC-X.1 (#843) unsafe policy, cargo-deny and fuzzing in CI; UC-X.2
  (#844) coverage gates per crate; UC-5.5 (#840) the lockstep release train.
