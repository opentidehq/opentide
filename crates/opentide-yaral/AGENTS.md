# opentide-yaral — agent guide

The YARA-L 2.0 engine (Google Security Operations: `configurations.google_secops`, hunts with
`system: google_secops`, `.yaral` and `.yl2` files). Google publishes no grammar and no offline
compiler, so the engine approximates the tenant's compiler (`verifyRuleText`): it reports what
Google's pages say the compiler refuses and never claims a compile. A text goes through the
pure-Rust parser (`lexer`, `parser/`, `yaral.ungram`, on opentide-parse: a lossless rowan tree,
ADR 0012) and `check::checker::Checker` on the typed tree. Two profiles: a rule and a search
(a hunt). Catalogs (UDM, functions): `data/catalogs/yaral/` (`scripts/engine/sync_yaral_catalogs.py`).
Design, and each code with Google's page and its test: `docs/engine/YARAL.md`.

## Layout

ADR 0017's layout (`docs/internal/adr/0017-language-crate-layout.md`): `src/lib.rs` (the API and
`Engine`), `src/syntax.rs`, `src/lexer.rs`, `src/parser/` (with its unit tests,
`src/parser/tests.rs`), `src/yaral.ungram` and `src/generated/ast.rs`, `src/check/mod.rs` (the one
walk: the diagnostics and each token's capture handed to the highlight), `src/highlight.rs` (a
token's capture), `src/assist.rs` (hover, completion, signature help; also public as `editor`, its
old path), `src/catalog.rs` and `src/catalog_model.rs`. Domain modules:

- `src/grammar.rs`: the grammar as a specification, read by a proof run alone. `src/parser/` is
  proved to accept exactly it (`docs/internal/proofs.md`): a change of what the parser takes changes
  both, and the spec yara-l-1.0.
- `src/check/checker.rs`: `Checker`, the checks on the typed tree (sections, scope, windows,
  outcomes, condition, options, the catalogues).
- `src/check/nodes.rs`: the walk's step per node kind.
- `src/check/nav.rs`: the tree helpers the checks and the assists read (`field_segments`).
- `src/check/support.rs`: the checks' tables and helpers (section order and profiles, limits,
  durations, grouped fields, closest names, regex problems).

## Place

foundation, tier 2: depends on opentide-core, -dataset, -highlight and -parse; on no other query
engine (`xtask/layers.toml`). Used by opentide-analysis.

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogs are embedded (`opentide_dataset::text!`) and
  parsed once.
- An offline result is never reported as a tenant check: the live check is
  `opentide validate query --live` (`verifyRuleText`).
- Reference lists, data tables, composite producer names and curated rules live in the tenant: they
  are never reported unknown.
- Keywords are case-insensitive and reserved: a keyword is never a name.
- The typed AST (`src/generated/ast.rs`) is written by `cargo xtask codegen` from `yaral.ungram`:
  never edit it by hand. The lexer, the kinds and the typed AST are public but hidden, for the
  crate's tests; they are no API.

## Test

```bash
cargo nextest run --profile fast -p opentide-yaral
```

`tests/lexer_corpus.rs` the lexer; `tests/keywords.rs` the `KEYWORDS` table of opentide-highlight
against the lexer and the highlight; `tests/parser_corpus.rs`, `tests/trees.rs` (snapshots),
`tests/parser_mutations.rs` and `tests/parser_verdicts.rs` (the verdicts of the tree-sitter grammar
the parser replaced) hold the parser; `tests/ast_conformance.rs` and `tests/ast_accessors.rs` the
`.ungram` and its typed AST; `tests/parser_depth.rs` the parser's `max_depth` and `TooDeep`;
`tests/codes.rs` the checker; `tests/google_examples.rs` Google's own examples
(`crates/testdata/conformance/google-yaral/`, each with its codes); `tests/external_corpus.rs`
chronicle/detection-rules' community rules (left out of the fast profile); `tests/long_runs.rs` the
analysis's depth and length guards.

## Do not

- Claim a compile, or name a check the tenant did not run, from an offline result.
- Share code, catalogue or grammar with `opentide-yara`: YARA shares only the name.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill; the parser on opentide-parse: the
  [parser](../../.agents/skills/parser/SKILL.md) skill.
