# opentide-exabeam — agent guide

The Exabeam Query Language engine (Exabeam New-Scale SIEM: `configurations.exabeam.sequences[].query`,
hunts with `system: exabeam`, `.exabeam` files). Exabeam's guides call the language "EQL";
opentide never does, because `eql` is Elastic's: the language id is `exabeam`. Exabeam publishes no
grammar and no parser, so the verdicts follow the reference checker of opentidehq/specifications'
`exabeam-1.0` step for step: the tree on opentide-parse (`parser.rs`) reads a query as that checker
does, token for token and error for error, and `check.rs` reports its codes in one walk of that
tree, which also highlights (#1612: one parse per analysis). The fields, subjects, activity types
and outcomes come from Exabeam's Common Information Model (`data/catalogs/exabeam/`,
`scripts/engine/sync_exabeam_catalog.py`).
Two profiles: `rule` and `search`. Design and conformance: `docs/engine/EXABEAM.md`.

The files are the roles of ADR 0017's layout
([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)),
and `cargo xtask check-languages` holds them there. `lib.rs` is the API and its dispatch;
`syntax.rs` the kinds and the rowan language, `lexer.rs` the scanners the grammar reads each
token with and the context-free pieces of the text it does not read, `parser.rs` the grammar on
opentide-parse (the reference checker's reading, into the tree), `exabeam.ungram` the tree's shape
and `generated/ast.rs` its typed AST (`cargo xtask codegen`), `highlight.rs` a token's capture,
`check.rs` the one walk: the diagnostics, and each token handed to the highlight (the statements of
the advanced form under `search` are still `verdict.rs`'s to check, until #1612's next step);
`verdict.rs` the verdict parser it replaces, kept as the reference `tests/one_walk.rs` compares the walk with;
`assist.rs` hover and completion,
`catalog.rs` and `catalog_model.rs` the Common Information Model. Beside the canonical tests:
`tests/reference.rs`, `tests/conformance.rs`, `tests/captures.rs` and `tests/content_hub.rs`.

## Place

foundation, tier 2: depends on opentide-core, -dataset, -highlight and -parse; on no other query
engine (`xtask/layers.toml`). Used by opentide-analysis.

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogs are embedded (`opentide_dataset::text!`) and
  parsed once.
- `parser.rs` and `check.rs` follow the reference checker step for step; its verdict on every conformance query
  is recorded in `crates/testdata/conformance/exabeam/reference.json`
  (`scripts/engine/sync_exabeam_conformance.py`) and the engine must agree.
- Regular expressions are RE2's: read with `regex-syntax`, after RE2's own rules and refusals.
- The SQL-like operators (`SELECT`, `GROUP-BY`, ...) belong to this language's advanced grammar and
  to no generic SQL support, which opentide does not have.

## Test

```bash
cargo nextest run --profile fast -p opentide-exabeam
```

`tests/reference.rs` and `tests/conformance.rs` hold the engine to the reference checker;
`tests/tree_verdicts.rs` the tree to the verdict parser (the same first error, message and
offset, and the same tokens, over the corpus with every prefix and one-character edit);
`tests/one_walk.rs` the walk's findings, tokens and context lookups to the verdict parser's, byte
for byte, under both profiles, over the same texts;
`tests/ast_conformance.rs` the trees against `exabeam.ungram` and its accessors;
`tests/trees.rs` (snapshots), `tests/captures.rs` and `tests/keywords.rs` the tree and its
highlighting; `tests/lexer_corpus.rs` and `tests/parser_corpus.rs` the lexer and the parser over
every `.exabeam` file of `crates/testdata` (the pieces tile it, the tree holds every byte, no
toolkit guard fires, a query no one broke parses clean); `tests/parser_depth.rs` the tree's
`MAX_DEPTH` (200 levels of groups, `NOT`s and `FOREACH`s on a 1 MB stack, then one error) and
flat chains;
`tests/long_runs.rs` the length guards. `tests/content_hub.rs` measures Exabeam's
published correlation rules, which may not be redistributed: it is ignored and reads a local
checkout.

## Do not

- Call the language "EQL" in code, codes or docs.
- Reshape `parser.rs` or `check.rs` for style: they mirror the reference checker so that a diff
  against it stays readable.
- Parse a text twice: the checks and the highlight read the one tree, in one walk
  (`one_parse_and_one_walk_per_analysis` counts it).

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
