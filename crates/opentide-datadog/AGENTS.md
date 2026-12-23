# opentide-datadog — agent guide

The Datadog log search syntax engine (`datadog`): the queries of Datadog Cloud SIEM detection
rules (the API's `event_query`) and `.datadog` files. The contract is
[`docs/internal/rfc-datadog-cloud-siem.md`](../../docs/internal/rfc-datadog-cloud-siem.md), §6;
the reference and the conformance results are [`docs/engine/DATADOG.md`](../../docs/engine/DATADOG.md).

| File | What |
|------|------|
| `src/lexer.rs` | The logos lexer: small pieces (words, escapes, phrases, punctuation) that the parser glues where they touch. Words, escapes and phrases are scanned by callbacks, never by a repeated regex class (the 1 MB stack) |
| `src/parser.rs` | The grammar on `opentide-parse`: modifiers bind tightest, then AND (written or implied), then OR, the same inside a value group. Runs of AND and of OR are one flat node; only a group is a level of `MAX_DEPTH` (1,000) |
| `src/datadog.ungram`, `src/generated/ast.rs` | The tree's shape, and the typed AST `cargo xtask codegen` writes from it |
| `src/check.rs` | The checks of RFC §6.7 in one walk (`walk`, ADR 0014 §5a), which hands each token to the highlight; a node's children are read through the typed AST (`ast::`), never by kind |
| `src/highlight.rs` | The highlight of §6.8: a token's capture from its kind and its parent's (`capture`) |
| `src/catalog.rs` | The reserved and standard attributes (`data/catalogs/datadog/`, `scripts/engine/sync_datadog_catalog.py`), for hover and completion |
| `src/assist.rs` | Hover and completion |
| `src/ocsf.rs` | A domain module: the checks, hover and completion of `@ocsf.*` attributes (Datadog Cloud SIEM's OCSF events) on `opentide-ocsf`'s catalog; `check.rs`'s walk calls it |

The files are the roles of ADR 0017's layout
([`docs/internal/adr/0017-language-crate-layout.md`](../../docs/internal/adr/0017-language-crate-layout.md)),
and `cargo xtask check-languages` holds them there. Its one domain module is `ocsf.rs`.

## Place

foundation, tier 2: depends on opentide-core, -dataset, -parse, -highlight, -ocsf. Used by
opentide-analysis.

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogue is pre-parsed by `build.rs` (#1743).
- Findings are `datadog_*` codes from `opentide_core::codes`, with the RFC's severities. A query
  that does not parse gets its first syntax error only (`datadog_range` inside a range,
  `datadog_parse_error` elsewhere): advice on a tree recovery rebuilt is noise.
- Profiles follow the two Datadog APIs, which do not take the same syntax (the probes of
  `crates/testdata/oracles/datadog/`, #1918): `rule` (a detection rule's query: `*:term` is an
  error, and the forms a rule takes but never matches are warnings: `#name`, a duration unit,
  a CIDR block as a value) and `search` (a `.datadog` file, a hunt, `opentide query`: Logs
  Search, which refuses an open range bound). A raw file is `search`.
- An error is a form Datadog refuses with a 400; a form it takes is at most a warning, but for
  the never-matches reported on purpose (`live_verdicts.rs`' `SILENT`: `@attr>N` without its
  colon, a `!` inside a term). `tests/live_verdicts.rs` holds both profiles to the probes.
- The precedence is settled (AND, written or implied, tighter than OR; `&&`, `||` and `!` are
  operators): `datadog_mixed_boolean` states it, and stays a warning.
- An attribute the catalogue lacks is never a finding: pipelines remap attributes (RFC §14).
  `datadog_unknown_attribute` is a hint on a dotted bare key only. The one closed namespace is
  `@ocsf.*`: OCSF fixes its names, so a path outside `opentide-ocsf`'s catalog is
  `datadog_ocsf_attribute` (a warning, with the near miss), and a literal an enum attribute
  (`class_uid`, `severity_id`, any `*_id`; `class_name`, `category_name`) cannot take is
  `datadog_ocsf_value`. The catalog holds the Windows, Linux and macOS extensions, so their
  uids and attributes are checked; the uids of an extension it lacks (a vendor's,
  `opentide_ocsf::is_unheld_extension_uid`, shared with opentide-s1ql) are not. Wildcards, comparisons and ranges are never checked as values.
- The `datadog` platform embeds the language: a block's `queries[].query` (profile `rule`) and a
  `system: datadog` hunt (profile `search`), through opentide-analysis's `tide::platform_field_language`
  and `hunt_query_language`. A case's `condition` is the platform model's, not this crate's.

## Test

```bash
cargo nextest run --profile fast -p opentide-datadog
cargo test -p opentide-analysis --test corpus_gate --test parser_baseline --test deep_queries
```

`src/tests.rs` (the grammar, every code with its RFC example, the single walk's visit count),
`tests/published.rs` (Datadog's 2,895 published queries: no error but `EXCEPTIONS.toml`'s, the
count of each code pinned), `tests/parser_depth.rs` (a million characters of every token class
on a 1 MB stack), `tests/long_runs.rs` (growth, never absolute time), `tests/lexer_corpus.rs`
and `tests/parser_corpus.rs` (every fixture, published query and broken twin: the lexemes tile
it, the tree holds every byte, no toolkit guard fires, a valid fixture parses clean),
`tests/trees.rs` and `tests/ast_conformance.rs`, `tests/live_verdicts.rs` (the recorded verdicts
of a live organisation) and `tests/tenant_rules.rs` (ignored: an organisation's rules, from a dump
outside the repository). The VRL oracle is `scripts/engine/oracles/datadog/`.

## Do not

- Hand-edit `data/catalogs/datadog/` or `src/generated/ast.rs`: regenerate them.
- Copy Datadog's documentation text into the catalogue: it holds facts only (`NOTICE`).
- Vendor VRL's grammar: the Datadog oracle fetches it at a pinned commit, and nothing VRL-derived ships.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill.
