# opentide-yara — agent guide

The YARA engine (HarfangLab `configurations.harfanglab.yara`, Bitdefender GravityZone
`configurations.bitdefender.yara`, `.yar` and `.yara` files): YARA-X 1.x is the language (#1225),
so what YARA-X refuses is an error. A signature goes through the platform profile's text checks,
VirusTotal's `yara-x-parser` (its errors classified in `errors.rs`), then `check::Checker` (the
symbol table, types, the module catalogue and the profile's portability check,
`yara_x_only_syntax`). `.yar` files are formatted with `yara-x-fmt`. Catalogs: `data/catalogs/yara/`
(the module catalogue, written by `cargo xtask codegen` from YARA-X's reflection of its modules,
`scripts/engine/yara-modules`). Design, and each code with its source and its test:
`docs/engine/YARA.md`.

## Layout

ADR 0017's layout (`docs/internal/adr/0017-language-crate-layout.md`), YARA's subset (§4): the
syntax, lexer and grammar are `yara-x-parser`'s, and there is no `.ungram`. `src/lib.rs` (the API
and `Engine`), `src/check.rs` (`Checker`, on the AST), `src/highlight.rs` (each CST token's
capture), `src/assist.rs` (symbols, folding, definitions, references, hover, completion and
signature help; also public as `editor`, its old path), `src/catalog.rs` and
`src/catalog_model.rs`. Domain modules:

- `src/cst.rs`: the adapter over `yara-x-parser`'s CST: the last parse per thread, its tokens,
  folding and parenthesis pairs.
- `src/errors.rs`: `yara-x-parser`'s errors as yara-1.0 codes.
- `src/atoms.rs`: libyara's atom quality, behind `yara_slow_pattern`.
- `src/regexp.rs`: YARA's regular expressions as YARA-X reads them (`yara_regexp`, the portability
  check's YARA-X-only forms).

## Place

foundation, tier 2: depends on opentide-core, -dataset and -highlight, and on `yara-x-parser` and
`yara-x-fmt`; on no other query engine (`xtask/layers.toml`). Used by opentide-analysis and
-cli.

## Invariants

- I/O-free: no `std::fs` in `src/`; the catalogs are embedded (`opentide_dataset::text!`) and
  parsed once.
- The `yara-x` compiler crate is never a dependency: it brings a WebAssembly runtime and breaks the WASI build.
  It is an oracle only (`scripts/engine/oracles`, the `yara-x` wheel), as are the Python YARA bindings;
  `scripts/engine/ci-oracle.sh` fails if a shipped manifest depends on either.
- Findings are `opentide_core::Diagnostic`s with codes from `opentide_core::codes`, YARA-X's own
  message kept.
- A profile that does not take a YARA-X-only construct refuses it (`yara_x_only_syntax`); libyara's
  quirks that YARA-X refuses are errors, not warnings.

## Test

```bash
cargo nextest run --profile fast -p opentide-yara
```

`tests/conformance.rs` holds the engine to the YARA-X verdicts recorded in
`crates/testdata/conformance/yara/cases.json` (`scripts/engine/sync_yara_conformance.py`), with the
exceptions of `crates/testdata/oracles/exceptions.toml`; `tests/codes.rs` and `tests/document.rs`
the codes and the editor features; `tests/keywords.rs` the `KEYWORDS` table of opentide-highlight
against YARA-X's tokens and the highlight; `tests/trees.rs` YARA-X's CST of each corpus file
(snapshots); `tests/long_runs.rs` the CST's editor features on long and deep input on a 1 MB stack;
`tests/external_corpus.rs` the public rules (left out of the fast profile). The live `yara-x` wheel runs in `scripts/engine/ci-oracle.sh` (`oracle.yml`).

## Do not

- Add the `yara-x` compiler crate, or the Python YARA bindings, to any shipped manifest.
- Share code, catalogue or grammar with `opentide-yaral`: YARA-L shares only the name.

## Every engine crate

- Lints, tests, snapshots and the layer rule: [`crates/AGENTS.md`](../AGENTS.md); the Rust
  conventions (errors, `OnceLock` catalogs, dependencies): the
  [rust-engine](../../.agents/skills/rust-engine/SKILL.md) skill; the catalogs and the conformance
  corpora: the [catalogs](../../.agents/skills/catalogs/SKILL.md) skill.
