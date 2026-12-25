# opentide-unicode — agent guide

Unicode's tables, which the detection MIR's proofs take as given (#5234): letters, digits, white
space, letter case, word breaks and categories, of version 17.0.0
([`specs/mir.md`](https://github.com/opentidehq/specifications/blob/main/specs/mir.md),
"Unicode" and "What is trusted").

## Place

foundation, tier 0: depends on `opentide-semantics`, for the names, and `vstd`. Only `opentide-mir`
and what is above it uses it.

## Invariants

- `src/tables.rs` is generated: never edit it.
  `python3 -I scripts/engine/sync_unicode_tables.py --ucd DIR` writes it from the files of
  `https://www.unicode.org/Public/17.0.0/ucd/`, which it knows by their SHA-256; `--check` compares.
- Each function is `external_body`, hands out one table and states that it is in order and says what
  `opentide-semantics` names. Nothing else belongs here: looking a character up is proved, in
  `opentide-mir`'s `unicode`.
- The version is the specification's. It changes there first.
- Each function has a row in the trusted base of
  [`docs/internal/proofs.md`](../../docs/internal/proofs.md).

## Test

`opentide-mir`'s `tests/unicode.rs` compares every character with the standard library, whose tables
are of the same version, and runs Unicode's own test of word boundaries.
