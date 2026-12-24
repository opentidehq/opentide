# specifications-mir

The fixtures of `specs/mir.md` (contract `mir::1.0`, RFC 0045), copied from
opentidehq/specifications `fixtures/mir/` at 42c0de0 (specifications#378). Each file
of `valid/` holds a `module`, an environment and what the module means in it; each file of
`invalid/` holds a `module` and, in `says`, what the reference check
(`scripts/mir_reference.py`) says of it. `crates/opentide-mir/tests/fixtures.rs` runs them.

`scripts/mir_reference.py` and `schemas/mir.1.0.schema.json` are the specification's own, copied from
opentidehq/specifications at cfeea63 with their paths kept, because the one reads the other.
The script and `valid/word-open-any.json` are those of specifications#402.
`crates/opentide-lower/tests/common/` runs lowered queries on it until `opentide-mir` evaluates.
