# specifications-mir

The fixtures of `specs/mir.md` (contract `mir::1.0`, RFC 0045), copied from
opentidehq/specifications `fixtures/mir/` at 719da3c (specifications#452), with those of specifications#455. Each file
of `valid/` holds a `module`, an environment and what the module means in it; each file of
`invalid/` holds a `module` and, in `says`, what the reference check
(`scripts/mir_reference.py`) says of it. `crates/opentide-mir/tests/fixtures.rs` runs them.

`scripts/mir_reference.py` is the specification's own, copied from opentidehq/specifications at 719da3c.
`crates/opentide-lower/tests/common/` runs lowered queries on its `evaluate` until they run on `opentide-mir`'s
(#4516). Its `check` is not called here, so its schema is not copied.

The four fixtures of Unicode's tables (`letter-case-of-unicode`, `trim-white-space`, `word-uax29`,
`word-unicode`) and what they changed in the script are not here yet: they come with the evaluator's
tables (opentidehq/opentide#5303).
