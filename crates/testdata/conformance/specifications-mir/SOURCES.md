# specifications-mir

The fixtures of `specs/mir.md` (contract `mir::1.0`, RFC 0045), copied from
opentidehq/specifications `fixtures/mir/` at be4b20f (specifications#489), with
`valid/expand-missing-beside-empty.json` at 4338ad2 (specifications#491) and the `held-*`
fixtures of the term `held` at 1f07d9f (specifications#490). Each file
of `valid/` holds a `module`, an environment and what the module means in it; each file of
`invalid/` holds a `module` and, in `says`, what the reference check
(`scripts/mir_reference.py`) says of it. `crates/opentide-mir/tests/fixtures.rs` runs them.

`scripts/mir_reference.py` is the specification's own, copied from opentidehq/specifications at 4338ad2,
with `mir_regex.py`, which it reads and matches regular expressions with, and `mir_real.py`, which
computes roots, logarithms and angles.
`crates/opentide-lower/tests/common/` runs lowered queries on its `evaluate` until they run on `opentide-mir`'s
(#4516). `crates/opentide-mir/tests/differential.rs` compares `evaluate` with it on generated
modules. Its `check` is not called here, so its schema is not copied.
