# opentide-real — agent guide

The functions of doubles that the detection MIR's proofs take as given (#4515): the one trusted part
of its arithmetic ([`specs/mir.md`](https://github.com/opentidehq/specifications/blob/main/specs/mir.md),
"What is trusted").

## Place

foundation, tier 0: depends on `opentide-semantics`, for the names, and `vstd`. Only `opentide-mir`
and what is above it uses it.

## Invariants

- Each function is `external_body`, reads or prints one double with the standard library, and states
  that the result is the function of that name in `opentide-semantics`; `axiom_reads_back` states what printing and reading
  a double have to do with each other. Nothing else belongs here: logic goes in
  `opentide-mir`, where it is proved.
- Each function has a row in the trusted base of
  [`docs/internal/proofs.md`](../../docs/internal/proofs.md).

## Test

`opentide-mir`'s tests compare what it reads with another reader, and what it writes with the standard
library's (`tests/write.rs`).
