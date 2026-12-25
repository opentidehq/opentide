# opentide-zones — agent guide

The time zone database that the detection MIR's proofs take as given (#5234): the one trusted part of
its time zones ([`specs/mir.md`](https://github.com/opentidehq/specifications/blob/main/specs/mir.md),
"What is trusted").

## Place

foundation, tier 0: depends on `opentide-semantics`, for the name, `jiff-tzdb`, which holds the
database, and `vstd`. Only `opentide-mir` and what is above it uses it.

## Invariants

- `file` is `external_body` and gives a zone's TZif file as the database has it. Nothing else belongs
  here: what the file means is defined in `opentide-semantics` (`zone`), and reading it is proved in
  `opentide-mir` (`zone`).
- The database is the one compiled in, never the host's: a query gives the same rows on every machine.
- `file` has a row in the trusted base of
  [`docs/internal/proofs.md`](../../docs/internal/proofs.md).

## Test

`opentide-mir`'s `tests/zone.rs` compares every zone of the database with jiff's reader, at the first 250
changes of its clocks and at some of those that its rule makes after them.
