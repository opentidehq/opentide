# Spec gaps: is the contract enough?

A proof says the code meets its contract, never that the contract says enough. The nightly's
spec-gap run mutates the proved functions (`#[verus_spec]`, `#[verus_verify]`; not inside
`verus!`) and runs `cargo xtask verify -p <crate> --file <file>` and then the package's tests on each mutant: one
that **verifies and passes the tests** is a "proved-code gap" in the night's mutation report (label `mutants`,
[`mutants`](../../mutants/SKILL.md), section 5). Answer it by strengthening the contract (the
result's value in `ensures`, a loop `invariant` that pins the state, a `requires` the change
breaks) until the mutant no longer verifies, or with the test that fails on it, or show it is
equivalent. Writing the contract, ask what mutants of the body would still verify: a result left
unconstrained, a loop whose invariant says nothing about the output, a branch no `ensures` mentions.
Method and cost: [`docs/internal/test-strength.md`](../../../../docs/internal/test-strength.md), "The
proved code: spec gaps".
