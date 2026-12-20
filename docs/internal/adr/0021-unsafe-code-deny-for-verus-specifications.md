---
title: "0021: unsafe_code is deny, not forbid, so Verus specifications of the standard library can live in one module"
description: "The workspace lowers unsafe_code from forbid to deny so that one module, crates/opentide-spec/src/std_specs.rs, can hold Verus's assume_specification (an unsafe fn in a proof run, erased whole from a normal build) with allow(unsafe_code) under cfg(verus_keep_ghost). cargo xtask verify-scope fails on an allow or expect of the lint anywhere else and on any unsafe keyword outside the two crates that copy the table, so the relaxation reaches no code that runs. Each std function a proof relies on gets one specification there, and the per-crate external_body wrappers go."
---

# 0021: `unsafe_code` is `deny`, not `forbid`, so Verus specifications of the standard library can live in one module

| | |
|---|---|
| Status | Accepted; implemented ([#4117](https://github.com/opentidehq/opentide/issues/4117), epic [#4114](https://github.com/opentidehq/opentide/issues/4114)) |
| Date | 2026-12-20 |
| Decision | [#4117](https://github.com/opentidehq/opentide/issues/4117) |
| Issues | [#4117](https://github.com/opentidehq/opentide/issues/4117); the proofs' trusted base, [`docs/internal/proofs.md`](../proofs.md); the lint's own record, [`unsafe.md`](../unsafe.md) |

## Context

A Verus proof that calls a function of the standard library or another crate needs a contract for
it. Verus states one as an `assume_specification`, declared once and used by every caller. The
workspace could not use it: the macro expands it, in a proof run, to an `unsafe fn` (the verifier
reads the signature and contract, and never runs the body), and the workspace's
`unsafe_code = "forbid"` refuses an `unsafe` item whatever `allow` is written beside it.

What the proofs did instead was write, in each crate that needed one, a function with
`#[verifier::external_body]` that calls the std function and states the contract on its own
signature. By the audit of December 2026 that is a copy of the same four or five facts
(`String::with_capacity` is empty, `char::is_alphanumeric` returns, `str::trim` returns a
sub-slice, `str::to_lowercase` is a function of the text, `f64::is_finite`) in eleven crates,
each its own row in the trusted base, each a new place for a wrapper to claim more than std
does, and each a call site that a reader must know is not `std`'s.

Verus's macro erases an `assume_specification` in a normal build (`Item::AssumeSpecification` in
`verus_builtin_macros`' `syntax.rs`: `if self.erase_ghost.erase() { Item::Verbatim(quote!{}) }`).
Checked here on the pinned release: a crate holding one builds under `forbid(unsafe_code)`, and
`-Zunpretty=expanded` shows the module empty. The `unsafe` exists only when `cfg(verus_keep_ghost)`
is set, that is, when `cargo verus` runs.

## Decision

1. **`[workspace.lints.rust] unsafe_code = "deny"`.** Every member still inherits the table, and
   nothing in a normal build changes: `deny` refuses `unsafe` as `forbid` did, but can be allowed
   by an attribute.
2. **One module may allow it, for a proof run only.**
   `crates/opentide-spec/src/std_specs.rs` starts with
   `#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]` and holds every
   `assume_specification` of the workspace: one for each std (or third-party) function a proof
   calls, stating what the library documents and no more. `opentide-spec` is the crate below every
   other (`xtask/layers.toml`) and is erased from a normal build, so any proof reaches it.
3. **The relaxation is held to that module by a gate.** `cargo xtask verify-scope`
   (`xtask/verus/src/unsafe_gate.rs`, also CI's `build` job and `scripts/ci-local.sh --quick`)
   fails on
   - an `allow`, `expect` or `warn` of `unsafe_code` in the `src/` of any workspace package except
     the two that copy the lint table for their own `unsafe` (`bindings/node`,
     `crates/opentide-fuzz-engine`, `xtask/tests/lint_policy.rs`'s `UNSAFE_CRATES`);
   - the module itself, when it lacks the attribute above or allows the lint in a normal build;
   - the `unsafe` keyword in the code (comments and strings aside) of any other package, which
     `xtask/tests/unsafe_listing.rs` already holds to `docs/internal/unsafe.md`'s rows.
4. **What a specification may say** is what the trusted base lists: the documented behaviour of the
   function, and never more than a wrapper stated. A function the proofs need only to return has a
   specification with no `ensures`. A review of a new one is a review of a trusted claim.

## Consequences

- The wrappers that only forward to std (`string_with_capacity`, `with_capacity`, `is_alphanumeric`,
  `trim_text`, `same_text`, `lowercase`, `shrink`, `reserve_text`, `finite`, `char_of`, ...) are
  deleted, and their callers call std directly: the code a proof is about is the code that runs,
  and a normal build is unchanged (`cargo xtask verify --compare`, with `--erased`).
- The trusted base has one row for each specification, all in one file, instead of a row for each
  copy.
- `deny` is weaker than `forbid` in one respect: an `#[allow(unsafe_code)]` in a new place
  compiles. The gate above fails it, and `docs/internal/unsafe.md`'s listing fails an `unsafe`
  keyword with no row, so the set of places is the same as before plus the one module, which has
  no `unsafe` keyword in its source.
- Adapters that model a third-party crate's behaviour (`logos`, `rowan`, `regex`, `saphyr`,
  `ruzstd`, `url`, `indexmap`, the lexer helpers per language) stay `external_body` where they are:
  each is part of a proof's own structure, not a std contract to share, and an
  `assume_specification` is used for them only when it is strictly simpler and claims no more.

## Alternatives

- **Keep `forbid` and the wrappers.** The status quo: no change to the lint, a wrapper per crate.
  Rejected: the wrappers duplicate and drift, and each needs the reader to trust a call site.
- **`unsafe_code = "deny"` on `opentide-spec` alone.** The crate would copy the table (as
  `bindings/node` does) instead of inheriting it, and its manifest would differ from the
  workspace's in the one place that matters. That is the narrower relaxation, but it leaves the
  workspace's `forbid` for every crate that holds a specification, and Verus expands a
  specification in the crate that writes it, so every crate that needed a specification of its own
  (a third-party function) would copy the table too. A module with a gate is the smaller surface.
- **A `#![allow(unsafe_code)]` without `cfg_attr`.** Rejected: a normal build keeps the lint, so
  that an `unsafe` written into the module by mistake still fails it.
