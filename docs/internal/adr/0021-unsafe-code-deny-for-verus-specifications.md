---
title: "0021: opentide-spec copies the lint table with unsafe_code deny, so Verus specifications of the standard library can live in one module"
description: "The workspace keeps unsafe_code = forbid. One crate, opentide-spec, copies the lint table with deny so that one module, std_specs.rs, can hold Verus's assume_specification (an unsafe fn in a proof run, erased whole from a normal build) with allow(unsafe_code) under cfg(verus_keep_ghost). cargo xtask verify-scope fails on an allow or expect of the lint anywhere else, in any target of any crate, and on any unsafe keyword outside the two crates that write it. Each std function a proof relies on gets one specification there, and the per-crate external_body wrappers go."
---

# 0021: `opentide-spec` copies the lint table with `unsafe_code` `deny`, so Verus specifications of the standard library can live in one module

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

1. **The workspace keeps `[workspace.lints.rust] unsafe_code = "forbid"`.** Every crate but three
   still inherits it, and `forbid` is the compiler's own refusal: an `allow` of the lint written
   in one of them does not compile.
2. **`crates/opentide-spec` copies the table with `unsafe_code = "deny"`**, as `bindings/node` and
   `crates/opentide-fuzz-engine` do (`xtask/tests/lint_policy.rs` lists it in `UNSAFE_CRATES`
   with its reason and fails when the copy differs from the workspace's table in anything else).
   It is the crate below every other (`xtask/layers.toml`) and is erased from a normal build, so
   any proof reaches it, and it is the only crate that writes an `assume_specification`.
3. **One module of it may allow the lint, for a proof run only.**
   `crates/opentide-spec/src/std_specs.rs` starts with
   `#![cfg_attr(verus_keep_ghost, allow(unsafe_code))]` and holds every `assume_specification`
   of the workspace: one for each std (or third-party) function a proof calls, stating what the
   library documents and no more. A normal build keeps `deny` there too.
4. **The relaxation is held to that module by a gate.** `cargo xtask verify-scope`
   (`xtask/verus/src/unsafe_gate.rs`, also CI's `build` job and `scripts/ci-local.sh --quick`)
   reads the `src/`, `tests/`, `benches/`, `examples/` and `build.rs` of every workspace package
   and fails on
   - an `allow`, `expect` or `warn` of `unsafe_code` in any file but `std_specs.rs`, in any
     package but the two that write `unsafe` (`bindings/node`, `crates/opentide-fuzz-engine`);
   - `std_specs.rs`, when it lacks that attribute exactly, or names the lint in any other
     attribute (the `allow` must sit inside the one `cfg_attr(verus_keep_ghost, ..)`, not beside
     it, not under another condition, not as `expect`);
   - the `unsafe` keyword in the code (comments and strings aside) of any package but those two,
     which `xtask/tests/unsafe_listing.rs` holds to `docs/internal/unsafe.md`'s rows.
   A test of `lint_policy.rs` holds the gate's list of unsafe-writing packages
   (`UNSAFE_PACKAGES`) equal to `UNSAFE_CRATES` without `opentide-spec`.
5. **What a specification may say** is what the trusted base lists: the documented behaviour of the
   function, and never more than a wrapper stated. A function the proofs need only to return has a
   specification with no `ensures`. A review of a new one is a review of a trusted claim.

## Consequences

- The wrappers that only forward to std (`string_with_capacity`, `with_capacity`, `is_alphanumeric`,
  `trim_text`, `same_text`, `lowercase`, `shrink`, `reserve_text`, `finite`, `char_of`, ...) are
  deleted, and their callers call std directly: the code a proof is about is the code that runs,
  and a normal build is unchanged (`cargo xtask verify --compare`, with `--erased`).
- The trusted base has one row for each specification, all in one file, instead of a row for each
  copy.
- The relaxation is one crate wide, not workspace wide: in every other crate but the two that
  write `unsafe`, an `#[allow(unsafe_code)]` still does not compile. In `opentide-spec` itself
  `deny` is weaker than `forbid`, so an `#[allow(unsafe_code)]` in a file other than `std_specs.rs`
  compiles there, and the gate (grep-level, not a parse) is what fails it. `docs/internal/unsafe.md`'s
  listing fails an `unsafe` keyword with no row, so the set of places is the same as before plus
  the one module, which has no `unsafe` keyword in its source.
- Adapters that model a third-party crate's behaviour (`logos`, `rowan`, `regex`, `saphyr`,
  `ruzstd`, `url`, `indexmap`, the lexer helpers per language) stay `external_body` where they are:
  each is part of a proof's own structure, not a std contract to share, and an
  `assume_specification` is used for them only when it is strictly simpler and claims no more.

## Alternatives

- **Keep `forbid` and the wrappers.** The status quo: no change to any lint, a wrapper per crate.
  Rejected: the wrappers duplicate and drift, and each needs the reader to trust a call site.
- **`unsafe_code = "deny"` in `[workspace.lints]`.** The first form of this change. One edit, and
  every crate could hold a specification. Rejected: it gives up the compiler's refusal in every
  crate of the workspace (37 members) for the sake of one module, leaving a grep-level gate as
  the only guard against a stray `allow` anywhere, where `forbid` fails the build by itself. A
  crate that needed a specification of its own would have to be added to the list of copies, which
  is the right place to discuss it (proofs.md's rule: a specification lives in `std_specs.rs`).
- **A `#![allow(unsafe_code)]` in `std_specs.rs` without `cfg_attr`.** Rejected: a normal build
  would keep the module's `allow`, so that an `unsafe` written into the module by mistake would
  compile. With the `cfg_attr` a normal build holds `deny` there too.
- **Not tried:** passing a lint cap to the proof run (`--cap-lints`, `RUSTFLAGS`) instead of an
  attribute. It would hide every other lint of that build too, and would put the exception in the
  driver, where a review of the source does not see it.
