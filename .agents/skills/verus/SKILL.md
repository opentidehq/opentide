---
name: verus
description: Formal verification of opentide's Rust with Verus - which functions are in scope (the five rules every reviewer applies), how a proof is written in place next to the code it proves (spec, proof and exec functions, requires/ensures, loop invariants, bit_vector and nonlinear_arith, assume_specification at the edges), how cargo xtask verify and the CI job run it, the trusted base, and what a review checks in a verified module. Use when writing or reviewing any Rust change that computes an offset, span, bound, count, ordering, routing decision or round trip, when touching a verified module, or when taking a proof issue from the Verus epic (#2587).
license: EUPL-1.2
metadata:
  author: opentidehq
---

# Verus: proofs next to the code

[Verus](https://github.com/verus-lang/verus) proves that Rust code meets a contract for **every**
input, not the inputs a test happened to try. opentide uses it for the code under its foundation:
where a wrong answer looks right (a span, an id, a payload, an exit code), and where an input a user,
tenant or network controls could make it panic, overflow or never end.

- **Epic:** [#2587](https://github.com/opentidehq/opentide/issues/2587). Each proof is a sub-issue
  with its contract, its sketch and its wave; the bugs found while writing the contracts are
  sub-issues too.
- **Set-up:** [#2588](https://github.com/opentidehq/opentide/issues/2588): the pinned Verus,
  `cargo xtask verify`, the CI job and the first proof (`TokenSet`). **Until it merges, no module is
  verified yet**: the scope check below still applies to every change, and an in-scope function gets
  its proof issue (and its property as a unit or property test) instead of a proof.

## 1. Is it in scope? Five rules, all of them

A function, or a small group of them, earns a proof only when it passes **all five**. This is the
question [`review-checklist`](../review-checklist/SKILL.md) asks of every Rust change.

| # | Rule | Passes | Fails |
|---|------|--------|-------|
| 1 | **An exact spec** exists that does not restate the code | a round trip (`parse(display(v)) == v`), a bound (`end <= len`, work `<= c·n`), an ordering, a partition, equality with a plain reference function, "no panic or overflow on any input" | "returns a good suggestion", "what the vendor accepts" |
| 2 | **Failure is costly and quiet** | a wrong span, id, payload, exit code or tenant call that looks right; a secret in a log; a check silently skipped; a panic, overflow or unbounded loop on user, tenant or network input; corrupt saved state | wording, colouring, completion order, a message a human reads |
| 3 | **The input space is beyond tests** | arbitrary text, tenant responses, configuration combinations, arithmetic at its edges | a finite table already tested row by row |
| 4 | **Within Verus's reach** | plain Rust over integers, slices, `Vec`, `str`/bytes, enums and structs; outside crates only at the edge | the logic *is* `url`, `regex`, `serde`, `rowan`'s cursors, tokio, threads or async |
| 5 | **A stable spec** | the contract will not move when a vendor changes its product | it mirrors a vendor's grammar, typing or parser quirks |

Typical shapes that pass: offset and position conversion, splices and edits, span maps, escaping and
quoting round trips, saturating duration and window arithmetic, id canonicalisation, bit sets,
memoised scanners (memo soundness plus a linear work bound), walks over links or folders (termination
and a visit bound), pagers (a bound fixed up front, no item lost or doubled), redaction (every byte of
every secret occurrence masked), deploy routing (every selected item routed or reported).

Typical shapes that do not: a grammar production, a vendor's validation rule, a heuristic, rendering,
I/O orchestration, a serde derive. They stay held by unit tests, corpora, vendor oracles, fuzzing and
snapshots.

**When a change touches an in-scope function**, the pull request does one of:

1. **It is in a verified module:** the proof still passes (`cargo xtask verify`), and a spec it
   changes is reviewed as an API change (a wrong spec proves the wrong thing).
2. **It is not verified yet:** link its proof issue under #2587, or open one with the template in
   section 5. Once #2588 has merged, new code in scope lands with its contract when the module
   around it is already verified.
3. **It turned out out of scope:** say which rule fails, in one line in the PR body.

## 2. Writing a proof in place

Proofs live in the crate and module that own the code, so the proof is of what ships, not of a copy.
Ghost code (`spec` and `proof` functions, `requires`, `ensures`, `invariant`, `decreases`) is erased
from a normal build; `cargo build`, the wasm targets and the wheel are unchanged.

```rust
use vstd::prelude::*;

verus! {

/// The kinds `s` holds: `TokenSet`'s view, one bit per kind in eight 64-bit words.
pub open spec fn view(s: TokenSet) -> Set<u16> {
    Set::new(|k: u16| k < TokenSet::CAPACITY && (s.0[(k / 64) as int] >> (k % 64)) & 1 == 1)
}

impl TokenSet {
    /// This set and `kind`.
    pub const fn with(self, kind: SyntaxKind) -> (r: Self)
        requires kind.0 < Self::CAPACITY,
        ensures view(r) == view(self).insert(kind.0),
    {
        let mut words = self.0;
        words[(kind.0 / 64) as usize] |= 1 << (kind.0 % 64);
        proof { lemma_set_bit(self.0, words, kind.0); } // a `by (bit_vector)` lemma
        Self(words)
    }
}

} // verus!
```

- **State the spec first, as a plain `spec fn`** that a reviewer can read without the code: the
  reference scan, the recursive match, the left fold. Then prove the fast code equal to it.
- **Loops carry their invariant**, and every loop and recursion that could run long carries a
  `decreases`: that is the termination proof most of the found bugs lacked.
- **Arithmetic:** Verus checks overflow on every `+`, `*`, `-` and cast in exec code, so a proof is
  where `saturating_*` and `checked_*` earn their keep. Bit tricks go `by (bit_vector)`, products
  `by (nonlinear_arith)`.
- **Strings:** reason over `s@` (a `Seq<char>`) or the bytes, with the char-boundary and UTF-16
  lemmas in the shared spec crate (#2588) rather than one module's own.
- **Outside crates at the edge:** an `assume_specification` states what the code relies on from
  `rowan`, `regex`, `url` or the standard library (`str::find`, `from_str_radix`), and nothing more.
  Write it to the true behaviour: `u8::from_str_radix` accepts a leading `+`, which is exactly what
  made `/\x+F/` pass (#2592). Prefer a small exec function of your own with a full proof over a
  trusted wrapper.
- **No `admit()`, no `assume(...)`, no `#[verifier::external_body]`** in a merged proof, except
  where `docs/internal/proofs.md` lists it with its reason (the trusted base).
- **Keep the tests.** The unit and property tests stay: they cross-check the spec, which a proof
  cannot do for itself.
- **Fix the bug before the proof.** A contract that fails on today's code is a bug: file it, fix it
  with a regression test that fails without the fix ([`review-checklist`](../review-checklist/SKILL.md)),
  then prove. Fifteen of the epic's sub-issues were found this way.

## 3. Running it (lands with #2588)

| Command | What |
|---------|------|
| `cargo xtask verify` | every crate with verified modules (the list is in `xtask`) |
| `cargo xtask verify -p <crate>` | one crate |
| `cargo build`, `cargo nextest run` | unchanged: ghost code is erased, the pinned `rust-toolchain.toml` builds |

Verus pins its own Rust release and Z3 version, separate from `rust-toolchain.toml`; `xtask` reads the
pin from one place, and the CI job caches the Verus build keyed on it (#2588). A Verus upgrade is a
change of its own: bump the pin, re-run every proof, fix what the new `vstd` renamed.

CI's `verify` job runs when a verified module, a spec or the pin changes, under `PR gate`; the nightly
runs it over everything.

## 4. Reviewing a verified module

- [ ] `cargo xtask verify` is green for the crate, in CI.
- [ ] Every `requires` is met by every caller in plain code too: a precondition the callers do not
      establish moves the bug, it does not remove it.
- [ ] The spec says what the issue says, in terms a reviewer can check without the code. A spec that
      restates the implementation proves nothing.
- [ ] No new `admit`, `assume`, `external_body` or `assume_specification` outside the trusted list.
- [ ] A loosened `ensures` or a strengthened `requires` is called out in the PR body: it is an API change.
- [ ] Lints still hold on what `verus!` expands to (`forbid(unsafe_code)`, `clippy::pedantic`,
      `missing_docs`).

## 5. A proof issue

Title `Verus: prove <what> (<crate>)`, labels `rust`, `area:verification`, `type:feat`, a sub-issue of
#2587. Sections: **Where** (files and functions), **Prove** (each property one checkable line),
**Why** (what breaks, for whom, with the issue that shipped it if any), **Done when**, and a
**Sketch** of the key `ensures`. The epic's sub-issues are the precedent.

## Related

- [`review-checklist`](../review-checklist/SKILL.md): the scope question on every Rust change
- [`rust`](../rust/SKILL.md), [`rust-engine`](../rust-engine/SKILL.md): the workspace loop and the engine's rules
- [`docs/internal/test-strength.md`](../../../docs/internal/test-strength.md): mutation testing; in a
  proved module a surviving mutant either breaks a proof or is provably equivalent
