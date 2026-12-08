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
- **Set-up:** [#2588](https://github.com/opentidehq/opentide/issues/2588): the pinned Verus
  release (`xtask/verus.toml`), `cargo xtask verify`, CI's `verify` job, the shared ghost specs
  (the `opentide-spec` crate, below every other) and the first proof (`TokenSet`). What is proved and what it trusts:
  [`docs/internal/proofs.md`](../../../docs/internal/proofs.md).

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
   section 5. New code in scope that lands in a module already verified lands with its contract.
3. **It turned out out of scope:** say which rule fails, in one line in the PR body.

## 2. Writing a proof in place

Proofs live in the crate and module that own the code, so the proof is of what ships, not of a copy.
Ghost code (`spec` and `proof` functions, `requires`, `ensures`, `invariant`, `decreases`) is erased
from a normal build; `cargo build`, the wasm targets and the wheel are unchanged.

```rust
use vstd::prelude::*;

verus! {

/// A kind a set can hold: the bound is the type's invariant, not a panic.
pub struct TokenKind(u16);

impl TokenKind {
    #[verifier::type_invariant]
    spec fn fits(self) -> bool { self.0 < 512 }

    /// `None` for a kind no set holds: the caller decides, nothing panics.
    pub const fn new(kind: SyntaxKind) -> (r: Option<Self>)
        ensures (kind.0 < 512) == (r is Some), r is Some ==> r->Some_0@ == kind.0,
    { if kind.0 < 512 { Some(Self(kind.0)) } else { None } }
}

impl TokenSet {
    /// The kinds the set holds, one bit per kind in eight 64-bit words.
    pub closed spec fn view(self) -> ISet<u16> {
        ISet::new(|k: u16| k < 512 && bit(self.0[(k / 64) as int], (k % 64) as u64))
    }

    /// This set and `kind`: total, for every set and every `TokenKind`.
    pub const fn with(self, kind: TokenKind) -> (r: Self)
        ensures r@ == self@.insert(kind@),
    {
        proof { use_type_invariant(kind); }
        let mut words = self.0;
        words[(kind.0 / 64) as usize] |= 1 << (kind.0 % 64);
        // ... `lemma_set_bit`, a `by (bit_vector)` lemma, for each bit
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
  lemmas of `opentide_spec` (#2588, a crate of ghost code below every other, so a parser's proof
  uses it without depending on `opentide-core`) rather than one module's own; a lemma two crates
  need goes there.
- **Quoted strings:** a lexer's string scan is `opentide_parse::quote_end` under a `QuoteRule`
  (delimiter, backslash or libsinsp escape, stop bytes, bytes a backslash cannot take) through a
  `Skip` memo (#2910): equal to `quoted_ref`, the memo sound whatever it holds, its reads
  counted in the loop and `paid` with two per token byte (`Skip::decline`, `Skip::pass`,
  `quoted_body` over a slice for a bounded scan). Prove the language's own shape around it (triple quotes, a continuation);
  never write another copy of the scan or its memo lemma.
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

## 3. Running it

| Command | What |
|---------|------|
| `export PATH="$(scripts/verus-install.sh):$PATH"` | install the pinned release, as Verus's `INSTALL.md` says: its prebuilt zip (checked against the pinned SHA-256) and the Rust release it runs on, cached under `~/.cache/opentide-verus/` |
| `cargo xtask verify` | every crate `xtask/verus.toml` lists, in one `cargo verus focus` run, with each crate's proving time; `-p <crate>` for one or more (their verified dependencies are compiled, not proved again: name a changed dependency too), `--budget tests/bench/verus.toml` to hold the times to their budgets, `--check` for the pin alone |
| `cargo verus verify -p <crate> -- --expand-errors` | while writing a proof: which conjunct failed (run with `RUSTUP_TOOLCHAIN` set to the pin's `rust`) |
| `cargo build`, `cargo nextest run` | unchanged: ghost code is erased, the workspace's `rust-toolchain.toml` builds |

**Re-record the budgets after a wave of proof work lands** (#3224): each crate's budget in
`tests/bench/verus.toml` is the median of its times in the Proofs (Verus) job of the last ~12
`development` push runs (every push proves every crate; the job's last log lines list the times), so
a crate that grew is not failed by drift on a PR that never touched it. The limit stays
`factor * budget + slack_s`; check that the worst run seen is still well under it.

A crate with proofs depends on `vstd.workspace = true`, has `[package.metadata.verus] verify =
true`, and is listed in `xtask/verus.toml`: `cargo xtask verify` refuses the three out of step.
The first proof in a crate does all three.

Verus pins its own Rust release and Z3, separate from `rust-toolchain.toml`. A Verus upgrade is a
change of its own: a release whose `vstd` is on crates.io (the release that published it: Verus
refuses a `vstd` of a later commit), its SHA-256 and Rust release in the pin, the root
`Cargo.toml`'s `vstd`, `Cargo.lock`, then every proof re-run.

CI's `verify` job runs when a verified crate, a workspace crate below one, the pin or the command
changes, under `PR gate`, and on every push and the nightly.

### What Verus refuses, and the shape that passes

- **A panic it cannot rule out.** `assert!`, `unwrap` and an index it cannot bound are proof
  obligations, and the answer is not to keep the panic in a wrapper outside `verus!`: make the
  function total. Put the bound in a type with a `#[verifier::type_invariant]` whose constructor
  returns an `Option` (`TokenKind::new`), so the function that needs it takes the type and cannot
  fail (`TokenSet::with`). A value known at build time is checked in a `const { }` block
  (`token_set!`), where a failure stops the build and never a run.
- **A private field in a public contract.** State the contract on a `closed spec fn view(self)`
  and write `ensures r@ == ...`.
- **A type from another crate.** Declare it with `#[verifier::external_type_specification]`
  under `#[cfg(verus_keep_ghost)]` (a normal build would warn on the unused proxy), and list it in
  the trusted base.
- **An item outside `verus!`.** A constant or helper a contract names moves inside the block.
- **`Set::new`** builds a finite set and returns an `Option`; a predicate over a whole type is an
  `ISet`.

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
