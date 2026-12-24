//! The fuel guard: a grammar loop that never consumes ends.
//!
//! [`Parser`](crate::Parser) keeps a [`Fuel`] in a `Cell` and calls
//! [`Fuel::look`] at each look-up and [`Fuel::progress`] when it consumes a
//! token. The proof is over any sequence of those calls (`trace`): with `t`
//! tokens left and a refill of `full`, at most `(t + 1) × full` look-ups
//! succeed (`lemma_fuel_bound`), and once one fails every later one fails
//! (`lemma_stalled_stays`), so the parser reports end of input from then on.

use std::cell::Cell;
use vstd::prelude::*;

/// The fuel guard's state: look-ups left before the parser stops, what
/// progress refills, and whether it has stopped. Stopped is for good: it is
/// empty, and progress no longer refills it.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub(crate) struct Fuel {
    left: u32,
    full: u32,
    stalled: bool,
}

#[verus_verify]
impl Fuel {
    /// A full guard of `full` look-ups.
    #[verus_spec(r => ensures r.left() == full, r.full() == full, !r.is_stalled())]
    pub(crate) fn new(full: u32) -> Self {
        Self {
            left: full,
            full,
            stalled: false,
        }
    }

    /// One look-up: `true` and one unit burnt, or none left and stopped
    /// (from then on every look-up is `false`).
    #[verus_spec(r => ensures r == spec_look(self))]
    pub(crate) fn look(self) -> (Self, bool) {
        proof! {
            use_type_invariant(self);
        }
        if self.left == 0 {
            (
                Self {
                    stalled: true,
                    ..self
                },
                false,
            )
        } else {
            (
                Self {
                    left: self.left - 1,
                    ..self
                },
                true,
            )
        }
    }

    /// A token consumed: refilled, unless stopped.
    #[verus_spec(r => ensures r == spec_progress(self))]
    pub(crate) fn progress(self) -> Self {
        proof! {
            use_type_invariant(self);
        }
        if self.stalled {
            self
        } else {
            Self {
                left: self.full,
                ..self
            }
        }
    }

    /// Whether the guard has fired.
    #[verus_spec(r => ensures r == self.is_stalled())]
    pub(crate) fn stalled(self) -> bool {
        self.stalled
    }
}

/// The [`Fuel`] a parser burns: its look-ups take `&self`, so it sits in a
/// `Cell`, which the proofs cannot see into. They know one fact of it,
/// `stalls`: whether this parse ever runs out, now or later. Trusted: a
/// look-up fails only in a parse that does, and [`Tank::end`], which takes the
/// tank so that nothing burns after it, says which it was
/// (docs/internal/proofs.md).
#[verus_verify(external_body)]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub(crate) struct Tank(Cell<Fuel>);

#[verus_verify]
impl Tank {
    /// A full tank of `full` look-ups.
    #[verus_verify(external_body)]
    pub(crate) fn new(full: u32) -> Self {
        Self(Cell::new(Fuel::new(full)))
    }

    /// One look-up's fuel ([`Fuel::look`]): `false` once it has run out, and
    /// on every look-up after. `reported`: whether [`Tank::stalled`] has said
    /// so already.
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        with
            Ghost(reported): Ghost<bool>
        requires
            reported ==> self.stalls(),
        ensures
            !r ==> self.stalls(),
            reported ==> !r,
    )]
    pub(crate) fn look(&self) -> bool {
        let (fuel, found) = self.0.get().look();
        self.0.set(fuel);
        found
    }

    /// A token consumed ([`Fuel::progress`]).
    #[inline]
    #[verus_verify(external_body)]
    pub(crate) fn progress(&self) {
        self.0.set(self.0.get().progress());
    }

    /// Whether it has run out so far.
    #[inline]
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r ==> self.stalls())]
    pub(crate) fn stalled(&self) -> bool {
        self.0.get().stalled()
    }

    /// Whether it ran out, once the parse is over.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == self.stalls())]
    pub(crate) fn end(self) -> bool {
        self.stalled()
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// What a parser does with its fuel: a look-up, or a token consumed.
#[cfg_attr(not(verus_keep_ghost), expect(dead_code, reason = "ghost: only the proofs read it"))]
pub(crate) ghost enum FuelUse {
    /// [`Fuel::look`].
    Look,
    /// [`Fuel::progress`], when a token is left to consume.
    Progress,
}

/// A fuel state, the tokens left, and the look-ups that succeeded.
#[cfg_attr(not(verus_keep_ghost), expect(dead_code, reason = "ghost: only the proofs read it"))]
pub(crate) ghost struct Burn {
    /// The fuel.
    pub(crate) fuel: Fuel,
    /// Tokens still to consume.
    pub(crate) tokens: nat,
    /// Look-ups that found fuel.
    pub(crate) looks: nat,
}

impl Tank {
    /// Whether the parse that burns this tank runs out of fuel, at any time.
    pub(crate) uninterp spec fn stalls(&self) -> bool;
}

impl Fuel {
    /// Look-ups left.
    pub(crate) closed spec fn left(self) -> nat {
        self.left as nat
    }

    /// What progress refills.
    pub(crate) closed spec fn full(self) -> nat {
        self.full as nat
    }

    /// Whether the guard has fired.
    pub(crate) closed spec fn is_stalled(self) -> bool {
        self.stalled
    }

    /// Stopped means empty, and never more than a refill is left.
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        sound(self)
    }
}

/// Stopped means empty, and never more than a refill is left: every `Fuel`
/// (its type invariant).
pub(crate) open spec fn sound(f: Fuel) -> bool {
    &&& f.is_stalled() ==> f.left() == 0
    &&& f.left() <= f.full()
}

/// [`Fuel::look`]: a unit burnt, or none left and stopped.
pub(crate) closed spec fn spec_look(f: Fuel) -> (Fuel, bool) {
    if f.left == 0 {
        (Fuel { left: f.left, full: f.full, stalled: true }, false)
    } else {
        (Fuel { left: (f.left - 1) as u32, full: f.full, stalled: f.stalled }, true)
    }
}

/// [`Fuel::progress`]: refilled, unless stopped.
pub(crate) closed spec fn spec_progress(f: Fuel) -> Fuel {
    if f.stalled {
        f
    } else {
        Fuel { left: f.full, full: f.full, stalled: f.stalled }
    }
}

/// One use: a look-up counts when it finds fuel; progress is a token
/// consumed, when one is left and the guard has not fired (the parser
/// consumes nothing at end of input or once stopped).
pub(crate) open spec fn burn(b: Burn, u: FuelUse) -> Burn {
    match u {
        FuelUse::Look => {
            let (fuel, found) = spec_look(b.fuel);
            Burn {
                fuel,
                looks: if found {
                    b.looks + 1
                } else {
                    b.looks
                },
                ..b
            }
        },
        FuelUse::Progress => if b.tokens == 0 || b.fuel.is_stalled() {
            b
        } else {
            Burn { fuel: spec_progress(b.fuel), tokens: (b.tokens - 1) as nat, ..b }
        },
    }
}

/// The guard after `uses`, from `fuel` with `tokens` left.
pub(crate) open spec fn trace(fuel: Fuel, tokens: nat, uses: Seq<FuelUse>) -> Burn
    decreases uses.len(),
{
    if uses.len() == 0 {
        Burn { fuel, tokens, looks: 0 }
    } else {
        burn(trace(fuel, tokens, uses.drop_last()), uses.last())
    }
}

/// What the guard can still spend: a refill per token left, and what is
/// left now.
pub(crate) open spec fn potential(fuel: Fuel, tokens: nat) -> nat {
    tokens * fuel.full() + fuel.left()
}

/// The states a trace goes through keep the type invariant, and its refill.
proof fn lemma_trace_wf(fuel: Fuel, tokens: nat, uses: Seq<FuelUse>)
    requires
        sound(fuel),
    ensures
        sound(trace(fuel, tokens, uses).fuel),
        trace(fuel, tokens, uses).fuel.full() == fuel.full(),
    decreases uses.len(),
{
    if uses.len() > 0 {
        lemma_trace_wf(fuel, tokens, uses.drop_last());
    }
}

/// Every look-up that succeeds burns a unit of the potential, and progress
/// never adds any: from `tokens` left and at most a refill in the tank, at
/// most `(tokens + 1) × full` look-ups succeed, whatever the uses.
pub(crate) proof fn lemma_fuel_bound(fuel: Fuel, tokens: nat, uses: Seq<FuelUse>)
    requires
        sound(fuel),
    ensures
        trace(fuel, tokens, uses).looks + potential(
            trace(fuel, tokens, uses).fuel,
            trace(fuel, tokens, uses).tokens,
        ) <= potential(fuel, tokens),
        trace(fuel, tokens, uses).looks <= (tokens + 1) * fuel.full(),
    decreases uses.len(),
{
    if uses.len() > 0 {
        let before = uses.drop_last();
        lemma_fuel_bound(fuel, tokens, before);
        lemma_trace_wf(fuel, tokens, before);
        let b = trace(fuel, tokens, before);
        let full = b.fuel.full();
        if uses.last() == FuelUse::Progress && b.tokens > 0 && !b.fuel.is_stalled() {
            let t = b.tokens;
            assert((t - 1) * full + full == t * full) by (nonlinear_arith);
        }
    }
    assert(tokens * fuel.full() + fuel.left() <= (tokens + 1) * fuel.full()) by (nonlinear_arith)
        requires
            fuel.left() <= fuel.full(),
    ;
}

/// Once the guard fires it stays fired, and no look-up succeeds again.
pub(crate) proof fn lemma_stalled_stays(fuel: Fuel, tokens: nat, uses: Seq<FuelUse>)
    requires
        sound(fuel),
        fuel.is_stalled(),
    ensures
        trace(fuel, tokens, uses).fuel.is_stalled(),
        trace(fuel, tokens, uses).looks == 0,
    decreases uses.len(),
{
    if uses.len() > 0 {
        lemma_stalled_stays(fuel, tokens, uses.drop_last());
        lemma_trace_wf(fuel, tokens, uses.drop_last());
    }
}

} // verus!
