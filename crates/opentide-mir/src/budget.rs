//! What an evaluation may cost (specs/mir.md, "In full"): "a search that can
//! grow past reason takes a budget, and says when it is spent".
//!
//! Nothing is proved about how much is left. A result never depends on it: with
//! too little there is no result, and [`Lacks::Budget`] says so.
//!
//! What values and rows cost by their size is in [`crate::size`].

use vstd::prelude::*;

use vstd::atomic_ghost::*;
use vstd::atomic_with_ghost;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope as Sees;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;

#[cfg(verus_keep_ghost)]
use crate::family::is_here;
use crate::given::{Ended, Environment, Lacks};
use crate::scope::{Here, Scope};

/// The steps an evaluation may take when nobody says how many. A step is a
/// plan, a term, a test or 64 bytes made: this many take some seconds, and less
/// than 3 GB where it was measured (#5065).
#[verus_verify]
pub const DEFAULT_BUDGET: u64 = 20_000_000;

/// How many plans, terms and tests may stand inside each other. That many fit in
/// the stack of a thread that Rust starts, which is 2 MiB. A value
/// nests no deeper either.
#[verus_verify]
pub const MOST_NESTED: usize = 200;

verus! {

/// Any number may be left.
pub(crate) struct Anything;

impl AtomicInvariantPredicate<(), u64, ()> for Anything {
    open(crate) spec fn atomic_inv(k: (), v: u64, g: ()) -> bool {
        true
    }
}

/// The steps that are left. All that is evaluated for one call shares it.
pub(crate) struct Budget {
    left: AtomicU64<(), (), Anything>,
}

impl Budget {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        self.left.well_formed()
    }

    /// This many steps.
    pub(crate) fn new(steps: u64) -> Budget {
        Budget { left: AtomicU64::new(Ghost(()), steps, Tracked(())) }
    }

    /// Takes some steps, if they are left.
    pub(crate) fn spend(&self, steps: u64) -> (r: Result<(), Ended>)
        ensures
            r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
    {
        proof {
            use_type_invariant(self);
        }
        let left = self.left.load();
        if left < steps {
            return Err(Ended::Lacks(Lacks::Budget));
        }
        atomic_with_ghost!(&self.left => store(left - steps); ghost _g => {});
        Ok(())
    }

    /// Takes the steps of making this many rows, which take memory too.
    pub(crate) fn make(&self, rows: usize) -> (r: Result<(), Ended>)
        ensures
            r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
    {
        if rows as u64 > u64::MAX / 8 {
            return Err(Ended::Lacks(Lacks::Budget));
        }
        self.spend(rows as u64 * 8)
    }

    /// Takes the steps of comparing the keys or the places of this many rows,
    /// which are less than those of a term.
    pub(crate) fn compare(&self, rows: usize) -> (r: Result<(), Ended>)
        ensures
            r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
    {
        self.spend(rows as u64 / 16 + 1)
    }
}

} // verus!

/// The steps an evaluation in this environment may take.
#[verus_spec]
pub(crate) fn of(env: &Environment) -> Budget {
    Budget::new(match env.budget {
        Some(steps) => steps,
        None => DEFAULT_BUDGET,
    })
}

/// The same scope, one plan, term or test further in. It costs a step.
#[verus_spec(r =>
    ensures
        match r {
            Ok(on) => forall|f: World, s: Sees| #[trigger] is_here(*w, on, f, s) == is_here(*w, at, f, s),
            Err(why) => why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
        },
)]
pub(crate) fn deeper<'a>(w: &Here<'_>, at: Scope<'a>) -> Result<Scope<'a>, Ended> {
    if at.deep >= MOST_NESTED {
        return Err(Ended::Lacks(Lacks::Depth));
    }
    w.budget.spend(1)?;
    Ok(Scope {
        deep: at.deep + 1,
        ..at
    })
}
