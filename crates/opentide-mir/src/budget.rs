//! What an evaluation may cost (specs/mir.md, "In full"): "a search that can
//! grow past reason takes a budget, and says when it is spent".
//!
//! Nothing is proved about how much is left. A result never depends on it: with
//! too little there is no result, and [`Lacks::Budget`] says so.
//!
//! What values and rows cost by their size is in [`crate::size`].

use vstd::prelude::*;

use vstd::cell::invcell::InvCell;
use vstd::predicate::Predicate;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope as Sees;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;

#[cfg(verus_keep_ghost)]
use crate::family::is_here;
use crate::given::{Ended, Environment, Lacks};
use crate::scope::{Here, Scope};

/// The steps an evaluation may take when nobody says how many. A step is a
/// plan, a term, a test or 1 KB made: this many take some seconds.
#[verus_verify]
pub const DEFAULT_BUDGET: u64 = 20_000_000;

/// The bytes an evaluation may hold at one time, counted by the size of its
/// values and rows, their blocks included. It is what the nodes are known to
/// keep, not what the allocator gives out: a node may hold a copy more of what
/// it is making, and a list that grew may have room to spare.
#[verus_verify]
const MOST_HELD: u64 = 1 << 30;

/// The bytes that searches for regular expressions may remember at one time
/// beside those. They have room of their own, so that what one remembers never
/// takes away an answer: a search that finds none left goes on without.
#[verus_verify]
pub(crate) const MOST_REMEMBERED: u64 = 1 << 28;

/// How many plans, terms and tests may stand inside each other. That many fit in
/// the stack of a thread that Rust starts, which is 2 MiB. A value
/// nests no deeper either.
#[verus_verify]
pub const MOST_NESTED: usize = 200;

verus! {

/// Any number may be left.
pub(crate) struct Anything;

impl Predicate<u64> for Anything {
    open(crate) spec fn predicate(&self, v: u64) -> bool {
        true
    }
}

/// The steps that are left, and the bytes that are held and remembered. All that
/// is evaluated for one call shares it, in one thread: every term takes some of
/// each, so they are plain cells and not atomic numbers, which take longer than
/// a term.
pub(crate) struct Budget {
    left: InvCell<u64, Anything>,
    held: InvCell<u64, Anything>,
    stays: InvCell<u64, Anything>,
    remembered: InvCell<u64, Anything>,
}

impl Budget {
    /// This many steps.
    pub(crate) fn new(steps: u64) -> Budget {
        Budget {
            left: InvCell::new(steps, Ghost(Anything)),
            held: InvCell::new(0, Ghost(Anything)),
            stays: InvCell::new(0, Ghost(Anything)),
            remembered: InvCell::new(0, Ghost(Anything)),
        }
    }

    /// Takes some steps, if they are left.
    pub(crate) fn spend(&self, steps: u64) -> (r: Result<(), Ended>)
        ensures
            r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
    {
        let left = self.left.get();
        if left < steps {
            return Err(Ended::Lacks(Lacks::Budget));
        }
        self.left.set(left - steps);
        Ok(())
    }

    /// The bytes that are held.
    pub(crate) fn held(&self) -> u64 {
        self.held.get()
    }

    /// Holds this many bytes and no others: what was made since is gone.
    pub(crate) fn leave(&self, bytes: u64) -> (r: Result<(), Ended>)
        ensures
            r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
    {
        if bytes > MOST_HELD || self.stays.get() > MOST_HELD - bytes {
            return Err(Ended::Lacks(Lacks::Budget));
        }
        self.held.set(bytes);
        Ok(())
    }

    /// Holds this many bytes more, and takes the steps of making them.
    pub(crate) fn hold(&self, bytes: u64) -> (r: Result<(), Ended>)
        ensures
            r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
    {
        self.leave(self.held().saturating_add(bytes))?;
        self.spend(bytes / 1024)
    }

    /// Holds this many bytes until the evaluation ends. They are shared, so
    /// nobody can say when the last that has them is gone.
    pub(crate) fn hold_to_the_end(&self, bytes: u64) -> (r: Result<(), Ended>)
        ensures
            r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget),
    {
        let all = self.stays.get().saturating_add(bytes);
        self.stays.set(all);
        self.leave(self.held())
    }

    /// Takes room for this many bytes more of what a search remembers, and says
    /// whether there was. It takes no steps.
    pub(crate) fn remember(&self, bytes: u64) -> bool {
        let all = self.remembered.get().saturating_add(bytes);
        if all > MOST_REMEMBERED {
            return false;
        }
        self.remembered.set(all);
        true
    }

    /// Gives back the room of this many bytes that a search remembered.
    pub(crate) fn forget(&self, bytes: u64) {
        let all = self.remembered.get().saturating_sub(bytes);
        self.remembered.set(all);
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
