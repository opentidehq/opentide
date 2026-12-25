//! Verus: proved in #4597
//!
//! The clock of a run: how many loads have begun, whatever the tenant. A
//! [`Moment`] is a point of it, a [`Begun`] says which load a listing is, and
//! a load counted later than a moment began after it
//! (`theorem_begun_after`). A normal build erases the specs and proofs.

use vstd::prelude::*;

use super::lock::{Guarded, History, Seen};
#[cfg(verus_keep_ghost)]
use super::lock::{Locked, was};

/// A point of the run, in loads begun before it ([`Listings::now`](super::Listings::now)).
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Moment(u64);

#[verus_verify]
impl Moment {
    /// Before every load of the run: any listing is begun after it.
    #[verus_spec(r => ensures r.count() == 0)]
    pub(super) fn start() -> Self {
        Self(0)
    }
}

/// Which load of the run a listing is ([`Loads::begin`]). Only a load that
/// begins makes one, so no other number passes for it.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Begun(u64);

#[verus_verify]
impl Begun {
    /// Whether this load is counted later than *moment*, so began after it.
    #[verus_spec(r => ensures r == (self.count() > moment.count()))]
    pub(super) fn after(self, moment: Moment) -> bool {
        self.0 > moment.0
    }

    /// Whether *other* is this load.
    #[verus_spec(r => ensures r == (self == other))]
    pub(super) fn is(self, other: Begun) -> bool {
        self.0 == other.0
    }
}

/// How many loads have begun in the run, whatever the tenant: the clock of
/// its moments.
#[verus_verify]
pub(super) struct Loads {
    begun: u64,
    /// What the run did, in order.
    #[cfg(verus_keep_ghost_body)]
    log: Ghost<Seq<Step>>,
}

#[verus_verify]
impl Loads {
    /// No load yet.
    #[verus_spec(r => ensures r.wf(), r.log() == Seq::<Step>::empty())]
    pub(super) fn new() -> Self {
        proof_with! { log: Ghost(Seq::empty()) }
        Self { begun: 0 }
    }

    /// This moment, after every load begun so far.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push(Step::Moment),
            r.count() == count(final(self).log()),
    )]
    pub(super) fn now(&mut self) -> Moment {
        proof! {
            assert(self.log@.push(Step::Moment).drop_last() =~= self.log@);
            self.log = Ghost(self.log@.push(Step::Moment));
        }
        Moment(self.begun)
    }

    /// One more load begins: its count, this one included. A count that no
    /// longer fits stays at the maximum, after which no kept listing is begun
    /// after a moment, and every one is read again.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).log() == old(self).log().push(Step::Load),
            r.count() == count(final(self).log()),
            r.count() > 0,
    )]
    pub(super) fn begin(&mut self) -> Begun {
        proof! {
            assert(self.log@.push(Step::Load).drop_last() =~= self.log@);
            self.log = Ghost(self.log@.push(Step::Load));
        }
        self.begun = self.begun.saturating_add(1);
        Begun(self.begun)
    }
}

#[verus_verify]
impl Guarded for Loads {}

/// The clock of the run, and a time it is known to have passed: what a step on
/// another state reads it with.
pub(super) type Since<'c> = Seen<'c, Loads>;

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// One thing a run does that its clock sees.
#[cfg(verus_keep_ghost)]
pub(super) ghost enum Step {
    /// A moment is taken ([`Listings::now`]).
    Moment,
    /// A load of a tenant begins.
    Load,
}

/// How many loads `log` begins.
pub(super) open(super) spec fn loads(log: Seq<Step>) -> nat
    decreases log.len(),
{
    if log.len() == 0 {
        0
    } else {
        loads(log.drop_last()) + if log.last() is Load {
            1nat
        } else {
            0nat
        }
    }
}

/// `loads`, as far as a `u64` counts.
pub(super) open(super) spec fn count(log: Seq<Step>) -> u64 {
    if loads(log) <= u64::MAX {
        loads(log) as u64
    } else {
        u64::MAX
    }
}

impl Loads {
    /// What the run did, in order.
    pub(super) closed spec fn log(self) -> Seq<Step> {
        self.log@
    }
}

impl Moment {
    /// The loads begun before it.
    pub closed spec fn count(self) -> u64 {
        self.0
    }
}

impl Begun {
    /// How many loads had begun, this one included.
    pub closed spec fn count(self) -> u64 {
        self.0
    }
}

impl History for Loads {
    /// The count is the run's loads.
    closed spec fn wf(self) -> bool {
        self.begun == count(self.log@)
    }

    open(super) spec fn grew(self, later: Self) -> bool {
        self.log().is_prefix_of(later.log())
    }

    open spec fn still(self, later: Self) -> bool {
        true
    }

    proof fn over_time(a: Self, b: Self, c: Self) {
        if a.grew(b) && b.grew(c) {
            assert forall|i: int| 0 <= i < a.log().len() implies a.log()[i] == c.log()[i] by {
                assert(a.log()[i] == b.log()[i]);
            }
        }
    }
}

/// A longer log begins at least as many loads.
proof fn lemma_loads_grow(log: Seq<Step>, i: int, j: int)
    requires
        0 <= i <= j <= log.len(),
    ensures
        loads(log.take(i)) <= loads(log.take(j)),
    decreases j - i,
{
    if i < j {
        assert(log.take(j).drop_last() =~= log.take(j - 1));
        lemma_loads_grow(log, i, j - 1);
    }
}

/// Over any run: a load is counted later than a moment only when it began
/// after it, and always then while the count fits a `u64`. So a listing
/// served as begun after a not-found answer was never read before it.
proof fn theorem_begun_after(log: Seq<Step>, moment: int, load: int)
    requires
        0 <= moment < log.len(),
        0 <= load < log.len(),
        log[moment] is Moment,
        log[load] is Load,
    ensures
        count(log.take(load + 1)) > count(log.take(moment + 1)) ==> load > moment,
        load > moment && loads(log) <= u64::MAX ==> count(log.take(load + 1)) > count(
            log.take(moment + 1),
        ),
{
    assert(log.take(load + 1).drop_last() =~= log.take(load));
    if load < moment {
        lemma_loads_grow(log, load + 1, moment + 1);
    } else {
        lemma_loads_grow(log, moment + 1, load);
        lemma_loads_grow(log, load + 1, log.len() as int);
        assert(log.take(log.len() as int) =~= log);
    }
}

/// A load begun after a state of the clock is counted later than any moment
/// counted there, until a `u64` has no more numbers.
pub(super) proof fn lemma_later(past: Loads, now: Loads)
    requires
        past.grew(now),
        now.log().len() > past.log().len(),
        now.log().last() is Load,
    ensures
        count(now.log()) > count(past.log()) || count(now.log()) == u64::MAX,
{
    let log = now.log();
    let n = past.log().len() as int;
    assert(log.take(n) =~= past.log());
    assert(log.take(log.len() - 1) =~= log.drop_last());
    lemma_loads_grow(log, n, log.len() - 1);
}

} // verus!
