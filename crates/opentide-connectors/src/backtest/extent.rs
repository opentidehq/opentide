//! How much of what was asked a backtest's answer holds: all of it, or a lower
//! bound of it.
//!
//! A backtest reads a span in chunks, a chunk in pages and a rule's sources one
//! by one. Its count is complete only when each of those parts was read, and
//! each was itself complete. [`Extent`] is what one part says of itself, and
//! [`Parts`] is the one place they are joined: it knows how many parts are still
//! to be read, so a read that stops early is `truncated` without its caller
//! saying so (#4805).
//!
//! Proved with Verus: [`Parts::extent`] is whole exactly when no part is left
//! and every part read was whole, and it is partial exactly when a part was. A
//! normal build erases the specs and proofs.

use vstd::prelude::*;

/// What an answer says of itself: whole, or a lower bound and why. Neither
/// reason is ever dropped by a join.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Extent {
    partial: bool,
    truncated: bool,
}

#[verus_verify]
impl Extent {
    /// Everything asked for was read.
    #[verus_spec(r => ensures r.is_whole())]
    pub const fn whole() -> Self {
        Self {
            partial: false,
            truncated: false,
        }
    }

    /// A limit cut the answer (`lower_bound: truncated`).
    #[verus_spec(r => ensures r.is_truncated(), !r.is_partial())]
    pub const fn cut() -> Self {
        Self {
            partial: false,
            truncated: true,
        }
    }

    /// An answer the platform called `partial`, or a limit `truncated`.
    #[verus_spec(r => ensures r.is_partial() == partial, r.is_truncated() == truncated)]
    pub const fn of(partial: bool, truncated: bool) -> Self {
        Self { partial, truncated }
    }

    /// Whether the platform answered with a partial result.
    #[verus_spec(r => ensures r == self.is_partial())]
    pub const fn partial(self) -> bool {
        self.partial
    }

    /// Whether a limit cut the answer.
    #[verus_spec(r => ensures r == self.is_truncated())]
    pub const fn truncated(self) -> bool {
        self.truncated
    }

    /// Whether the count of the answer is a lower bound, for either reason.
    #[verus_spec(r => ensures r == !self.is_whole())]
    pub const fn lower_bound(self) -> bool {
        self.partial || self.truncated
    }

    /// The extent of two answers taken together: each reason either gives.
    #[verus_spec(r =>
        ensures
            r.is_partial() == (self.is_partial() || other.is_partial()),
            r.is_truncated() == (self.is_truncated() || other.is_truncated()),
            r.is_whole() == (self.is_whole() && other.is_whole()),
    )]
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        Self {
            partial: self.partial || other.partial,
            truncated: self.truncated || other.truncated,
        }
    }
}

/// The parts of one read: the extents of those read, joined, and how many are
/// left to read.
#[verus_verify]
pub struct Parts {
    joined: Extent,
    left: usize,
    /// The extent of each part read, in order.
    #[cfg(verus_keep_ghost_body)]
    read: Ghost<Seq<Extent>>,
}

#[verus_verify]
impl Parts {
    /// `parts` parts to read, none read yet.
    #[verus_spec(r => ensures r.read() == Seq::<Extent>::empty(), r.left() == parts)]
    pub const fn new(parts: usize) -> Self {
        proof_with! { read: Ghost(Seq::empty()) }
        Self {
            joined: Extent::whole(),
            left: parts,
        }
    }

    /// A part read, of `extent`.
    #[verus_spec(
        ensures
            final(self).read() == old(self).read().push(extent),
            final(self).left() == if old(self).left() == 0 {
                0
            } else {
                old(self).left() - 1
            },
    )]
    pub fn add(&mut self, extent: Extent) {
        proof! {
            use_type_invariant(&*self);
        }
        self.join(extent, self.left.saturating_sub(1));
    }

    /// A page read, of `extent`. The part it is of is read to its end only by
    /// the page that names no `next`: until then it stays among those left.
    #[verus_spec(
        ensures
            final(self).read() == old(self).read().push(extent),
            final(self).left() == if next || old(self).left() == 0 {
                old(self).left() as int
            } else {
                old(self).left() - 1
            },
    )]
    pub fn page(&mut self, extent: Extent, next: bool) {
        proof! {
            use_type_invariant(&*self);
        }
        let left = if next {
            self.left
        } else {
            self.left.saturating_sub(1)
        };
        self.join(extent, left);
    }

    /// A part is read as its two halves instead: both are left to read. It
    /// answers `false`, and changes nothing, when they cannot be counted.
    #[must_use]
    #[verus_spec(r =>
        ensures
            final(self).read() == old(self).read(),
            r == (0 < old(self).left() < usize::MAX),
            final(self).left() == if r {
                old(self).left() + 1
            } else {
                old(self).left()
            },
    )]
    pub fn halve(&mut self) -> bool {
        proof! {
            use_type_invariant(&*self);
        }
        if self.left == 0 || self.left == usize::MAX {
            return false;
        }
        proof_decl! { let ghost read = self.read@; }
        proof_with! { read: Ghost(read) }
        let halved = Self {
            joined: self.joined,
            left: self.left + 1,
        };
        *self = halved;
        true
    }

    /// The extent of the whole read so far. It is whole exactly when every
    /// part was read and was whole; a part left is a cut.
    #[verus_spec(r =>
        ensures
            r.is_whole() == (self.left() == 0 && all_whole(self.read())),
            r.is_partial() == any_partial(self.read()),
            r.is_truncated() == (self.left() > 0 || any_truncated(self.read())),
    )]
    pub fn extent(&self) -> Extent {
        proof! {
            use_type_invariant(self);
            lemma_whole_is_neither(self.read@);
        }
        self.joined.and(Extent::of(false, self.left > 0))
    }

    #[verus_spec(
        ensures
            final(self).read() == old(self).read().push(extent),
            final(self).left() == left,
    )]
    fn join(&mut self, extent: Extent, left: usize) {
        proof! {
            use_type_invariant(&*self);
            lemma_push(self.read@, extent);
        }
        proof_decl! { let ghost read = self.read@.push(extent); }
        // One assignment: the counts move together.
        proof_with! { read: Ghost(read) }
        let joined = Self {
            joined: self.joined.and(extent),
            left,
        };
        *self = joined;
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl Extent {
    /// Whether the platform called the answer partial.
    pub closed spec fn is_partial(self) -> bool {
        self.partial
    }

    /// Whether a limit cut the answer.
    pub closed spec fn is_truncated(self) -> bool {
        self.truncated
    }

    /// Whether the answer is all that was asked for.
    pub open spec fn is_whole(self) -> bool {
        !self.is_partial() && !self.is_truncated()
    }
}

/// Every part is whole.
pub open spec fn all_whole(parts: Seq<Extent>) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).is_whole()
}

/// A part is partial.
pub open spec fn any_partial(parts: Seq<Extent>) -> bool {
    exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).is_partial()
}

/// A part is truncated.
pub open spec fn any_truncated(parts: Seq<Extent>) -> bool {
    exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).is_truncated()
}

proof fn lemma_whole_is_neither(parts: Seq<Extent>)
    ensures
        all_whole(parts) == (!any_partial(parts) && !any_truncated(parts)),
{
    if !any_partial(parts) && !any_truncated(parts) {
        assert forall|i: int| 0 <= i < parts.len() implies (#[trigger] parts[i]).is_whole() by {}
    }
}

proof fn lemma_push(parts: Seq<Extent>, part: Extent)
    ensures
        any_partial(parts.push(part)) == (any_partial(parts) || part.is_partial()),
        any_truncated(parts.push(part)) == (any_truncated(parts) || part.is_truncated()),
{
    let more = parts.push(part);
    assert(more[parts.len() as int] == part);
    assert forall|i: int| 0 <= i < parts.len() implies more[i] == #[trigger] parts[i] by {}
    if any_partial(parts) {
        let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).is_partial();
        assert(more[i].is_partial());
    }
    if any_truncated(parts) {
        let i = choose|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).is_truncated();
        assert(more[i].is_truncated());
    }
}

impl Parts {
    /// The extent of each part read, in order.
    pub closed spec fn read(self) -> Seq<Extent> {
        self.read@
    }

    /// The parts left to read.
    pub closed spec fn left(self) -> nat {
        self.left as nat
    }

    /// The joined extent has each reason a part read gave, and no other.
    #[verifier::type_invariant]
    spec fn joins(self) -> bool {
        &&& self.joined.is_partial() == any_partial(self.read@)
        &&& self.joined.is_truncated() == any_truncated(self.read@)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    const PARTIAL: Extent = Extent::of(true, false);

    #[test]
    fn a_read_is_whole_only_when_every_part_was_read_whole() {
        let mut parts = Parts::new(2);
        assert_eq!(parts.extent(), Extent::cut());
        parts.add(Extent::whole());
        assert_eq!(parts.extent(), Extent::cut());
        parts.add(Extent::whole());
        assert_eq!(parts.extent(), Extent::whole());
        assert!(!parts.extent().lower_bound());
    }

    #[test]
    fn a_reason_is_never_dropped() {
        for (first, second) in [(PARTIAL, Extent::whole()), (Extent::whole(), PARTIAL)] {
            let mut parts = Parts::new(2);
            parts.add(first);
            parts.add(second);
            assert_eq!(parts.extent(), PARTIAL);
        }
        let mut parts = Parts::new(2);
        parts.add(Extent::cut());
        parts.add(PARTIAL);
        assert_eq!(parts.extent(), Extent::of(true, true));
        assert!(parts.extent().partial() && parts.extent().truncated());
        assert!(PARTIAL.lower_bound() && Extent::cut().lower_bound());
    }

    #[test]
    fn a_part_ends_with_the_page_that_names_no_next() {
        let mut parts = Parts::new(1);
        parts.page(Extent::whole(), true);
        assert_eq!(parts.extent(), Extent::cut());
        parts.page(Extent::whole(), false);
        assert_eq!(parts.extent(), Extent::whole());
    }

    #[test]
    fn a_halved_part_is_read_only_with_both_halves() {
        let mut parts = Parts::new(1);
        assert!(parts.halve());
        parts.add(Extent::whole());
        assert_eq!(parts.extent(), Extent::cut());
        parts.add(Extent::whole());
        assert_eq!(parts.extent(), Extent::whole());
        assert!(!parts.halve());
        assert!(!Parts::new(usize::MAX).halve());
    }

    #[test]
    fn nothing_to_read_is_whole() {
        assert_eq!(Parts::new(0).extent(), Extent::whole());
    }
}
