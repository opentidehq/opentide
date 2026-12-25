//! Why a measurement's count may be too low, from what became of each query of
//! its plan.
//!
//! A plan's count is whole only when every query it counts from was answered,
//! and each answer was whole. [`Reasons`] is the one place that is decided: it
//! knows how many queries the plan has, and is told what became of each
//! ([`Reasons::record`]), so a query nobody accounted for makes the count a
//! lower bound without its caller saying so.
//!
//! Proved with Verus: [`Reasons::list`] is empty only when every query was
//! recorded and each one the count needs was read whole; and a reason that was
//! given is in the list. A normal build erases the specs and proofs.

use opentide_compile::backtest::LowerBound;
use vstd::prelude::*;

use super::extent::Extent;

/// What the count takes from a query.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Role {
    /// Its alerts, or the rows they are counted from.
    Count,
    /// Rows a folded replay is compared with. The count holds without them, but
    /// one the tenant took and did not answer says the tenant is struggling.
    Check,
    /// How many events the sources hold: nothing.
    Presence,
}

/// What became of a query.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Fate {
    /// It was answered.
    Read {
        /// How much of what was asked the answer holds.
        extent: Extent,
        /// Whether the platform's own replay stopped early.
        aborted: bool,
    },
    /// It outlived the platform's timeout.
    TimedOut,
    /// Its answer could not be read, or was not the kind that was asked for.
    Unreadable,
    /// It was not sent, or was cut off in flight.
    NotSent,
    /// The tenant refused it.
    Refused,
}

/// The reasons found so far, and how many queries are still to be recorded.
#[verus_verify]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag a reason, each set by itself"
)]
pub(super) struct Reasons {
    truncated: bool,
    aborted: bool,
    partial: bool,
    timed_out: bool,
    quota: bool,
    /// Whether a query the count needs was not sent. Whoever stopped it says
    /// why ([`Reasons::give`]); if nobody does, the count is partial.
    unsent: bool,
    left: usize,
    /// Each query recorded, in order.
    #[cfg(verus_keep_ghost_body)]
    recorded: Ghost<Seq<(Role, Fate)>>,
    /// Each reason given besides.
    #[cfg(verus_keep_ghost_body)]
    given: Ghost<Seq<LowerBound>>,
}

#[verus_verify]
impl Reasons {
    /// `queries` queries to record, none recorded yet.
    #[verus_spec(r =>
        ensures
            r.recorded() == Seq::<(Role, Fate)>::empty(),
            r.given() == Seq::<LowerBound>::empty(),
            r.left() == queries,
    )]
    pub(super) const fn of(queries: usize) -> Self {
        proof_with! { recorded: Ghost(Seq::empty()), given: Ghost(Seq::empty()) }
        Self {
            truncated: false,
            aborted: false,
            partial: false,
            timed_out: false,
            quota: false,
            unsent: false,
            left: queries,
        }
    }

    /// What became of the next query, and what the count takes from it.
    #[verus_spec(
        ensures
            final(self).recorded() == old(self).recorded().push((role, fate)),
            final(self).given() == old(self).given(),
            final(self).left() == if old(self).left() == 0 {
                0
            } else {
                old(self).left() - 1
            },
    )]
    pub(super) fn record(&mut self, role: Role, fate: Fate) {
        proof! {
            use_type_invariant(&*self);
            lemma_recorded(self.recorded@, (role, fate));
        }
        let counts = matches!(role, Role::Count);
        let asked = !matches!(role, Role::Presence);
        let (extent, aborted) = match fate {
            Fate::Read { extent, aborted } => (extent, aborted),
            _ => (Extent::whole(), false),
        };
        proof_decl! {
            let ghost recorded = self.recorded@.push((role, fate));
            let ghost given = self.given@;
        }
        let truncated = self.truncated || (asked && extent.truncated());
        let aborted = self.aborted || (asked && aborted);
        let partial = self.partial
            || (asked && (extent.partial() || matches!(fate, Fate::Unreadable)))
            || (counts && matches!(fate, Fate::Refused));
        let timed_out = self.timed_out || (asked && matches!(fate, Fate::TimedOut));
        proof_with! { recorded: Ghost(recorded), given: Ghost(given) }
        let next = Self {
            truncated,
            aborted,
            partial,
            timed_out,
            quota: self.quota,
            unsent: self.unsent || (counts && matches!(fate, Fate::NotSent)),
            left: self.left.saturating_sub(1),
        };
        *self = next;
    }

    /// A reason that is no one query's: the run stopped sending, or the replay
    /// that was to replace this one found it.
    #[verus_spec(
        ensures
            final(self).recorded() == old(self).recorded(),
            final(self).given() == old(self).given().push(reason),
            final(self).left() == old(self).left(),
    )]
    pub(super) fn give(&mut self, reason: LowerBound) {
        proof! {
            use_type_invariant(&*self);
            lemma_given(self.given@, reason);
        }
        proof_decl! {
            let ghost recorded = self.recorded@;
            let ghost given = self.given@.push(reason);
        }
        let truncated = self.truncated || matches!(reason, LowerBound::Truncated);
        let aborted = self.aborted || matches!(reason, LowerBound::Aborted);
        let partial = self.partial || matches!(reason, LowerBound::Partial);
        let timed_out = self.timed_out || matches!(reason, LowerBound::TimedOut);
        let quota = self.quota || matches!(reason, LowerBound::QuotaExhausted);
        proof_with! { recorded: Ghost(recorded), given: Ghost(given) }
        let next = Self {
            truncated,
            aborted,
            partial,
            timed_out,
            quota,
            unsent: self.unsent,
            left: self.left,
        };
        *self = next;
    }

    /// Why the count is a lower bound, each reason once and in the order of
    /// [`LowerBound`]; empty only when it is whole.
    ///
    /// A query the count needs that was not sent is `partial` only when nothing
    /// says what stopped it.
    #[verus_spec(r =>
        ensures
            r@ == listed(self.recorded(), self.given(), self.left()),
            r@.len() == 0 ==> self.left() == 0 && counted_whole(self.recorded()),
            r@.len() == 0 <==> self.left() == 0 && no_reason(self.recorded()) && self.given().len()
                == 0,
            forall|i: int, reason: LowerBound|
                0 <= i < self.recorded().len() && #[trigger] reason_of(self.recorded()[i], reason)
                    ==> r@.contains(reason),
            forall|i: int| 0 <= i < self.given().len() ==> r@.contains(#[trigger] self.given()[i]),
            r@.no_duplicates(),
    )]
    pub(super) fn list(&self) -> Vec<LowerBound> {
        proof! {
            use_type_invariant(self);
        }
        let partial =
            self.partial || self.left > 0 || (self.unsent && !(self.timed_out || self.quota));
        let mut list = Vec::new();
        if self.truncated {
            list.push(LowerBound::Truncated);
        }
        if self.aborted {
            list.push(LowerBound::Aborted);
        }
        if partial {
            list.push(LowerBound::Partial);
        }
        if self.timed_out {
            list.push(LowerBound::TimedOut);
        }
        if self.quota {
            list.push(LowerBound::QuotaExhausted);
        }
        proof! {
            assert(list@ =~= listed(self.recorded(), self.given(), self.left()));
            lemma_listed(list@, self.truncated, self.aborted, partial, self.timed_out, self.quota);
            lemma_no_reason_is_whole(self.recorded@);
            assert forall|reason: LowerBound|
                #[trigger] sets(self.recorded@, self.given@, reason) implies list@.contains(reason) by {
                assert(flag(self.truncated, self.aborted, partial, self.timed_out, self.quota, reason));
            }
            assert forall|i: int| 0 <= i < self.given@.len() implies list@.contains(
                #[trigger] self.given@[i],
            ) by {
                assert(sets(self.recorded@, self.given@, self.given@[i]));
            }
            assert forall|i: int, reason: LowerBound|
                0 <= i < self.recorded@.len() && #[trigger] reason_of(self.recorded@[i], reason)
                implies list@.contains(reason) by {
                assert(some_gives(self.recorded@, reason));
                assert(sets(self.recorded@, self.given@, reason));
            }
            if list@.len() == 0 {
                assert forall|reason: LowerBound| !#[trigger] some_gives(self.recorded@, reason) by {
                    assert(sets(self.recorded@, self.given@, reason) ==> list@.contains(reason));
                }
                if self.given@.len() > 0 {
                    assert(list@.contains(self.given@[0]));
                }
            } else {
                let reason = list@[0];
                assert(list@.contains(reason));
                assert(self.left > 0 || some_unsent(self.recorded@) || sets(
                    self.recorded@,
                    self.given@,
                    reason,
                ));
            }
        }
        list
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether a query of this role and fate makes the count too low for `reason`.
/// One that was not sent gives none itself: whoever stopped it does.
pub(super) open spec fn reason_of(query: (Role, Fate), reason: LowerBound) -> bool {
    query.0 != Role::Presence && match query.1 {
        Fate::Read { extent, aborted } => match reason {
            LowerBound::Truncated => extent.is_truncated(),
            LowerBound::Partial => extent.is_partial(),
            LowerBound::Aborted => aborted,
            _ => false,
        },
        Fate::TimedOut => reason == LowerBound::TimedOut,
        Fate::Unreadable => reason == LowerBound::Partial,
        Fate::Refused => query.0 == Role::Count && reason == LowerBound::Partial,
        Fate::NotSent => false,
    }
}

/// A query the count needs that was not sent.
pub(super) open spec fn not_sent(query: (Role, Fate)) -> bool {
    query.0 == Role::Count && query.1 == Fate::NotSent
}

/// Every query the count needs was answered, whole.
pub(super) open spec fn counted_whole(queries: Seq<(Role, Fate)>) -> bool {
    forall|i: int|
        0 <= i < queries.len() && (#[trigger] queries[i]).0 == Role::Count ==> match queries[i].1 {
            Fate::Read { extent, aborted } => extent.is_whole() && !aborted,
            _ => false,
        }
}

/// No query gives a reason, and none the count needs was left unsent.
pub(super) open spec fn no_reason(queries: Seq<(Role, Fate)>) -> bool {
    &&& !some_unsent(queries)
    &&& forall|reason: LowerBound| !#[trigger] some_gives(queries, reason)
}

pub(super) open spec fn some_gives(queries: Seq<(Role, Fate)>, reason: LowerBound) -> bool {
    exists|i: int| 0 <= i < queries.len() && #[trigger] reason_of(queries[i], reason)
}

/// The reasons, in the order of [`LowerBound`], each once.
pub(super) open spec fn listed(
    queries: Seq<(Role, Fate)>,
    given: Seq<LowerBound>,
    left: nat,
) -> Seq<LowerBound> {
    let unexplained = some_unsent(queries) && !sets(queries, given, LowerBound::TimedOut) && !sets(
        queries,
        given,
        LowerBound::QuotaExhausted,
    );
    one(sets(queries, given, LowerBound::Truncated), LowerBound::Truncated) + one(
        sets(queries, given, LowerBound::Aborted),
        LowerBound::Aborted,
    ) + one(
        sets(queries, given, LowerBound::Partial) || left > 0 || unexplained,
        LowerBound::Partial,
    ) + one(sets(queries, given, LowerBound::TimedOut), LowerBound::TimedOut) + one(
        sets(queries, given, LowerBound::QuotaExhausted),
        LowerBound::QuotaExhausted,
    )
}

/// A query, or a reason given besides, makes the count too low for `reason`.
pub(super) open spec fn sets(
    queries: Seq<(Role, Fate)>,
    given: Seq<LowerBound>,
    reason: LowerBound,
) -> bool {
    some_gives(queries, reason) || given.contains(reason)
}

pub(super) open spec fn some_unsent(queries: Seq<(Role, Fate)>) -> bool {
    exists|i: int| 0 <= i < queries.len() && not_sent(#[trigger] queries[i])
}

proof fn lemma_recorded(queries: Seq<(Role, Fate)>, query: (Role, Fate))
    ensures
        forall|reason: LowerBound| #[trigger]
            some_gives(queries.push(query), reason) == (some_gives(queries, reason) || reason_of(
                query,
                reason,
            )),
        some_unsent(queries.push(query)) == (some_unsent(queries) || not_sent(query)),
{
    let more = queries.push(query);
    assert(more[queries.len() as int] == query);
    assert forall|reason: LowerBound| #[trigger]
        some_gives(more, reason) == (some_gives(queries, reason) || reason_of(query, reason)) by {
        if some_gives(queries, reason) {
            let i = choose|i: int|
                0 <= i < queries.len() && #[trigger] reason_of(queries[i], reason);
            assert(reason_of(more[i], reason));
        }
        if reason_of(query, reason) {
            assert(reason_of(more[queries.len() as int], reason));
        }
        if some_gives(more, reason) {
            let i = choose|i: int| 0 <= i < more.len() && #[trigger] reason_of(more[i], reason);
            if i < queries.len() {
                assert(reason_of(queries[i], reason));
            }
        }
    }
    if some_unsent(queries) {
        let i = choose|i: int| 0 <= i < queries.len() && not_sent(#[trigger] queries[i]);
        assert(not_sent(more[i]));
    }
    if some_unsent(more) {
        let i = choose|i: int| 0 <= i < more.len() && not_sent(#[trigger] more[i]);
        if i < queries.len() {
            assert(not_sent(queries[i]));
        }
    }
}

/// A query that gives no reason, and was sent if the count needs it, was read
/// whole where the count needs it.
proof fn lemma_no_reason_is_whole(queries: Seq<(Role, Fate)>)
    ensures
        no_reason(queries) ==> counted_whole(queries),
{
    if !no_reason(queries) {
        return;
    }
    assert forall|i: int|
        0 <= i < queries.len() && (#[trigger] queries[i]).0
            == Role::Count implies match queries[i].1 {
        Fate::Read { extent, aborted } => extent.is_whole() && !aborted,
        _ => false,
    } by {
        assert(!not_sent(queries[i]));
        assert forall|reason: LowerBound| !#[trigger] reason_of(queries[i], reason) by {
            assert(!some_gives(queries, reason));
        }
        assert(!reason_of(queries[i], LowerBound::Truncated));
        assert(!reason_of(queries[i], LowerBound::Partial));
        assert(!reason_of(queries[i], LowerBound::Aborted));
        assert(!reason_of(queries[i], LowerBound::TimedOut));
    }
}

proof fn lemma_given(given: Seq<LowerBound>, reason: LowerBound)
    ensures
        forall|other: LowerBound| #[trigger]
            given.push(reason).contains(other) == (given.contains(other) || other == reason),
{
    let more = given.push(reason);
    assert(more[given.len() as int] == reason);
    assert forall|other: LowerBound| #[trigger]
        more.contains(other) == (given.contains(other) || other == reason) by {
        if given.contains(other) {
            let i = choose|i: int| 0 <= i < given.len() && given[i] == other;
            assert(more[i] == other);
        }
    }
}

/// The list holds exactly the reasons whose flag is set.
spec fn flag(
    truncated: bool,
    aborted: bool,
    partial: bool,
    timed_out: bool,
    quota: bool,
    reason: LowerBound,
) -> bool {
    match reason {
        LowerBound::Truncated => truncated,
        LowerBound::Aborted => aborted,
        LowerBound::Partial => partial,
        LowerBound::TimedOut => timed_out,
        LowerBound::QuotaExhausted => quota,
    }
}

pub(super) open spec fn one(set: bool, reason: LowerBound) -> Seq<LowerBound> {
    if set {
        seq![reason]
    } else {
        Seq::empty()
    }
}

proof fn lemma_listed(
    list: Seq<LowerBound>,
    truncated: bool,
    aborted: bool,
    partial: bool,
    timed_out: bool,
    quota: bool,
)
    requires
        list =~= one(truncated, LowerBound::Truncated) + one(aborted, LowerBound::Aborted) + one(
            partial,
            LowerBound::Partial,
        ) + one(timed_out, LowerBound::TimedOut) + one(quota, LowerBound::QuotaExhausted),
    ensures
        forall|reason: LowerBound| #[trigger]
            list.contains(reason) == flag(truncated, aborted, partial, timed_out, quota, reason),
        list.no_duplicates(),
{
    let a = one(truncated, LowerBound::Truncated);
    let b = a + one(aborted, LowerBound::Aborted);
    let c = b + one(partial, LowerBound::Partial);
    let d = c + one(timed_out, LowerBound::TimedOut);
    lemma_one_more(Seq::empty(), truncated, LowerBound::Truncated);
    assert(Seq::empty() + a =~= a);
    lemma_one_more(a, aborted, LowerBound::Aborted);
    lemma_one_more(b, partial, LowerBound::Partial);
    lemma_one_more(c, timed_out, LowerBound::TimedOut);
    lemma_one_more(d, quota, LowerBound::QuotaExhausted);
}

/// A reason joined to a list that lacks it.
proof fn lemma_one_more(list: Seq<LowerBound>, set: bool, reason: LowerBound)
    requires
        list.no_duplicates(),
        !list.contains(reason),
    ensures
        (list + one(set, reason)).no_duplicates(),
        forall|other: LowerBound| #[trigger]
            (list + one(set, reason)).contains(other) == (list.contains(other) || (set && other
                == reason)),
{
    let more = list + one(set, reason);
    if set {
        assert(more[list.len() as int] == reason);
    }
    assert forall|other: LowerBound| #[trigger]
        more.contains(other) == (list.contains(other) || (set && other == reason)) by {
        if list.contains(other) {
            let i = choose|i: int| 0 <= i < list.len() && list[i] == other;
            assert(more[i] == other);
        }
    }
}

impl Reasons {
    /// Each query recorded, in order.
    pub closed spec fn recorded(self) -> Seq<(Role, Fate)> {
        self.recorded@
    }

    /// Each reason given besides.
    pub closed spec fn given(self) -> Seq<LowerBound> {
        self.given@
    }

    /// The queries not recorded yet.
    pub closed spec fn left(self) -> nat {
        self.left as nat
    }

    /// Each flag is set exactly when a query, or a reason given, sets it.
    #[verifier::type_invariant]
    spec fn holds(self) -> bool {
        &&& self.unsent == some_unsent(self.recorded@)
        &&& self.truncated == sets(self.recorded@, self.given@, LowerBound::Truncated)
        &&& self.aborted == sets(self.recorded@, self.given@, LowerBound::Aborted)
        &&& self.partial == sets(self.recorded@, self.given@, LowerBound::Partial)
        &&& self.timed_out == sets(self.recorded@, self.given@, LowerBound::TimedOut)
        &&& self.quota == sets(self.recorded@, self.given@, LowerBound::QuotaExhausted)
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    const WHOLE: Fate = Fate::Read {
        extent: Extent::whole(),
        aborted: false,
    };

    /// The list after one query of each `(role, fate)`.
    fn after(queries: &[(Role, Fate)]) -> Vec<LowerBound> {
        let mut reasons = Reasons::of(queries.len());
        for &(role, fate) in queries {
            reasons.record(role, fate);
        }
        reasons.list()
    }

    #[test]
    fn a_count_is_whole_only_when_every_query_was_read_whole() {
        assert!(Reasons::of(0).list().is_empty());
        assert!(after(&[(Role::Count, WHOLE), (Role::Check, WHOLE)]).is_empty());

        let mut one_missing = Reasons::of(2);
        one_missing.record(Role::Count, WHOLE);
        assert_eq!(one_missing.list(), [LowerBound::Partial]);
    }

    #[test]
    fn each_fate_gives_its_reason() {
        let read = |partial, truncated, aborted| Fate::Read {
            extent: Extent::of(partial, truncated),
            aborted,
        };
        for (fate, reason) in [
            (read(false, true, false), LowerBound::Truncated),
            (read(false, false, true), LowerBound::Aborted),
            (read(true, false, false), LowerBound::Partial),
            (Fate::TimedOut, LowerBound::TimedOut),
            (Fate::Unreadable, LowerBound::Partial),
        ] {
            assert_eq!(after(&[(Role::Count, fate)]), [reason], "{fate:?}");
            assert_eq!(after(&[(Role::Check, fate)]), [reason], "{fate:?}");
            assert!(after(&[(Role::Presence, fate)]).is_empty(), "{fate:?}");
        }
        for fate in [Fate::Refused, Fate::NotSent] {
            assert_eq!(after(&[(Role::Count, fate)]), [LowerBound::Partial]);
            assert!(after(&[(Role::Check, fate)]).is_empty());
            assert!(after(&[(Role::Presence, fate)]).is_empty());
        }
    }

    #[test]
    fn what_stopped_the_run_is_why_a_query_was_not_sent() {
        for reason in [LowerBound::TimedOut, LowerBound::QuotaExhausted] {
            let mut reasons = Reasons::of(1);
            reasons.record(Role::Count, Fate::NotSent);
            reasons.give(reason);
            assert_eq!(reasons.list(), [reason]);
        }
    }

    #[test]
    fn a_reason_is_listed_once_and_never_dropped() {
        let all = [
            LowerBound::Truncated,
            LowerBound::Aborted,
            LowerBound::Partial,
            LowerBound::TimedOut,
            LowerBound::QuotaExhausted,
        ];
        let mut reasons = Reasons::of(1);
        for reason in all.into_iter().rev().chain(all) {
            reasons.give(reason);
        }
        reasons.record(Role::Count, WHOLE);
        assert_eq!(reasons.list(), all);
    }
}
