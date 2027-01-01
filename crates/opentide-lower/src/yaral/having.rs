//! The joined rows that have an event for each thing of `match`.
//!
//! What is proved: [`Lowering::with_match_events`] gives the rows that it takes, or a filter over
//! them, and keeps just those that have an event of one of the inputs of each need
//! ([`lemma_having_rows`], [`all_have`]), where an event that is there has an id. A need whose
//! inputs are not all ones that may be absent is met by every row and is not tested. Which
//! inputs a thing of `match` needs is not said ([`match_needs`] is just a name for them).
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, column, one};
use opentide_yaral::reading::{Kind, Query};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

#[cfg(verus_keep_ghost)]
use super::carried::lemma_field_gives;
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_true;
#[cfg(verus_keep_ghost)]
use super::fits::{carried_name, has_own};
use super::given::listed;
#[cfg(verus_keep_ghost)]
use super::sifted::sieves;
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Predicate};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, lemma_dressed_plan, says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_within, within};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, kept, lemma_all_tells, lemma_any_tells, lemma_present_tells, tells, there, true_when,
    worth,
};

verus! {

/// Whether a joined row has an event of an input: the event's id is there.
pub(super) open spec fn has_event(l: Lowering, row: Record, input: int) -> bool {
    there(one(column(Value::Map(row), carried_name(l, input, "$id"@))))
}

/// Whether it has one of one of some inputs.
pub(super) open spec fn has_some(l: Lowering, row: Record, of: Set<usize>) -> bool {
    exists|i: usize| #[trigger] of.contains(i) && has_event(l, row, i as int)
}

/// Whether a need is one that a row may lack: each of its inputs may have no event.
pub(super) open spec fn may_miss(l: Lowering, of: Set<usize>) -> bool {
    &&& exists|i: usize| #[trigger] of.contains(i)
    &&& forall|i: usize| #[trigger] of.contains(i) ==> l.optional@.contains(i)
}

/// Whether a row has an event for each need that it may lack.
pub(super) open spec fn all_have(l: Lowering, row: Record, needs: Seq<BTreeSet<usize>>) -> bool {
    forall|k: int|
        0 <= k < needs.len() && may_miss(l, (#[trigger] needs[k])@) ==> has_some(l, row, needs[k]@)
}

/// Whether each need is of inputs that have an id.
pub(super) open spec fn have_ids(l: Lowering, needs: Seq<BTreeSet<usize>>) -> bool {
    &&& btree_set_inv(&l.optional)
    &&& forall|k: int|
        0 <= k < needs.len() ==> btree_set_inv(#[trigger] &needs[k]) && is_owned(l, needs[k]@)
}

/// Whether each of some inputs has events with an id of their own.
pub(super) open spec fn is_owned(l: Lowering, of: Set<usize>) -> bool {
    forall|i: usize| #[trigger]
        of.contains(i) ==> i < l.inputs@.len() && has_own(l.inputs@[i as int].source)
}

/// The inputs that each thing of `match` needs an event of, one of each set: the name of an
/// answer of which nothing is known.
pub(super) uninterp spec fn match_needs(l: Lowering, query: Query) -> Seq<BTreeSet<usize>>;

/// Whether a plan is another with just those of its rows that have an event for each need.
pub(super) open spec fn keeps_having(
    j: formal::Json,
    from: formal::Json,
    l: Lowering,
    needs: Seq<BTreeSet<usize>>,
) -> bool {
    have_ids(l, needs) ==> (j == from && forall|row: Record| #[trigger] all_have(l, row, needs))
        || exists|test: Predicate| #[trigger]
        sieves(j, from, test.formal()) && forall|w: World, s: Scope| #[trigger]
            true_when(w, test, s, all_have(l, s.row, needs))
}

/// Whether it is so by what each thing of `match` needs.
pub(super) open spec fn keeps_matched(
    j: formal::Json,
    from: formal::Json,
    l: Lowering,
    query: Query,
) -> bool {
    keeps_having(j, from, l, match_needs(l, query))
}

/// The rows of such a plan: those of the other that have an event for each need, in their order.
pub(super) proof fn lemma_having_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    l: Lowering,
    needs: Seq<BTreeSet<usize>>,
    p: means::Plan,
    at: Scope,
    rows: Table,
) -> (r: (means::Plan, Scope, Table))
    requires
        keeps_having(j, from, l, needs),
        have_ids(l, needs),
        says_plan(j, p),
        table(w, p, at) == Ok::<Table, opentide_semantics::env::Stop>(rows),
    ensures
        says_plan(from, r.0),
        within(r.1, at),
        table(w, r.0, r.1) == Ok::<Table, opentide_semantics::env::Stop>(r.2),
        rows == kept(r.2, |row: Record| all_have(l, row, needs)),
{
    let has = |row: Record| all_have(l, row, needs);
    if j == from && forall|row: Record| #[trigger] all_have(l, row, needs) {
        assert forall|i: int| 0 <= i < rows.len() implies has((#[trigger] rows[i]).row) by {
            assert(all_have(l, rows[i].row, needs));
        }
        crate::told::lemma_kept_all(rows, has);
        (p, at, rows)
    } else {
        let test = choose|test: Predicate| #[trigger]
            sieves(j, from, test.formal()) && forall|w: World, s: Scope| #[trigger]
                true_when(w, test, s, all_have(l, s.row, needs));
        let (input, condition) = (*p->Filter_input, p->Filter_condition);
        assert forall|here: Scope| within(here, at) implies #[trigger] tells(
            w,
            condition,
            here,
            has(here.row),
        ) by {
            assert(true_when(w, test, here, all_have(l, here.row, needs)));
        }
        lemma_filter_within(w, p, at, has);
        (input, at.part(0), table(w, input, at.part(0))->Ok_0)
    }
}

/// Whether each of some predicates is told.
spec fn each_told(w: World, s: Scope, of: Seq<Predicate>, hold: Seq<bool>) -> bool {
    of.len() == hold.len() && forall|i: int|
        0 <= i < of.len() ==> true_when(w, #[trigger] of[i], s, hold[i])
}

/// Whether one of them holds, or all.
spec fn hold_as(any: bool, hold: Seq<bool>) -> bool {
    if any {
        exists|i: int| 0 <= i < hold.len() && hold[i]
    } else {
        forall|i: int| 0 <= i < hold.len() ==> hold[i]
    }
}

/// A list of predicates is told where each of them is.
proof fn lemma_list_told(
    w: World,
    s: Scope,
    any: bool,
    of: Seq<Predicate>,
    all: Predicate,
    hold: Seq<bool>,
)
    requires
        each_told(w, s, of, hold),
        forall|p: means::Predicate| #[trigger]
            says(all.formal(), p) ==> if any {
                p matches means::Predicate::Any(ps) && each_says(of, ps)
            } else {
                p matches means::Predicate::All(ps) && each_says(of, ps)
            },
    ensures
        true_when(w, all, s, hold_as(any, hold)),
{
    assert forall|p: means::Predicate| #[trigger] says(all.formal(), p) implies tells(
        w,
        p,
        s,
        hold_as(any, hold),
    ) by {
        let ps = if any {
            p->Any_0
        } else {
            p->All_0
        };
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], s, hold[i]) by {
            assert(says(of[i].formal(), ps[i]));
            assert(true_when(w, of[i], s, hold[i]));
        }
        if any {
            lemma_any_tells(w, ps, s, hold);
        } else {
            lemma_all_tells(w, ps, s, hold);
        }
    }
}

} // verus!

/// One of some predicates, or all of them, as one; nothing where there are none.
#[verus_spec(r =>
    ensures
        of@.len() == 0 <==> r is None,
        r matches Some(p) ==> forall|w: World, s: Scope, hold: Seq<bool>| #[trigger] each_told(w, s, of@, hold)
            ==> true_when(w, p, s, hold_as(any, hold)),
)]
fn as_one(mut of: Vec<Predicate>, any: bool, place: ByteSpan) -> Option<Predicate> {
    proof_decl! { let ghost all = of@; }
    if of.len() > 1 {
        let made = if any {
            Predicate::some_of(of)
        } else {
            Predicate::all(of)
        };
        proof_decl! { let ghost bare = made; }
        let r = made.at(place, &[]);
        proof! {
            assert forall|w: World, s: Scope, hold: Seq<bool>| #[trigger] each_told(w, s, all, hold)
                implies true_when(w, r, s, hold_as(any, hold)) by {
                lemma_list_told(w, s, any, all, bare, hold);
                lemma_placed_true(w, r, bare, s, hold_as(any, hold));
            }
        }
        return Some(r);
    }
    let r = of.pop();
    proof! {
        if r is Some {
            let p = r->0;
            assert(all.len() == 1 && p == all[0]);
            assert forall|w: World, s: Scope, hold: Seq<bool>| #[trigger] each_told(w, s, all, hold)
                implies true_when(w, p, s, hold_as(any, hold)) by {
                assert(true_when(w, all[0], s, hold[0]));
                if any && hold[0] {
                    assert(0 <= 0 < hold.len() && hold[0]);
                }
                assert(hold_as(any, hold) == hold[0]);
            }
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The joined rows that have an event for each thing of `match`: "For a match variable value to
    /// be returned, at least one event must exist that contains the value." One whose event is
    /// there and has no such field groups by the missing value.
    #[verus_spec(r =>
        ensures
            keeps_matched(r.formal(), plan.formal(), *self, *parts),
    )]
    pub(super) fn with_match_events(&self, parts: &Query, plan: Plan, place: ByteSpan) -> Plan {
        let needs = self.needed_by_match(parts);
        match self.all_there(&needs, place) {
            Some(there) => {
                proof_decl! { let ghost (from, test) = (plan.formal(), there); }
                let made = plan.filter(there);
                proof_decl! { let ghost bare = made.formal(); }
                let r = made.at(place, &[]);
                proof! {
                    assert(sieves(r.formal(), from, test.formal())) by {
                        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (
                            p matches means::Plan::Filter { input, condition } && says_plan(from, *input)
                                && says(test.formal(), condition)) by {
                            lemma_dressed_plan(r.formal(), bare, p);
                        }
                    }
                }
                r
            }
            None => plan,
        }
    }

    /// The inputs that each thing of `match` needs an event of.
    // unproved(pending #5246): it claims nothing, and `match_needs` is just a name for its answer
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r@ == match_needs(*self, *parts),
    )]
    fn needed_by_match(&self, parts: &Query) -> Vec<BTreeSet<usize>> {
        let by = parts.matched.iter().flat_map(|clause| &clause.by);
        by.filter(|one| matches!(one.is, Kind::Variable(_) | Kind::Field(_)))
            .flat_map(|one| self.needs_of(one))
            .collect()
    }

    /// That a joined row has an event of one of the inputs of each set, or nothing
    /// where it always has.
    #[verus_spec(r =>
        ensures
            have_ids(*self, needs@) ==> match r {
                Some(p) => forall|w: World, s: Scope| #[trigger] true_when(w, p, s, all_have(*self, s.row, needs@)),
                None => forall|row: Record| #[trigger] all_have(*self, row, needs@),
            },
    )]
    pub(super) fn all_there(
        &self,
        needs: &[BTreeSet<usize>],
        place: ByteSpan,
    ) -> Option<Predicate> {
        let mut tests: Vec<Predicate> = Vec::new();
        proof_decl! { let ghost mut of: Seq<int> = Seq::empty(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= needs@.len(),
                have_ids(*self, needs@) ==> are_tests(*self, needs@, tests@, of, i as int),
            decreases needs@.len() - i,
        ))]
        while i < needs.len() {
            let need = listed(&needs[i]);
            proof! {
                if have_ids(*self, needs@) {
                    assert(btree_set_inv(&needs@[i as int]));
                }
            }
            if self.may_lack(&need) {
                proof_decl! { let ghost had = tests@; }
                if let Some(test) = self.one_there(&need, place) {
                    tests.push(test);
                    proof! {
                        if have_ids(*self, needs@) {
                            let set = needs@[i as int]@;
                            assert(need@.contains(need@[0]));
                            assert(set.contains(need@[0]));
                            assert(may_miss(*self, set));
                            assert(are_owned(*self, need@)) by {
                                assert(is_owned(*self, set));
                                assert forall|k: int| 0 <= k < need@.len() implies (#[trigger] need@[k])
                                    < self.inputs@.len() && has_own(self.inputs@[need@[k] as int].source) by {
                                    assert(need@.contains(need@[k]));
                                    assert(set.contains(need@[k]));
                                }
                            }
                            assert forall|w: World, s: Scope| #[trigger] true_when(w, test, s, has_some(*self, s.row, set)) by {
                                lemma_listed_some(*self, s.row, need@, set);
                                assert(true_when(w, test, s, one_has(*self, s.row, need@)));
                            }
                            lemma_one_more(*self, needs@, had, of, i as int, test);
                        }
                        of = of.push(i as int);
                    }
                } else {
                    proof! {
                        if have_ids(*self, needs@) {
                            assert(!may_miss(*self, needs@[i as int]@)) by {
                                assert forall|x: usize| !#[trigger] needs@[i as int]@.contains(x) by {
                                    assert(!need@.contains(x));
                                }
                            }
                        }
                    }
                }
            } else {
                proof! {
                    if have_ids(*self, needs@) {
                        let k = choose|k: int| 0 <= k < need@.len() && !self.optional@.contains(#[trigger] need@[k]);
                        assert(need@.contains(need@[k]));
                        assert(needs@[i as int]@.contains(need@[k]));
                        assert(!may_miss(*self, needs@[i as int]@));
                    }
                }
            }
            i += 1;
        }
        let r = as_one(tests, false, place);
        proof! {
            if have_ids(*self, needs@) {
                assert forall|w: World, s: Scope| r is Some implies
                    #[trigger] true_when(w, r->0, s, all_have(*self, s.row, needs@)) by {
                    let hold = Seq::new(of.len(), |k: int| has_some(*self, s.row, needs@[of[k]]@));
                    lemma_tests_told(*self, needs@, tests@, of, w, s);
                    assert(each_told(w, s, tests@, hold));
                }
                assert forall|row: Record| r is None implies #[trigger] all_have(*self, row, needs@) by {
                    assert forall|k: int| 0 <= k < needs@.len() && may_miss(*self, (#[trigger] needs@[k])@) implies
                        has_some(*self, row, needs@[k]@) by {
                        let m = choose|m: int| 0 <= m < of.len() && #[trigger] of[m] == k;
                        assert(false);
                    }
                }
            }
        }
        r
    }

    /// Whether each of some inputs may have no event.
    #[verus_spec(r =>
        ensures
            btree_set_inv(&self.optional) ==> r == forall|k: int| 0 <= k < of@.len() ==> self.optional@.contains(#[trigger] of@[k]),
    )]
    pub(super) fn may_lack(&self, of: &[usize]) -> bool {
        proof! { broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                btree_set_inv(&self.optional) ==> forall|k: int| 0 <= k < i ==> self.optional@.contains(#[trigger] of@[k]),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            if self.is_needed(Some(of[i])) {
                proof! {
                    if btree_set_inv(&self.optional) {
                        assert(!self.optional@.contains(of@[i as int]));
                    }
                }
                return false;
            }
            i += 1;
        }
        true
    }

    /// That a joined row has an event of one of some inputs, or nothing where there are none.
    #[verus_spec(r =>
        ensures
            of@.len() == 0 <==> r is None,
            r matches Some(p) ==> are_owned(*self, of@) ==> forall|w: World, s: Scope| #[trigger] true_when(w, p, s, one_has(*self, s.row, of@)),
    )]
    fn one_there(&self, of: &[usize], place: ByteSpan) -> Option<Predicate> {
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                tests@.len() == i,
                are_owned(*self, of@) ==> forall|k: int, w: World, s: Scope|
                    #![trigger true_when(w, tests@[k], s, has_event(*self, s.row, of@[k] as int))]
                    0 <= k < i ==> true_when(w, tests@[k], s, has_event(*self, s.row, of@[k] as int)),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! { let ghost had = tests@; }
            let term = self.there(of[i], Ctx::Above);
            proof_decl! { let ghost bare = term; }
            let term = term.at(place, &[]);
            proof_decl! { let ghost id = term; }
            let made = Predicate::present(term);
            proof_decl! { let ghost plain = made; }
            let test = made.at(place, &[]);
            tests.push(test);
            proof! {
                if are_owned(*self, of@) {
                    let input = of@[i as int];
                    assert(input < self.inputs@.len());
                    let name = carried_name(*self, input as int, "$id"@);
                    super::columns::lemma_placed(id, bare, means::Term::Field(name, None));
                    assert forall|k: int, w: World, s: Scope| 0 <= k < i + 1 implies
                        #[trigger] true_when(w, tests@[k], s, has_event(*self, s.row, of@[k] as int)) by {
                        if k < i {
                            assert(tests@[k] == had[k]);
                        } else {
                            let v = one(column(Value::Map(s.row), name));
                            lemma_field_gives(w, id, name, s);
                            assert forall|p: means::Predicate| #[trigger] says(plain.formal(), p) implies tells(w, p, s, there(v)) by {
                                let x = p->Present_0;
                                assert(gives(w, x, s, v));
                                lemma_present_tells(w, x, s, v);
                            }
                            lemma_placed_true(w, test, plain, s, there(v));
                        }
                    }
                }
            }
            i += 1;
        }
        let r = as_one(tests, true, place);
        proof! {
            if r is Some && are_owned(*self, of@) {
                assert forall|w: World, s: Scope| #[trigger] true_when(w, r->0, s, one_has(*self, s.row, of@)) by {
                    let hold = Seq::new(of@.len(), |k: int| has_event(*self, s.row, of@[k] as int));
                    assert forall|k: int| 0 <= k < tests@.len() implies true_when(w, #[trigger] tests@[k], s, hold[k]) by {
                        assert(true_when(w, tests@[k], s, has_event(*self, s.row, of@[k] as int)));
                    }
                    assert(each_told(w, s, tests@, hold));
                    assert(hold_as(true, hold) == one_has(*self, s.row, of@)) by {
                        if one_has(*self, s.row, of@) {
                            let k = choose|k: int| 0 <= k < of@.len() && has_event(*self, s.row, #[trigger] of@[k] as int);
                            assert(hold[k]);
                        }
                        if hold_as(true, hold) {
                            let k = choose|k: int| 0 <= k < hold.len() && hold[k];
                            assert(has_event(*self, s.row, of@[k] as int));
                        }
                    }
                }
            }
        }
        r
    }
}

verus! {

/// Whether a row has an event of one of some inputs.
spec fn one_has(l: Lowering, row: Record, of: Seq<usize>) -> bool {
    exists|k: int| 0 <= k < of.len() && has_event(l, row, #[trigger] of[k] as int)
}

/// Whether each of some inputs has events with an id of their own.
spec fn are_owned(l: Lowering, of: Seq<usize>) -> bool {
    forall|k: int|
        0 <= k < of.len() ==> (#[trigger] of[k]) < l.inputs@.len() && has_own(
            l.inputs@[of[k] as int].source,
        )
}

/// The inputs of a set in some order are those of the set.
proof fn lemma_listed_some(l: Lowering, row: Record, of: Seq<usize>, set: Set<usize>)
    requires
        forall|i: usize| #[trigger] set.contains(i) <==> of.contains(i),
    ensures
        one_has(l, row, of) == has_some(l, row, set),
{
    if one_has(l, row, of) {
        let k = choose|k: int| 0 <= k < of.len() && has_event(l, row, #[trigger] of[k] as int);
        assert(of.contains(of[k]));
        assert(set.contains(of[k]));
    }
    if has_some(l, row, set) {
        let i = choose|i: usize| #[trigger] set.contains(i) && has_event(l, row, i as int);
        assert(of.contains(i));
        let k = choose|k: int| 0 <= k < of.len() && of[k] == i;
        assert(has_event(l, row, of[k] as int));
    }
}

/// Whether some tests are those of the first `n` needs that a row may lack, `of` saying which.
spec fn are_tests(
    l: Lowering,
    needs: Seq<BTreeSet<usize>>,
    tests: Seq<Predicate>,
    of: Seq<int>,
    n: int,
) -> bool {
    &&& tests.len() == of.len()
    &&& forall|k: int|
        0 <= k < of.len() ==> 0 <= #[trigger] of[k] < n && may_miss(l, needs[of[k]]@) && is_test(
            l,
            tests[k],
            needs[of[k]]@,
        )
    &&& forall|i: int|
        0 <= i < n && may_miss(l, (#[trigger] needs[i])@) ==> exists|k: int|
            0 <= k < of.len() && #[trigger] of[k] == i
}

/// Whether a test says that a row has an event of one of some inputs.
spec fn is_test(l: Lowering, test: Predicate, of: Set<usize>) -> bool {
    forall|w: World, s: Scope| #[trigger] true_when(w, test, s, has_some(l, s.row, of))
}

/// The test of one need more.
proof fn lemma_one_more(
    l: Lowering,
    needs: Seq<BTreeSet<usize>>,
    had: Seq<Predicate>,
    of: Seq<int>,
    n: int,
    test: Predicate,
)
    requires
        0 <= n < needs.len(),
        are_tests(l, needs, had, of, n),
        may_miss(l, needs[n]@),
        is_test(l, test, needs[n]@),
    ensures
        are_tests(l, needs, had.push(test), of.push(n), n + 1),
{
    let (tests, all) = (had.push(test), of.push(n));
    assert forall|k: int| 0 <= k < all.len() implies 0 <= #[trigger] all[k] < n + 1 && may_miss(
        l,
        needs[all[k]]@,
    ) && is_test(l, tests[k], needs[all[k]]@) by {
        if k < of.len() {
            assert(all[k] == of[k] && tests[k] == had[k]);
        }
    }
    assert forall|i: int| 0 <= i < n + 1 && may_miss(l, (#[trigger] needs[i])@) implies exists|
        k: int,
    |
        0 <= k < all.len() && #[trigger] all[k] == i by {
        if i < n {
            let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] == i;
            assert(all[k] == i);
        } else {
            assert(all[of.len() as int] == i);
        }
    }
}

/// The tests are each told, and hold together where a row has an event for each need.
proof fn lemma_tests_told(
    l: Lowering,
    needs: Seq<BTreeSet<usize>>,
    tests: Seq<Predicate>,
    of: Seq<int>,
    w: World,
    s: Scope,
)
    requires
        are_tests(l, needs, tests, of, needs.len() as int),
    ensures
        ({
            let hold = Seq::new(of.len(), |k: int| has_some(l, s.row, needs[of[k]]@));
            each_told(w, s, tests, hold) && hold_as(false, hold) == all_have(l, s.row, needs)
        }),
{
    let hold = Seq::new(of.len(), |k: int| has_some(l, s.row, needs[of[k]]@));
    assert forall|k: int| 0 <= k < tests.len() implies true_when(
        w,
        #[trigger] tests[k],
        s,
        hold[k],
    ) by {
        let _ = of[k];
        assert(is_test(l, tests[k], needs[of[k]]@));
        assert(true_when(w, tests[k], s, has_some(l, s.row, needs[of[k]]@)));
    }
    if hold_as(false, hold) {
        assert forall|i: int|
            0 <= i < needs.len() && may_miss(l, (#[trigger] needs[i])@) implies has_some(
            l,
            s.row,
            needs[i]@,
        ) by {
            let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k] == i;
            assert(hold[k]);
        }
    }
    if all_have(l, s.row, needs) {
        assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
            let i = of[k];
            assert(may_miss(l, needs[i]@));
        }
    }
}

} // verus!
