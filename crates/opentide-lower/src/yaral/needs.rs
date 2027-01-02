//! Which inputs a part needs an event of to have a value.
//!
//! What is proved: [`Lowering::needs_of`] gives a set for each input whose field or column the part
//! reads, with that input alone, and one for each placeholder that it names, with the inputs that
//! have it, and no other ([`needs_told`]); [`Lowering::needed_by_match`] those of the fields and
//! variables of `match` ([`are_needs`]). So the rows that have an event for each need are those for
//! which the meaning gives a value for each thing of `match` ([`lemma_match_there`]): where an
//! input has an event in the row just if its variable has one, an event that has to be there is,
//! and a placeholder holds a value just if an input that has it has an event. Those are the rows
//! that stand below the `group` of such a query ([`lemma_matched_rows`]), and where the joined rows
//! are the members of the pages, those that the pages group ([`lemma_kept_members`]).
//!
//! An aggregate whose value needs an event that has to be there leaves out no row for one that is
//! absent ([`reads_every`], [`Lowering::has_to_read`]).
//!
//! Verus: proved in #5246

use std::collections::BTreeSet;

#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs::lemma_filter_permuted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use opentide_yaral::reading::{Kind, Part, Query};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::btree::btree_set_inv;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::aggs_read::leaves_none;
#[cfg(verus_keep_ghost)]
use super::fits::{grows, has_own, input_of};
use super::given::listed;
#[cfg(verus_keep_ghost)]
use super::given::some_reads;
#[cfg(verus_keep_ghost)]
use super::having::{
    all_have, has_event, has_some, have_ids, is_owned, keeps_having, keeps_matched,
    lemma_having_rows, may_miss,
};
#[cfg(verus_keep_ghost)]
use super::marked::names_in;
#[cfg(verus_keep_ghost)]
use super::matched::{along, lemma_along_filter, matched};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Ctx, Member};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{Span, key_of, match_value, match_values};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::match_by;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_preorder, preorder};
use super::query::placeholder_names;
#[cfg(verus_keep_ghost)]
use super::sorting::lemma_reads_still;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::{kept, rows::within};

verus! {

/// Whether some inputs are a need of a part: the input of a field or column in it, or those that
/// have a placeholder of it.
pub(super) open spec fn is_need(l: Lowering, part: Part, of: Set<usize>) -> bool {
    ||| exists|i: usize| #[trigger] some_reads(l, preorder(part), i) && of == set![i]
    ||| exists|n: int|
        0 <= n < names_in(preorder(part)).len() && is_held(
            l,
            #[trigger] names_in(preorder(part))[n],
            of,
        )
}

/// Whether some inputs are those that have a placeholder.
pub(super) open spec fn is_held(l: Lowering, x: Text, of: Set<usize>) -> bool {
    l.placeholders.at(x) matches Some(found) && of == found.inputs@.to_set()
}

/// Whether some inputs are one of some needs.
pub(super) open spec fn has_need(needs: Seq<BTreeSet<usize>>, of: Set<usize>) -> bool {
    exists|k: int| 0 <= k < needs.len() && (#[trigger] needs[k])@ == of
}

/// Whether the needs are those of a part.
pub(super) open spec fn needs_told(l: Lowering, part: Part, needs: Seq<BTreeSet<usize>>) -> bool {
    &&& forall|k: int|
        0 <= k < needs.len() ==> btree_set_inv(#[trigger] &needs[k]) && is_need(l, part, needs[k]@)
    &&& forall|of: Set<usize>| #[trigger] is_need(l, part, of) ==> has_need(needs, of)
}

/// Whether a part needs an event that has to be there.
pub(super) open spec fn needs_one(l: Lowering, part: Part) -> bool {
    btree_set_inv(&l.optional) && exists|of: Set<usize>, i: usize| #[trigger]
        is_need(l, part, of) && #[trigger] of.contains(i) && !l.optional@.contains(i)
}

/// Whether an aggregate of a part reads every row: where the condition lets no event be absent,
/// or the part needs one that has to be there.
pub(super) open spec fn reads_every(l: Lowering, part: Part) -> bool {
    leaves_none(l) || needs_one(l, part)
}

/// That is so of a part whatever more is read of the inputs.
pub(super) proof fn lemma_every_grows(was: Lowering, is: Lowering, part: Part)
    requires
        grows(was, is),
    ensures
        reads_every(was, part) == reads_every(is, part),
{
    let all = preorder(part);
    lemma_reads_still(was, is, all);
    let names = names_in(all);
    assert forall|of: Set<usize>| is_need(was, part, of) implies #[trigger] is_need(
        is,
        part,
        of,
    ) by {
        if exists|i: usize| #[trigger] some_reads(was, all, i) && of == set![i] {
            let i = choose|i: usize| #[trigger] some_reads(was, all, i) && of == set![i];
            assert(some_reads(is, all, i));
        } else {
            let n = choose|n: int| 0 <= n < names.len() && is_held(was, #[trigger] names[n], of);
            assert(is_held(is, names[n], of));
        }
    }
    assert forall|of: Set<usize>| is_need(is, part, of) implies #[trigger] is_need(
        was,
        part,
        of,
    ) by {
        if exists|i: usize| #[trigger] some_reads(is, all, i) && of == set![i] {
            let i = choose|i: usize| #[trigger] some_reads(is, all, i) && of == set![i];
            assert(some_reads(was, all, i));
        } else {
            let n = choose|n: int| 0 <= n < names.len() && is_held(is, #[trigger] names[n], of);
            assert(is_held(was, names[n], of));
        }
    }
    if needs_one(was, part) {
        let (of, i) = choose|of: Set<usize>, i: usize| #[trigger]
            is_need(was, part, of) && #[trigger] of.contains(i) && !was.optional@.contains(i);
        assert(is_need(is, part, of) && of.contains(i));
    }
    if needs_one(is, part) {
        let (of, i) = choose|of: Set<usize>, i: usize| #[trigger]
            is_need(is, part, of) && #[trigger] of.contains(i) && !(is.optional@.contains(i));
        assert(is_need(was, part, of) && of.contains(i));
    }
}

/// Whether there is a thing of `match` at a place, and it is a field or a variable.
pub(super) open spec fn is_matched(query: Query, c: int, b: int) -> bool {
    &&& 0 <= c < query.matched@.len()
    &&& 0 <= b < query.matched@[c].by@.len()
    &&& query.matched@[c].by@[b].is is Variable || query.matched@[c].by@[b].is is Field
}

/// The thing at that place.
pub(super) open spec fn matched_at(query: Query, c: int, b: int) -> Part {
    query.matched@[c].by@[b]
}

/// Whether the needs of the things of `match` before a place are among some.
spec fn has_before(
    l: Lowering,
    query: Query,
    needs: Seq<BTreeSet<usize>>,
    (c, b): (int, int),
) -> bool {
    forall|i: int, k: int, of: Set<usize>|
        #![trigger is_need(l, matched_at(query, i, k), of)]
        is_matched(query, i, k) && (i < c || i == c && k < b) && is_need(
            l,
            matched_at(query, i, k),
            of,
        ) ==> has_need(needs, of)
}

/// Whether each of some needs is one of a thing of `match`.
spec fn all_matched(l: Lowering, query: Query, needs: Seq<BTreeSet<usize>>) -> bool {
    forall|n: int|
        0 <= n < needs.len() ==> btree_set_inv(#[trigger] &needs[n]) && exists|i: int, k: int|
         #[trigger]
            is_matched(query, i, k) && is_need(l, matched_at(query, i, k), needs[n]@)
}

/// Whether the needs are those of the things of `match`.
pub(super) closed spec fn are_needs(
    l: Lowering,
    query: Query,
    needs: Seq<BTreeSet<usize>>,
) -> bool {
    all_matched(l, query, needs) && has_before(l, query, needs, (query.matched@.len() as int, 0))
}

/// Whether the lowering found what a thing of `match` names: the input of a field's event, and
/// inputs that have a variable.
pub(super) open spec fn finds_matched(l: Lowering, part: Part) -> bool {
    match part.is {
        Kind::Field(path) => input_of(l, path.of@) matches Some(i) && 0 <= i <= usize::MAX && i
            < l.inputs@.len() && l.inputs@[i].var@ == path.of@,
        Kind::Variable(x) => l.placeholders.at(x@) matches Some(found) && found.inputs@.len() > 0
            && forall|i: usize| #[trigger] found.inputs@.contains(i) ==> i < l.inputs@.len(),
        _ => false,
    }
}

/// The inputs that it needs an event of.
spec fn need_at(l: Lowering, part: Part) -> Set<usize> {
    match part.is {
        Kind::Field(path) => set![input_of(l, path.of@)->0 as usize],
        Kind::Variable(x) => l.placeholders.at(x@)->0.inputs@.to_set(),
        _ => Set::empty(),
    }
}

/// A thing of `match` has just one need.
proof fn lemma_need_at(l: Lowering, part: Part, of: Set<usize>)
    requires
        finds_matched(l, part),
    ensures
        is_need(l, part, of) <==> of == need_at(l, part),
{
    lemma_preorder(part);
    assert(children(part) =~= Seq::empty());
    let all = preorder(part);
    assert(all =~= seq![part]);
    reveal_with_fuel(names_in, 2);
    assert(all.drop_last() =~= Seq::empty());
    assert(all[0] == part);
    match part.is {
        Kind::Field(path) => {
            let i = input_of(l, path.of@)->0 as usize;
            assert(some_reads(l, all, i));
        },
        Kind::Variable(x) => {
            assert(names_in(all) =~= seq![x@]);
            assert(is_held(l, names_in(all)[0], need_at(l, part)));
            assert forall|i: usize| !#[trigger] some_reads(l, all, i) by {}
        },
        _ => {},
    }
}

/// One need more.
proof fn lemma_need_more(had: Seq<BTreeSet<usize>>, more: Seq<BTreeSet<usize>>)
    ensures
        forall|of: Set<usize>| #[trigger] has_need(had, of) ==> has_need(had + more, of),
        forall|of: Set<usize>| #[trigger] has_need(more, of) ==> has_need(had + more, of),
{
    let all = had + more;
    assert forall|of: Set<usize>| #[trigger] has_need(had, of) implies has_need(all, of) by {
        let k = choose|k: int| 0 <= k < had.len() && (#[trigger] had[k])@ == of;
        assert(all[k] == had[k]);
    }
    assert forall|of: Set<usize>| #[trigger] has_need(more, of) implies has_need(all, of) by {
        let k = choose|k: int| 0 <= k < more.len() && (#[trigger] more[k])@ == of;
        assert(all[had.len() + k] == more[k]);
    }
}

/// Each need of `match` is of inputs that have an id, where every input has one.
pub(super) proof fn lemma_needs_owned(l: Lowering, query: Query, needs: Seq<BTreeSet<usize>>)
    requires
        are_needs(l, query, needs),
        btree_set_inv(&l.optional),
        forall|i: int| 0 <= i < l.inputs@.len() ==> has_own((#[trigger] l.inputs@[i]).source),
        forall|c: int, b: int| #[trigger]
            is_matched(query, c, b) ==> finds_matched(l, matched_at(query, c, b)),
    ensures
        have_ids(l, needs),
{
    assert forall|n: int| 0 <= n < needs.len() implies btree_set_inv(#[trigger] &needs[n])
        && is_owned(l, needs[n]@) by {
        let (c, b) = choose|c: int, b: int| #[trigger]
            is_matched(query, c, b) && is_need(l, matched_at(query, c, b), needs[n]@);
        lemma_need_at(l, matched_at(query, c, b), needs[n]@);
    }
}

/// Whether a row and the rows of the meaning that stand together have the same events: an input
/// has one in the row just if its variable has a pick, one that has to be there has one, and a
/// variable of `match` holds a value just if an input that has it has one.
pub(super) open spec fn same_there(l: Lowering, ctx: Ctx, row: Record, m: Member) -> bool {
    &&& forall|i: usize|
        i < l.inputs@.len() ==> (#[trigger] has_event(l, row, i as int) <==> m.picks.contains_key(
            l.inputs@[i as int].var@,
        ))
    &&& forall|i: usize|
        i < l.inputs@.len() && !#[trigger] l.optional@.contains(i) ==> m.picks.contains_key(
            l.inputs@[i as int].var@,
        )
    &&& forall|b: int|
        0 <= b < match_by(ctx.query).len() ==> ((#[trigger] match_by(
            ctx.query,
        )[b]).is matches Kind::Variable(x) ==> (m.held.values.contains_key(x@) <==> exists|i: usize|

            need_of(l, x@).contains(i) && #[trigger] has_event(l, row, i as int)))
}

/// The inputs that have a placeholder.
pub(super) open spec fn need_of(l: Lowering, x: Text) -> Set<usize> {
    l.placeholders.at(x)->0.inputs@.to_set()
}

/// A row has an event for each need of `match` just if the meaning gives a value for each thing
/// of it: "For a match variable value to be returned, at least one event must exist that contains
/// the value."
pub(super) proof fn lemma_match_there(
    l: Lowering,
    ctx: Ctx,
    needs: Seq<BTreeSet<usize>>,
    row: Record,
    m: Member,
)
    requires
        are_needs(l, ctx.query, needs),
        ctx.query.matched@.len() <= 1,
        forall|c: int, b: int| #[trigger]
            is_matched(ctx.query, c, b) ==> finds_matched(l, matched_at(ctx.query, c, b)),
        same_there(l, ctx, row, m),
    ensures
        all_have(l, row, needs) <==> match_values(ctx, m) is Some,
{
    let query = ctx.query;
    let by = match_by(query);
    let found = Seq::new(by.len(), |i: int| match_value(ctx, m, by[i]));
    assert forall|b: int| #[trigger] is_matched(query, 0, b) implies ((may_miss(
        l,
        need_at(l, by[b]),
    ) ==> has_some(l, row, need_at(l, by[b]))) <==> match_value(ctx, m, by[b]) is Some) by {
        let (part, need) = (by[b], need_at(l, by[b]));
        assert(part == matched_at(query, 0, b));
        match part.is {
            Kind::Field(path) => {
                let i = input_of(l, path.of@)->0 as usize;
                assert(need.contains(i));
                assert(has_event(l, row, i as int) <==> m.picks.contains_key(path.of@));
            },
            Kind::Variable(x) => {
                let of = l.placeholders.at(x@)->0.inputs@;
                assert(need == need_of(l, x@));
                assert(need.contains(of[0]));
                if !may_miss(l, need) {
                    let i = choose|i: usize| #[trigger]
                        need.contains(i) && !l.optional@.contains(i);
                    assert(of.contains(i));
                    assert(has_event(l, row, i as int));
                }
            },
            _ => {},
        }
    }
    if all_have(l, row, needs) {
        assert forall|b: int| 0 <= b < found.len() implies (#[trigger] found[b]) is Some by {
            if is_matched(query, 0, b) {
                let need = need_at(l, by[b]);
                lemma_need_at(l, matched_at(query, 0, b), need);
                assert(has_need(needs, need));
                let k = choose|k: int| 0 <= k < needs.len() && (#[trigger] needs[k])@ == need;
                assert(may_miss(l, needs[k]@) ==> has_some(l, row, needs[k]@));
            }
        }
    }
    if match_values(ctx, m) is Some {
        assert forall|k: int|
            0 <= k < needs.len() && may_miss(l, (#[trigger] needs[k])@) implies has_some(
            l,
            row,
            needs[k]@,
        ) by {
            assert(btree_set_inv(&needs[k]));
            let (c, b) = choose|c: int, b: int| #[trigger]
                is_matched(query, c, b) && is_need(l, matched_at(query, c, b), needs[k]@);
            assert(c == 0);
            lemma_need_at(l, matched_at(query, c, b), needs[k]@);
            assert(found[b] is Some);
        }
    }
}

/// The rows that `Lowering::with_match_events` keeps: those with an event for each need of `match`.
pub(super) proof fn lemma_matched_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    l: Lowering,
    query: Query,
    p: means::Plan,
    at: Scope,
    rows: Table,
) -> (r: (Seq<BTreeSet<usize>>, means::Plan, Scope, Table))
    requires
        keeps_matched(j, from, l, query),
        btree_set_inv(&l.optional),
        forall|i: int| 0 <= i < l.inputs@.len() ==> has_own((#[trigger] l.inputs@[i]).source),
        forall|c: int, b: int| #[trigger]
            is_matched(query, c, b) ==> finds_matched(l, matched_at(query, c, b)),
        says_plan(j, p),
        table(w, p, at) == Ok::<Table, Stop>(rows),
    ensures
        are_needs(l, query, r.0),
        says_plan(from, r.1),
        within(r.2, at),
        table(w, r.1, r.2) == Ok::<Table, Stop>(r.3),
        rows == kept(r.3, |row: Record| all_have(l, row, r.0)),
{
    let needs = choose|needs: Seq<BTreeSet<usize>>| #[trigger]
        are_needs(l, query, needs) && keeps_having(j, from, l, needs);
    lemma_needs_owned(l, query, needs);
    let (q, here, all) = lemma_having_rows(w, j, from, l, needs, p, at, rows);
    (needs, q, here, all)
}

/// What `match` needs does not depend on the counts of a lowering.
pub(super) proof fn lemma_needs_counts(
    a: Lowering,
    b: Lowering,
    query: Query,
    needs: Seq<BTreeSet<usize>>,
)
    requires
        a == (Lowering { counts: a.counts, ..b }),
        are_needs(a, query, needs),
    ensures
        are_needs(b, query, needs),
{
    assert forall|part: Part, of: Set<usize>| #[trigger] is_need(a, part, of) implies is_need(
        b,
        part,
        of,
    ) by {
        let all = preorder(part);
        let names = names_in(all);
        if exists|i: usize| #[trigger] some_reads(a, all, i) && of == set![i] {
            let i = choose|i: usize| #[trigger] some_reads(a, all, i) && of == set![i];
            assert(some_reads(b, all, i));
        } else {
            let n = choose|n: int| 0 <= n < names.len() && is_held(a, #[trigger] names[n], of);
            assert(is_held(b, names[n], of));
        }
    }
    assert forall|part: Part, of: Set<usize>| #[trigger] is_need(b, part, of) implies is_need(
        a,
        part,
        of,
    ) by {
        let all = preorder(part);
        let names = names_in(all);
        if exists|i: usize| #[trigger] some_reads(b, all, i) && of == set![i] {
            let i = choose|i: usize| #[trigger] some_reads(b, all, i) && of == set![i];
            assert(some_reads(a, all, i));
        } else {
            let n = choose|n: int| 0 <= n < names.len() && is_held(b, #[trigger] names[n], of);
            assert(is_held(a, names[n], of));
        }
    }
    assert(all_matched(b, query, needs)) by {
        assert forall|n: int| 0 <= n < needs.len() implies btree_set_inv(#[trigger] &needs[n])
            && exists|i: int, k: int| #[trigger]
            is_matched(query, i, k) && is_need(b, matched_at(query, i, k), needs[n]@) by {
            let (i, k) = choose|i: int, k: int| #[trigger]
                is_matched(query, i, k) && is_need(a, matched_at(query, i, k), needs[n]@);
            assert(is_matched(query, i, k) && is_need(b, matched_at(query, i, k), needs[n]@));
        }
    }
}

/// Where the joined rows are the members of the pages, those that are kept for the `group` are the
/// members that the pages group, one for each, as often: those with a value for each thing of
/// `match` (`stages::groups::key_of`).
pub(super) proof fn lemma_kept_members(
    l: Lowering,
    ctx: Ctx,
    needs: Seq<BTreeSet<usize>>,
    rows: Table,
    members: Seq<Member>,
    is: spec_fn(Tuple, Member) -> bool,
)
    requires
        are_needs(l, ctx.query, needs),
        ctx.query.matched@.len() <= 1,
        forall|c: int, b: int| #[trigger]
            is_matched(ctx.query, c, b) ==> finds_matched(l, matched_at(ctx.query, c, b)),
        matched(rows, members, is),
        forall|t: Tuple, m: Member| #[trigger] is(t, m) ==> same_there(l, ctx, t.row, m),
    ensures
        matched(
            kept(rows, |row: Record| all_have(l, row, needs)),
            members.filter(|m: Member| match_values(ctx, m) is Some),
            is,
        ),
        forall|span: Option<Span>, m: Member|
            match_by(ctx.query).len() > 0 ==> (#[trigger] key_of(ctx, span, m) is Some
                <==> match_values(ctx, m) is Some),
{
    let has = |row: Record| all_have(l, row, needs);
    let (f, g) = (|t: Tuple| has(t.row), |m: Member| match_values(ctx, m) is Some);
    let ys = choose|ys: Seq<Member>| #[trigger]
        along(rows, ys, is) && ys.to_multiset() == members.to_multiset();
    assert forall|i: int| 0 <= i < rows.len() implies f(#[trigger] rows[i]) == g(ys[i]) by {
        assert(is(rows[i], ys[i]));
        lemma_match_there(l, ctx, needs, rows[i].row, ys[i]);
    }
    lemma_along_filter(rows, ys, is, f, g);
    lemma_filter_permuted(ys, members, g);
    assert(kept(rows, has) == rows.filter(f));
}

} // verus!

/// The set of some inputs.
#[verus_spec(r =>
    ensures
        btree_set_inv(&r),
        r@ == of@.to_set(),
)]
fn set_of(of: &[usize]) -> BTreeSet<usize> {
    proof! {
        broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
            reveal(vstd::laws_cmp::obeys_cmp_ord);
        }
    }
    let mut all = BTreeSet::new();
    let mut i = 0;
    proof! { assert(all@ =~= of@.take(0).to_set()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            btree_set_inv(&all),
            all@ == of@.take(i as int).to_set(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
            assert(vstd::laws_cmp::obeys_cmp_concrete_eq::<usize>()) by {
                reveal(vstd::laws_cmp::obeys_cmp_ord);
            }
        }
        proof_decl! { let ghost had = all@; }
        all.insert(of[i]);
        proof! {
            let (was, now) = (of@.take(i as int), of@.take(i + 1));
            assert(now =~= was.push(of@[i as int]));
            assert(all@ =~= now.to_set()) by {
                assert forall|x: usize| #[trigger] now.to_set().contains(x) == had.insert(of@[i as int]).contains(x) by {
                    if was.contains(x) {
                        let k = was.index_of(x);
                        assert(now[k] == x);
                    }
                    assert(now[i as int] == of@[i as int]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(of@.take(i as int) =~= of@); }
    all
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The inputs that a part has to have an event of to have a value, one of each
    /// set: that of a field, and any that has the variable.
    #[verus_spec(r =>
        ensures
            needs_told(*self, *part, r@),
    )]
    pub(super) fn needs_of(&self, part: &Part) -> Vec<BTreeSet<usize>> {
        let read = self.fields_of(part);
        let fields = listed(&read);
        let mut needs: Vec<BTreeSet<usize>> = Vec::new();
        proof_decl! { let ghost all = preorder(*part); }
        proof! {
            assert forall|i: usize| #[trigger] fields@.contains(i) <==> some_reads(*self, all, i) by {
                assert(read@.contains(i) == fields@.contains(i));
            }
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= fields@.len(),
                all == preorder(*part),
                forall|i: usize| #[trigger] fields@.contains(i) <==> some_reads(*self, all, i),
                forall|n: int| 0 <= n < needs@.len() ==> btree_set_inv(#[trigger] &needs@[n]) && is_need(*self, *part, needs@[n]@),
                forall|n: int| 0 <= n < k ==> has_need(needs@, set![#[trigger] fields@[n]]),
            decreases fields@.len() - k,
        ))]
        while k < fields.len() {
            proof_decl! { let ghost had = needs@; }
            let one = vec![fields[k]];
            let need = set_of(one.as_slice());
            proof! {
                assert(need@ =~= set![fields@[k as int]]) by {
                    assert(one@[0] == fields@[k as int]);
                }
                assert(fields@.contains(fields@[k as int]));
                assert(some_reads(*self, all, fields@[k as int]));
                assert(is_need(*self, *part, need@));
            }
            needs.push(need);
            proof! {
                lemma_need_more(had, seq![need]);
                assert(needs@ =~= had + seq![need]);
                assert(seq![need][0] == need);
                assert(has_need(seq![need], need@));
            }
            k += 1;
        }
        proof! {
            assert forall|i: usize| #[trigger] some_reads(*self, all, i) implies has_need(needs@, set![i]) by {
                assert(fields@.contains(i));
                let n = fields@.index_of(i);
                assert(has_need(needs@, set![fields@[n]]));
            }
        }
        let names = placeholder_names(part);
        proof_decl! { let ghost said = names_in(all); }
        proof! {
            assert(names@.map_values(|name: String| name@).len() == names@.len());
            assert forall|n: int| 0 <= n < names@.len() implies (#[trigger] names@[n])@ == said[n] by {
                assert(names@.map_values(|name: String| name@)[n] == names@[n]@);
            }
        }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= names@.len(),
                all == preorder(*part),
                said == names_in(all),
                said.len() == names@.len(),
                forall|n: int| 0 <= n < names@.len() ==> (#[trigger] names@[n])@ == said[n],
                forall|k: int| 0 <= k < needs@.len() ==> btree_set_inv(#[trigger] &needs@[k]) && is_need(*self, *part, needs@[k]@),
                forall|i: usize| #[trigger] some_reads(*self, all, i) ==> has_need(needs@, set![i]),
                forall|k: int, of: Set<usize>| 0 <= k < n && #[trigger] is_held(*self, said[k], of) ==> has_need(needs@, of),
            decreases names@.len() - n,
        ))]
        while n < names.len() {
            proof_decl! { let ghost had = needs@; }
            if let Some(found) = self.placeholders.get(names[n].as_str()) {
                let need = set_of(found.inputs.as_slice());
                proof! {
                    assert(is_held(*self, said[n as int], need@));
                    assert(is_need(*self, *part, need@));
                }
                needs.push(need);
                proof! {
                    lemma_need_more(had, seq![need]);
                    assert(needs@ =~= had + seq![need]);
                    assert(seq![need][0] == need);
                    assert(has_need(seq![need], need@));
                }
            }
            n += 1;
        }
        needs
    }

    /// Whether some needs of a part have one of an event that has to be there.
    #[verus_spec(r =>
        ensures
            forall|part: Part| #[trigger] needs_told(*self, part, needs@) && needs_one(*self, part) ==> r,
    )]
    pub(super) fn has_to_read(&self, needs: &[BTreeSet<usize>]) -> bool {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= needs@.len(),
                btree_set_inv(&self.optional) ==> forall|k: int, i: usize| 0 <= k < n && btree_set_inv(&needs@[k])
                    && #[trigger] needs@[k]@.contains(i) ==> self.optional@.contains(i),
            decreases needs@.len() - n,
        ))]
        while n < needs.len() {
            let one = listed(&needs[n]);
            if !self.may_lack(&one) {
                return true;
            }
            proof! {
                if btree_set_inv(&self.optional) && btree_set_inv(&needs@[n as int]) {
                    assert forall|i: usize| #[trigger] needs@[n as int]@.contains(i) implies self.optional@.contains(i) by {
                        assert(one@.contains(i));
                        let k = one@.index_of(i);
                        assert(self.optional@.contains(one@[k]));
                    }
                }
            }
            n += 1;
        }
        proof! {
            assert forall|part: Part| #[trigger] needs_told(*self, part, needs@) implies !needs_one(*self, part) by {
                if needs_one(*self, part) {
                    let (of, i) = choose|of: Set<usize>, i: usize| #[trigger] is_need(*self, part, of)
                        && #[trigger] of.contains(i) && !self.optional@.contains(i);
                    assert(has_need(needs@, of));
                    let k = choose|k: int| 0 <= k < needs@.len() && (#[trigger] needs@[k])@ == of;
                    assert(needs@[k]@.contains(i));
                }
            }
        }
        false
    }

    /// The inputs that each thing of `match` needs an event of.
    #[verus_spec(r =>
        ensures
            are_needs(*self, *parts, r@),
    )]
    pub(super) fn needed_by_match(&self, parts: &Query) -> Vec<BTreeSet<usize>> {
        let mut needs: Vec<BTreeSet<usize>> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= parts.matched@.len(),
                all_matched(*self, *parts, needs@),
                has_before(*self, *parts, needs@, (c as int, 0)),
            decreases parts.matched@.len() - c,
        ))]
        while c < parts.matched.len() {
            let by = &parts.matched[c].by;
            let mut b = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    c < parts.matched@.len(),
                    *by == parts.matched@[c as int].by,
                    b <= by@.len(),
                    all_matched(*self, *parts, needs@),
                    has_before(*self, *parts, needs@, (c as int, b as int)),
                decreases by@.len() - b,
            ))]
            while b < by.len() {
                proof_decl! { let ghost had = needs@; }
                if matches!(by[b].is, Kind::Variable(_) | Kind::Field(_)) {
                    let mut more = self.needs_of(&by[b]);
                    proof_decl! { let ghost new = more@; }
                    needs.append(&mut more);
                    proof! {
                        lemma_need_more(had, new);
                        assert(needs@ =~= had + new);
                        let part = matched_at(*parts, c as int, b as int);
                        assert(is_matched(*parts, c as int, b as int) && part == by@[b as int]);
                        assert forall|n: int| 0 <= n < needs@.len() implies btree_set_inv(#[trigger] &needs@[n])
                            && exists|i: int, k: int| #[trigger] is_matched(*parts, i, k)
                            && is_need(*self, matched_at(*parts, i, k), needs@[n]@) by {
                            if n < had.len() {
                                assert(needs@[n] == had[n]);
                            } else {
                                assert(needs@[n] == new[n - had.len()]);
                            }
                        }
                    }
                }
                b += 1;
            }
            c += 1;
        }
        needs
    }
}
