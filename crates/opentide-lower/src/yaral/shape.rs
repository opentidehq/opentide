//! How high a plan stands: what keeps a long or deep query inside the nesting
//! that a small stack and a module allow.
//!
//! What is proved: how high a chain of arithmetic stands ([`reached`]), how high a plan does
//! ([`is_tall`]), and what is made of a plan with some filters ([`filtered`]) and with some
//! columns set ([`mapped`]), of which `sifted` says what the rows are,
//! and whether a term reads a column.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::starts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Call, Kind, Part};
use vstd::prelude::*;

use super::NEST;
#[cfg(verus_keep_ghost)]
use super::conditions::{is_sifted, lemma_sifts_filtered, tests_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes::is_aggregate;
#[cfg(verus_keep_ghost)]
use super::meaning::{aggregated, asked_there, call_storeys, reach, reach_under};
use super::parts::under;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, pointed};
#[cfg(verus_keep_ghost)]
use super::sifted::{
    is_all, lemma_dressed_sieve, lemma_pair_name, lemma_turn, reads_name, sets_turned, sieves,
    sifted, sifts, unread,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Json, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_box_keys, lemma_box_node};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, each_says, lemma_dressed, pair, says, says_plan};
use crate::words::BoxRows;

/// The most filters or columns in a row before they are written as one, so
/// that a long section does not nest a plan past what a module may.
#[verus_verify]
pub(super) const APART: usize = 8;

/// The most objects above one another in a plan: its nodes, predicates and
/// terms together. The check of a module takes stack for each, and on a stack
/// of 1 MB a debug build fails a little above this. A module that nests past it
/// is written as a box.
#[verus_verify]
pub(super) const TALL: usize = 30;

/// The most inputs whose joins are written. Each takes at least one level.
#[verus_verify]
pub(super) const INPUTS: usize = TALL;

verus! {

/// Whether a plan is one box: nothing is said of its rows.
pub(super) open spec fn is_a_box(j: formal::Json) -> bool {
    exists|m: formal::Json| #[trigger]
        dressed(j, m) && get(m, "node"@) == Some(formal::Json::Str("box"@))
}

} // verus!

/// A box that stands for the whole of a query, of what nothing here has.
#[verus_spec(r =>
    ensures
        is_a_box(r.formal()),
)]
pub(super) fn whole_box(name: &str, what: &str, at: ByteSpan) -> Plan {
    let of = Boxed::new(name, Why::Unsupported, vec![Argument::Of(Term::text(what))]);
    proof_decl! { let ghost boxed = of; }
    let made = Plan::boxed(of, Vec::new(), BoxRows::Any);
    proof_decl! { let ghost node = made.formal(); }
    let r = made.at(at, &[]);
    proof! {
        let (inputs, rows) = (each(Seq::<Plan>::empty()), BoxRows::Any.formal());
        let members = boxed.says().insert(1, ("inputs"@, inputs)).push(("rows"@, rows));
        assert(each(Seq::<Plan>::empty()) =~= each::<Plan>(Seq::empty()));
        assert(members + Seq::<(Text, formal::Json)>::empty() =~= members);
        lemma_box_keys(boxed);
        lemma_box_node(boxed.says(), inputs, rows, None, node);
        assert(dressed(r.formal(), node));
    }
    r
}

/// The whole query as a box, where its plan would nest too far.
#[verus_spec(r =>
    ensures
        is_a_box(r.formal()),
)]
pub(super) fn too_tall(at: ByteSpan) -> Plan {
    whole_box("yaral.nesting", "a plan that nests this deeply", at)
}

verus! {

/// How many objects of a JSON value are above one another, itself counted: a list adds none.
pub(super) open spec fn tall(j: formal::Json) -> nat
    decreases j,
{
    match j {
        formal::Json::Object(of) => 1 + tallest_under(of),
        formal::Json::List(of) => tallest_of(of),
        _ => 0,
    }
}

/// The height of the tallest of some items.
pub(super) open spec fn tallest_of(of: Seq<formal::Json>) -> nat
    decreases of,
{
    if of.len() == 0 {
        0
    } else {
        higher(tallest_of(of.drop_last()), tall(of.last()))
    }
}

/// The height of the tallest value of some members.
pub(super) open spec fn tallest_under(of: Seq<(Text, formal::Json)>) -> nat
    decreases of,
{
    if of.len() == 0 {
        0
    } else {
        higher(tallest_under(of.drop_last()), tall(of.last().1))
    }
}

pub(super) open spec fn higher(a: nat, b: nat) -> nat {
    if a >= b {
        a
    } else {
        b
    }
}

/// A height, no more than a `usize` holds.
pub(super) open spec fn capped(n: nat) -> nat {
    if n > usize::MAX {
        usize::MAX as nat
    } else {
        n
    }
}

/// What a value that stands `high` objects down adds to the height of the whole.
spec fn reaches(high: nat, deep: nat) -> nat {
    if deep == 0 {
        0
    } else {
        capped((high - 1 + deep) as nat)
    }
}

/// The most that any draft still to be looked at adds.
spec fn waiting(todo: Seq<(&Json, usize)>) -> nat
    decreases todo.len(),
{
    if todo.len() == 0 {
        0
    } else {
        higher(waiting(todo.drop_last()), reaches(todo.last().1 as nat, tall(json(*todo.last().0))))
    }
}

/// How many values a value has in it, itself counted.
spec fn size(j: formal::Json) -> nat
    decreases j,
{
    match j {
        formal::Json::Object(of) => 1 + sizes_under(of),
        formal::Json::List(of) => 1 + sizes_of(of),
        _ => 1,
    }
}

spec fn sizes_of(of: Seq<formal::Json>) -> nat
    decreases of,
{
    if of.len() == 0 {
        0
    } else {
        sizes_of(of.drop_last()) + size(of.last())
    }
}

spec fn sizes_under(of: Seq<(Text, formal::Json)>) -> nat
    decreases of,
{
    if of.len() == 0 {
        0
    } else {
        sizes_under(of.drop_last()) + size(of.last().1)
    }
}

spec fn unseen(todo: Seq<(&Json, usize)>) -> nat
    decreases todo.len(),
{
    if todo.len() == 0 {
        0
    } else {
        unseen(todo.drop_last()) + size(json(*todo.last().0))
    }
}

proof fn lemma_one_more(todo: Seq<(&Json, usize)>, one: (&Json, usize))
    ensures
        waiting(todo.push(one)) == higher(waiting(todo), reaches(one.1 as nat, tall(json(*one.0)))),
        unseen(todo.push(one)) == unseen(todo) + size(json(*one.0)),
{
    assert(todo.push(one).drop_last() =~= todo);
}

} // verus!
/// Whether a plan nests past what a module may.
#[verus_spec(r =>
    ensures
        r == (tall(plan.formal()) > TALL),
)]
pub(super) fn is_tall(plan: &Plan) -> bool {
    height(plan.draft()) > TALL
}

/// How many objects of a draft are above one another, counted without
/// recursion.
#[verus_spec(r =>
    ensures
        r == capped(tall(json(*draft))),
)]
pub(super) fn height(draft: &Json) -> usize {
    let mut todo: Vec<(&Json, usize)> = vec![(draft, 1)];
    let mut most = 0;
    proof! {
        assert(todo@ =~= Seq::<(&Json, usize)>::empty().push((draft, 1usize)));
        lemma_one_more(Seq::empty(), (draft, 1usize));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            higher(most as nat, waiting(todo@)) == capped(tall(json(*draft))),
            forall|k: int| 0 <= k < todo@.len() ==> (#[trigger] todo@[k]).1 >= 1,
        ensures
            todo@.len() == 0,
            higher(most as nat, waiting(todo@)) == capped(tall(json(*draft))),
        decreases unseen(todo@),
    ))]
    while let Some((one, high)) = todo.pop() {
        proof_decl! { let ghost rest = todo@; }
        proof! {
            assert(rest.push((one, high)).drop_last() =~= rest);
        }
        match &one.kind {
            opentide_mir::Kind::Object(members) => {
                most = most.max(high);
                let under = high.saturating_add(1);
                let mut i = 0;
                proof_decl! { let ghost of = json(*one)->Object_0; }
                proof! { assert(of.take(0) =~= Seq::empty()); }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= members@.len(),
                        of.len() == members@.len(),
                        forall|k: int| 0 <= k < of.len() ==> (#[trigger] of[k]).1 == json(members@[k].1),
                        under >= 1,
                        waiting(todo@) == higher(waiting(rest), reaches(under as nat, tallest_under(of.take(i as int)))),
                        unseen(todo@) == unseen(rest) + sizes_under(of.take(i as int)),
                        forall|k: int| 0 <= k < todo@.len() ==> (#[trigger] todo@[k]).1 >= 1,
                    decreases members@.len() - i,
                ))]
                while i < members.len() {
                    proof! {
                        assert(of.take(i + 1).drop_last() =~= of.take(i as int));
                        assert(of.take(i + 1).last() == of[i as int]);
                        lemma_one_more(todo@, (&members@[i as int].1, under));
                    }
                    todo.push((&members[i].1, under));
                    i += 1;
                }
                proof! { assert(of.take(i as int) =~= of); }
            }
            opentide_mir::Kind::List(items) => {
                let mut i = 0;
                proof_decl! { let ghost of = json(*one)->List_0; }
                proof! { assert(of.take(0) =~= Seq::empty()); }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= items@.len(),
                        of.len() == items@.len(),
                        forall|k: int| 0 <= k < of.len() ==> #[trigger] of[k] == json(items@[k]),
                        high >= 1,
                        waiting(todo@) == higher(waiting(rest), reaches(high as nat, tallest_of(of.take(i as int)))),
                        unseen(todo@) == unseen(rest) + sizes_of(of.take(i as int)),
                        forall|k: int| 0 <= k < todo@.len() ==> (#[trigger] todo@[k]).1 >= 1,
                    decreases items@.len() - i,
                ))]
                while i < items.len() {
                    proof! {
                        assert(of.take(i + 1).drop_last() =~= of.take(i as int));
                        assert(of.take(i + 1).last() == of[i as int]);
                        lemma_one_more(todo@, (&items@[i as int], high));
                    }
                    todo.push((&items[i], high));
                    i += 1;
                }
                proof! { assert(of.take(i as int) =~= of); }
            }
            _ => {}
        }
    }
    most
}

/// The stages [`filtered`] makes of conditions written at these places: one
/// for each, or one for all where they are too many to stand apart.
///
/// Proved: places that are not too many come back as they are, in their order, and more of them as
/// one place. Which place that is is [`hull`]'s, which says nothing of it.
#[verus_spec(r =>
    ensures
        written@.len() <= APART ==> r@ == written@,
        written@.len() > APART ==> r@.len() == 1,
)]
pub(super) fn stages(written: Vec<ByteSpan>) -> Vec<ByteSpan> {
    if written.len() > APART {
        vec![hull(written.as_slice())]
    } else {
        written
    }
}

/// From where the first of some places starts to where the last ends.
// unproved(no-promise): it says where the query writes a part, which no value depends on
#[verus_verify]
fn hull(places: &[ByteSpan]) -> ByteSpan {
    let mut out: Option<ByteSpan> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= places@.len(),
        decreases places@.len() - i,
    ))]
    while i < places.len() {
        let at = places[i];
        out = Some(match out {
            Some(so) => ByteSpan {
                start: if at.start < so.start {
                    at.start
                } else {
                    so.start
                },
                end: if at.end > so.end { at.end } else { so.end },
            },
            None => at,
        });
        i += 1;
    }
    out.unwrap_or(ByteSpan { start: 0, end: 0 })
}

/// The filters in the order they are written, or their `and` where there are
/// many.
#[verus_spec(r =>
    ensures
        sifted(r.formal(), plan.formal(), tests_of(filters@)),
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> is_sifted(plan.formal(), filters@, p),
)]
pub(super) fn filtered(plan: Plan, filters: Vec<(Predicate, ByteSpan)>) -> Plan {
    proof_decl! {
        let ghost from = plan.formal();
        let ghost tests = tests_of(filters@);
    }
    if filters.len() > APART {
        let mut places = Vec::new();
        let mut all: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= filters@.len(),
                all@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).formal() == filters@[k].0.formal(),
            decreases filters@.len() - i,
        ))]
        while i < filters.len() {
            let (filter, at) = &filters[i];
            places.push(*at);
            all.push(filter.again());
            i += 1;
        }
        let at = hull(places.as_slice());
        proof_decl! { let ghost each = all@; }
        let one = Predicate::all(all);
        proof_decl! { let ghost bare_test = one; }
        let test = one.at(at, &[]);
        proof_decl! { let ghost whole = test; }
        let made = plan.filter(test);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(at, &[]);
        proof! {
            assert(is_all(whole, tests)) by {
                assert forall|p: means::Predicate| #[trigger] says(whole.formal(), p) implies (
                    p matches means::Predicate::All(ps) && each_says(tests, ps)) by {
                    lemma_dressed(whole.formal(), bare_test.formal(), p);
                    let ps = p->All_0;
                    assert forall|k: int| 0 <= k < tests.len() implies says((#[trigger] tests[k]).formal(), ps[k]) by {
                        assert(says(each[k].formal(), ps[k]));
                    }
                }
            }
            assert(sieves(bare, from, whole.formal()));
            lemma_dressed_sieve(r.formal(), bare, from, whole.formal());
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies is_sifted(from, filters@, p) by {
                assert(sieves(r.formal(), from, whole.formal()));
            }
        }
        return r;
    }
    let mut plan = plan;
    let mut i = 0;
    proof! { assert(tests.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= filters@.len(),
            tests == tests_of(filters@),
            sifts(plan.formal(), from, tests.take(i as int)),
        decreases filters@.len() - i,
    ))]
    while i < filters.len() {
        let (filter, at) = &filters[i];
        proof_decl! { let ghost before = plan.formal(); }
        let made = plan.filter(filter.again());
        proof_decl! { let ghost bare = made.formal(); }
        plan = made.at(*at, &[]);
        proof! {
            let some = tests.take(i + 1);
            assert(some.last() == filters@[i as int].0);
            assert(some.drop_last() =~= tests.take(i as int));
            assert(sieves(bare, before, some.last().formal()));
            lemma_dressed_sieve(plan.formal(), bare, before, some.last().formal());
        }
        i += 1;
    }
    proof! {
        assert(tests.take(i as int) =~= tests);
        assert forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) implies is_sifted(from, filters@, p) by {
            lemma_sifts_filtered(plan.formal(), from, filters@, p);
        }
    }
    plan
}

/// The columns, each in the order it is written: one `map` for those that read
/// none of each other.
#[verus_spec(r =>
    ensures
        sets_turned(r.formal(), plan.formal(), columns@.map_values(|c: (String, Term, ByteSpan)| (c.0, c.1))),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")
)]
pub(super) fn mapped(plan: Plan, columns: Vec<(String, Term, ByteSpan)>) -> Plan {
    proof_decl! {
        let ghost from = plan.formal();
        let ghost all = columns@.map_values(|c: (String, Term, ByteSpan)| (c.0, c.1));
        let ghost mut b: int = 0;
    }
    let mut plan = plan;
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut first: Option<ByteSpan> = None;
    let mut i = 0;
    proof! { assert(all.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= b <= i <= columns@.len(),
            b < i || i == 0,
            first is Some <==> i > 0,
            all == columns@.map_values(|c: (String, Term, ByteSpan)| (c.0, c.1)),
            set@.len() == i - b,
            forall|k: int| 0 <= k < set@.len() ==> pair(#[trigger] set@[k]) == pair(all[b + k]),
            unread(all.take(i as int), b),
            sets_turned(plan.formal(), from, all.take(b)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let (name, term, at) = &columns[i];
        let depends = reads_one(set.as_slice(), name.as_str(), term);
        if depends {
            if let Some(at) = first {
                proof_decl! { let ghost (before, given) = (plan.formal(), set@); }
                plan = plan.map(set).at(at, &[]);
                set = Vec::new();
                first = None;
                proof! {
                    lemma_turn(plan.formal(), before, from, all, b, i as int, given);
                    b = i as int;
                }
            }
        }
        if first.is_none() {
            first = Some(*at);
        }
        proof! {
            let next = all.take(i + 1);
            assert forall|c: int, k: int| b <= c < k < next.len() implies !#[trigger] reads_name(
                next[k].1.formal(), next[c].0@) by {
                if k < i {
                    let now = all.take(i as int);
                    assert(now[k] == next[k] && now[c] == next[c]);
                    assert(!reads_name(now[k].1.formal(), now[c].0@));
                } else {
                    assert(pair(set@[c - b]) == pair(all[c]));
                    lemma_pair_name(set@[c - b], all[c]);
                }
            }
        }
        set.push((name.clone(), term.again()));
        i += 1;
    }
    match first {
        Some(at) => {
            proof_decl! { let ghost (before, given) = (plan.formal(), set@); }
            let r = plan.map(set).at(at, &[]);
            proof! {
                lemma_turn(r.formal(), before, from, all, b, i as int, given);
                assert(all.take(i as int) =~= all);
            }
            r
        }
        None => {
            proof! { assert(all.take(0) =~= all); }
            plan
        }
    }
}

/// Whether a term reads one of some columns, or has the name of one.
#[verus_spec(r =>
    ensures
        r ==> set@.len() > 0,
        !r ==> forall|k: int| 0 <= k < set@.len() ==> !#[trigger] reads_name(term.formal(), set@[k].0@),
)]
fn reads_one(set: &[(String, Term)], name: &str, term: &Term) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            forall|k: int| 0 <= k < i ==> !#[trigger] reads_name(term.formal(), set@[k].0@),
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        if set[i].0.as_str() == name || reads(term, set[i].0.as_str()) {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether a JSON value reads the column of this name: some object in it has `field` with that
/// text.
pub(super) open spec fn reads_field(j: formal::Json, name: Text) -> bool
    decreases j,
{
    match j {
        formal::Json::Object(of) => some_member_reads(of, name),
        formal::Json::List(of) => some_item_reads(of, name),
        _ => false,
    }
}

/// Whether some of the items does.
pub(super) open spec fn some_item_reads(of: Seq<formal::Json>, name: Text) -> bool
    decreases of,
{
    of.len() > 0 && (some_item_reads(of.drop_last(), name) || reads_field(of.last(), name))
}

/// Whether some of the members is that `field`, or has a value that reads the column.
pub(super) open spec fn some_member_reads(of: Seq<(Text, formal::Json)>, name: Text) -> bool
    decreases of,
{
    of.len() > 0 && (some_member_reads(of.drop_last(), name) || is_the_field(of.last(), name)
        || reads_field(of.last().1, name))
}

/// Whether a member says that the column of this name is read.
pub(super) open spec fn is_the_field(member: (Text, formal::Json), name: Text) -> bool {
    member.0 == "field"@ && member.1 == formal::Json::Str(name)
}

spec fn some_waiting_reads(todo: Seq<&Json>, name: Text) -> bool
    decreases todo.len(),
{
    todo.len() > 0 && (some_waiting_reads(todo.drop_last(), name) || reads_field(
        json(*todo.last()),
        name,
    ))
}

spec fn left(todo: Seq<&Json>) -> nat
    decreases todo.len(),
{
    if todo.len() == 0 {
        0
    } else {
        left(todo.drop_last()) + size(json(*todo.last()))
    }
}

proof fn lemma_one_waits(todo: Seq<&Json>, one: &Json, name: Text)
    ensures
        some_waiting_reads(todo.push(one), name) == (some_waiting_reads(todo, name) || reads_field(
            json(*one),
            name,
        )),
        left(todo.push(one)) == left(todo) + size(json(*one)),
{
    assert(todo.push(one).drop_last() =~= todo);
}

proof fn lemma_the_field_is_read(of: Seq<(Text, formal::Json)>, i: int, name: Text)
    requires
        0 <= i < of.len(),
        is_the_field(of[i], name),
    ensures
        some_member_reads(of, name),
    decreases of.len(),
{
    if i < of.len() - 1 {
        lemma_the_field_is_read(of.drop_last(), i, name);
    }
}

} // verus!
/// Whether a term reads a column of this name.
#[verus_spec(r =>
    ensures
        r == reads_name(term.formal(), name@),
)]
fn reads(term: &Term, name: &str) -> bool {
    let mut todo: Vec<&Json> = vec![term.draft()];
    proof! {
        reveal(reads_name);
        reveal_strlit("field");
        assert(todo@.drop_last() =~= Seq::<&Json>::empty());
        assert(!some_waiting_reads(todo@.drop_last(), name@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            some_waiting_reads(todo@, name@) == reads_field(term.formal(), name@),
        ensures
            todo@.len() == 0,
            some_waiting_reads(todo@, name@) == reads_field(term.formal(), name@),
        decreases left(todo@),
    ))]
    while let Some(one) = todo.pop() {
        proof_decl! { let ghost rest = todo@; }
        proof! { assert(rest.push(one).drop_last() =~= rest); }
        match &one.kind {
            opentide_mir::Kind::Object(members) => {
                let mut i = 0;
                proof_decl! { let ghost of = json(*one)->Object_0; }
                proof! { assert(of.take(0) =~= Seq::empty()); }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= members@.len(),
                        of.len() == members@.len(),
                        forall|k: int| 0 <= k < of.len() ==> (#[trigger] of[k]) == (members@[k].0@, json(members@[k].1)),
                        json(*one) == formal::Json::Object(of),
                        some_waiting_reads(rest.push(one), name@) == reads_field(term.formal(), name@),
                        some_waiting_reads(todo@, name@) == (some_waiting_reads(rest, name@)
                            || some_member_reads(of.take(i as int), name@)),
                        left(todo@) == left(rest) + sizes_under(of.take(i as int)),
                    decreases members@.len() - i,
                ))]
                while i < members.len() {
                    let (key, value) = &members[i];
                    proof! {
                        assert(of.take(i + 1).drop_last() =~= of.take(i as int));
                        assert(of.take(i + 1).last() == of[i as int]);
                        lemma_one_waits(todo@, &members@[i as int].1, name@);
                    }
                    if key.as_str() == "field"
                        && matches!(&value.kind, opentide_mir::Kind::Str(s) if s.as_str() == name)
                    {
                        proof! {
                            reveal(reads_name);
                            lemma_the_field_is_read(of, i as int, name@);
                            lemma_one_waits(rest, one, name@);
                        }
                        return true;
                    }
                    todo.push(value);
                    i += 1;
                }
                proof! {
                    assert(of.take(i as int) =~= of);
                    lemma_one_waits(rest, one, name@);
                }
            }
            opentide_mir::Kind::List(items) => {
                let mut i = 0;
                proof_decl! { let ghost of = json(*one)->List_0; }
                proof! { assert(of.take(0) =~= Seq::empty()); }
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= items@.len(),
                        of.len() == items@.len(),
                        forall|k: int| 0 <= k < of.len() ==> #[trigger] of[k] == json(items@[k]),
                        some_waiting_reads(todo@, name@) == (some_waiting_reads(rest, name@)
                            || some_item_reads(of.take(i as int), name@)),
                        left(todo@) == left(rest) + sizes_of(of.take(i as int)),
                    decreases items@.len() - i,
                ))]
                while i < items.len() {
                    proof! {
                        assert(of.take(i + 1).drop_last() =~= of.take(i as int));
                        assert(of.take(i + 1).last() == of[i as int]);
                        lemma_one_waits(todo@, &items@[i as int], name@);
                    }
                    todo.push(&items[i]);
                    i += 1;
                }
                proof! {
                    assert(of.take(i as int) =~= of);
                    lemma_one_waits(rest, one, name@);
                }
            }
            _ => {
                proof! { lemma_one_waits(rest, one, name@); }
            }
        }
    }
    false
}

/// The operators of a chain from which on it is a box: forty operands are lowered, the
/// first and what follows each operator.
#[verus_verify]
pub(super) const OPERANDS: usize = 40;

/// The most terms above one another in arithmetic. A chain of operators nests
/// one term for each, so a long one is a box of its own, and the rest of the
/// query is lowered.
#[verus_verify]
pub(super) const HIGH: usize = 22;

/// The terms that a function puts above its arguments (`call_storeys`).
#[verus_spec(r =>
    ensures
        r == call_storeys(*call),
        r <= 7,
)]
fn above_arguments(call: &Call) -> usize {
    proof! { reveal(call_storeys); }
    let name = call.name.as_str();
    let one = call.args.len() <= 1;
    if name == "strings.length"
        || name == "strings.to_lower"
        || name == "strings.to_upper"
        || name == "strings.reverse"
        || name == "hash.sha256"
    {
        1
    } else if name == "arrays.index_to_str"
        || name == "arrays.index_to_int"
        || name == "arrays.index_to_float"
        || name == "cast.as_string"
        || name == "strings.coalesce"
        || name == "strings.split"
        || name == "math.ceil"
        || name == "math.floor"
        || name == "math.sqrt"
        || name == "math.pow"
        || name == "re.regex"
        || name == "net.ip_in_range_cidr"
        || name == "strings.contains"
        || name == "timestamp.get_date"
        || name == "timestamp.get_hour"
        || name == "timestamp.get_minute"
        || name == "timestamp.as_unix_seconds"
    {
        3
    } else if name == "arrays.max"
        || (name == "arrays.min" && one)
        || name == "arrays.contains"
        || name == "cast.as_bool"
        || name == "cast.as_float"
        || name == "math.is_increasing"
        || name == "strings.count_substrings"
        || name == "strings.trim"
        || name == "strings.ltrim"
        || name == "strings.rtrim"
    {
        4
    } else if (name == "math.round" && !one)
        || name == "arrays.length"
        || name == "strings.starts_with"
        || name == "strings.ends_with"
        || name == "timestamp.get_day_of_week"
    {
        5
    } else if name == "timestamp.get_week" || name == "arrays.min" {
        6
    } else if name == "timestamp.get_timestamp" {
        7
    } else {
        2
    }
}

/// Whether a function aggregates the rows of a group.
#[verus_spec(r =>
    ensures
        r == is_aggregate(name@),
)]
fn aggregates(name: &str) -> bool {
    name == "count"
        || name == "count_distinct"
        || name == "sum"
        || name == "avg"
        || name == "min"
        || name == "max"
        || name == "stddev"
        || name == "array"
        || name == "array_distinct"
        || name == "earliest"
        || name == "latest"
        || of_window(name)
}

/// Whether a function is one of `window.*`.
#[verus_spec(r =>
    ensures
        r == starts(name@, "window."@),
)]
fn of_window(name: &str) -> bool {
    proof! { reveal_strlit("window."); }
    let r = name.unicode_len() >= 7
        && name.get_char(0) == 'w'
        && name.get_char(1) == 'i'
        && name.get_char(2) == 'n'
        && name.get_char(3) == 'd'
        && name.get_char(4) == 'o'
        && name.get_char(5) == 'w'
        && name.get_char(6) == '.';
    proof! {
        if name@.len() >= 7 {
            let start = name@.take(7);
            assert(start[0] == name@[0] && start[1] == name@[1] && start[2] == name@[2]);
            assert(start[3] == name@[3] && start[4] == name@[4] && start[5] == name@[5]);
            assert(start[6] == name@[6]);
            assert(r ==> start =~= "window."@);
        }
    }
    r
}

/// How many terms a part puts above one another ([`reach`]), counted before it is
/// lowered. It goes no deeper than the lowering does.
#[verus_spec(r =>
    ensures
        r == reach(*part, depth as nat),
        r <= HIGH + 7 * (NEST - depth) || r == 1,
    decreases *part, 1nat,
)]
pub(super) fn reached(part: &Part, depth: u32) -> usize {
    proof! { reveal(aggregated); }
    if depth >= NEST {
        return 1;
    }
    let own = match &part.is {
        Kind::Math(_, rest) if rest.len() >= OPERANDS => return 1,
        Kind::Math(_, rest) => rest.len(),
        Kind::Call(call) if aggregates(&call.name) => return 2,
        Kind::Call(call) => above_arguments(call),
        Kind::Not(_) => 2,
        Kind::In(_, _, right, _) => match &right.is {
            Kind::Column(..) => 6,
            _ => 5,
        },
        _ => 1,
    };
    let own = own + reached_under(part, depth);
    if own > HIGH && matches!(part.is, Kind::Math(..)) {
        1
    } else {
        own
    }
}

/// Whether a part right under a part is a call that the profile has as a test, and stands
/// where a test is asked for.
#[verus_spec(r =>
    requires
        i < children(*part).len(),
        *child == children(*part)[i as int],
    ensures
        r == asked_there(*part, i as int),
)]
fn is_asked_there(part: &Part, child: &Part, i: usize) -> bool {
    proof! { reveal(asked_there); }
    let asked = match &part.is {
        Kind::And(_) | Kind::Or(_) | Kind::Not(_) => true,
        Kind::If(_) => i == 0,
        _ => false,
    };
    if !asked {
        return false;
    }
    match &child.is {
        Kind::Call(call) => {
            let name = call.name.as_str();
            name == "re.regex"
                || name == "net.ip_in_range_cidr"
                || name == "strings.contains"
                || name == "strings.starts_with"
                || name == "strings.ends_with"
                || name == "arrays.contains"
                || name == "cast.as_bool"
                || name == "math.is_increasing"
        }
        _ => false,
    }
}

/// The most that a part right under a part does.
#[verus_spec(r =>
    requires
        depth < NEST,
    ensures
        r == reach_under(*part, depth as nat, children(*part).len()),
        r <= HIGH + 7 * (NEST - depth - 1) || r <= 1,
    decreases *part, 0nat,
)]
pub(super) fn reached_under(part: &Part, depth: u32) -> usize {
    let mut below = Vec::new();
    under(part, &mut below);
    proof! { assert(pointed(below@) =~= children(*part)); }
    let mut most = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            depth < NEST,
            pointed(below@) == children(*part),
            i <= below@.len(),
            most == reach_under(*part, depth as nat, i as nat),
            most <= HIGH + 7 * (NEST - depth - 1) || most <= 1,
        decreases below@.len() - i,
    ))]
    while i < below.len() {
        proof! {
            lemma_child_below(*part, i as int);
            assert(*below@[i as int] == pointed(below@)[i as int]);
        }
        let whole = reached(below[i], depth + 1);
        let one = if whole > 2 && is_asked_there(part, below[i], i) {
            whole - 2
        } else {
            whole
        };
        if one > most {
            most = one;
        }
        i += 1;
    }
    most
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use super::{APART, height, stages};
    use crate::form::{Json, list, object, text};

    #[test]
    fn the_height_of_a_draft_counts_the_objects_above_one_another_through_lists() {
        let leaf = || text("x");
        let one = || object(vec![("a", leaf())]);
        let cases: [(Json, usize); 4] = [
            (leaf(), 0),
            (one(), 1),
            (object(vec![("a", one())]), 2),
            (
                object(vec![("a", list(vec![leaf(), object(vec![("b", one())])]))]),
                3,
            ),
        ];
        for (draft, high) in cases {
            assert_eq!(height(&draft), high);
        }
    }

    #[test]
    fn filters_are_a_stage_each_until_they_are_too_many_to_stand_apart() {
        let written = |n: usize| {
            (0..n)
                .map(|i| ByteSpan::new(2 * i, 2 * i + 1))
                .collect::<Vec<_>>()
        };
        for n in [1, APART] {
            assert_eq!(stages(written(n)), written(n));
        }
        assert_eq!(
            stages(written(APART + 1)),
            [ByteSpan::new(0, 2 * APART + 1)]
        );
    }
}
