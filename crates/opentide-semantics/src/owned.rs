//! From what the terms of a plan ask for to what its nodes read: every key,
//! order, set and aggregate reads only the columns that its own terms ask for.

use vstd::prelude::*;

use crate::aggregate::AggregateOf;
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::equation::{reading, saying, side_of};
#[cfg(verus_keep_ghost)]
use crate::groups_near::*;
#[cfg(verus_keep_ghost)]
use crate::heeds::*;
#[cfg(verus_keep_ghost)]
use crate::joins_near::{both_sides, sides_heed};
#[cfg(verus_keep_ghost)]
use crate::keys::{By, Reads, Sets};
use crate::lineage::Sides;
#[cfg(verus_keep_ghost)]
use crate::lineage::scopes_near;
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
use crate::part::{Part, Parts};
#[cfg(verus_keep_ghost)]
use crate::part::{
    Way, aggregate_own, aggregate_parts, each_aggregate, each_order, each_pair, frame_terms,
    key_terms, maybe_predicate, maybe_term, one_term, order_terms, part_at, parts, set_terms,
    some_terms,
};
use crate::value::*;
#[cfg(verus_keep_ghost)]
use crate::windows_near::{frame_heeds, maybe_heeds};
use crate::words::*;

verus! {

/// What some parts ask of the row, or of the row of a side, those that are
/// plans apart: a plan has rows of its own.
pub open spec fn own_of(of: Parts, side: Option<Text>) -> Columns {
    Columns {
        names: ISet::new(
            |c: Text|
                exists|i: int|
                    0 <= i < of.len() && !((#[trigger] of[i]).0 is Plan) && asks(
                        of[i].0,
                        side,
                    ).names.contains(c),
        ),
        whole: exists|i: int|
            0 <= i < of.len() && !((#[trigger] of[i]).0 is Plan) && asks(of[i].0, side).whole,
    }
}

/// What a part asks by itself, apart from what those in it do.
pub open spec fn itself_asks(of: Part, side: Option<Text>) -> Columns {
    Columns {
        names: ISet::new(|c: Text| crate::demand::asks_itself(of, side, c)),
        whole: crate::demand::asks_whole(of, side),
    }
}

/// A column a part in it asks for, a part does.
proof fn lemma_more_names(of: Part, side: Option<Text>, i: int, c: Text)
    requires
        0 <= i < parts(of).len(),
        !(parts(of)[i].0 is Plan),
        asks(parts(of)[i].0, side).names.contains(c),
    ensures
        asks(of, side).names.contains(c),
{
    hide(parts);
    let next = parts(of)[i].0;
    let way = choose|way: Way| #[trigger]
        part_at(next, way) is Some && on_the_row(next, way) && asks_itself(
            part_at(next, way)->0,
            side,
            c,
        );
    let longer = seq![i as nat] + way;
    assert(longer.skip(1) =~= way);
    assert(part_at(of, longer) == part_at(next, way) && on_the_row(of, longer));
}

/// A part asks for what it does by itself, and what those in it do.
pub proof fn lemma_asks_is(of: Part, side: Option<Text>)
    ensures
        asks(of, side) == itself_asks(of, side).and(own_of(parts(of), side)),
{
    hide(parts);
    crate::demand::lemma_asks_own(of, side);
    let (all, both) = (asks(of, side), itself_asks(of, side).and(own_of(parts(of), side)));
    assert forall|i: int|
        0 <= i < parts(of).len() && !((#[trigger] parts(of)[i]).0 is Plan) implies asks(
        parts(of)[i].0,
        side,
    ).within(all) by {
        crate::demand::lemma_asks_more(of, side, i);
    }
    assert forall|way: Way| #[trigger] part_at(of, way) is Some && on_the_row(of, way) implies {
        ||| part_at(of, way) == Some(of)
        ||| exists|i: int|
            0 <= i < parts(of).len() && !((#[trigger] parts(of)[i]).0 is Plan) && part_at(
                parts(of)[i].0,
                way.skip(1),
            ) == part_at(of, way) && on_the_row(parts(of)[i].0, way.skip(1))
    } by {
        if way.len() > 0 {
            let i = way[0] as int;
            assert(!(parts(of)[i].0 is Plan));
        }
    }
    let own = own_of(parts(of), side);
    assert forall|c: Text| #[trigger] all.names.contains(c) implies both.names.contains(c) by {
        let way = choose|way: Way| #[trigger]
            part_at(of, way) is Some && on_the_row(of, way) && asks_itself(
                part_at(of, way)->0,
                side,
                c,
            );
        if part_at(of, way) != Some(of) {
            let i = choose|i: int|
                0 <= i < parts(of).len() && !((#[trigger] parts(of)[i]).0 is Plan) && part_at(
                    parts(of)[i].0,
                    way.skip(1),
                ) == part_at(of, way) && on_the_row(parts(of)[i].0, way.skip(1));
            assert(asks(parts(of)[i].0, side).names.contains(c));
            assert(own.names.contains(c));
        }
    }
    assert forall|c: Text| #[trigger] both.names.contains(c) implies all.names.contains(c) by {
        if own.names.contains(c) {
            let i = choose|i: int|
                0 <= i < parts(of).len() && !((#[trigger] parts(of)[i]).0 is Plan) && asks(
                    parts(of)[i].0,
                    side,
                ).names.contains(c);
            assert(asks(parts(of)[i].0, side).within(all));
            crate::demand::lemma_asks_more(of, side, i);
            lemma_more_names(of, side, i, c);
        }
    }
    assert(all.names =~= both.names);
}

/// Some parts and one more.
pub proof fn lemma_own_push(of: Parts, more: (Part, Seq<crate::part::Role>), side: Option<Text>)
    ensures
        own_of(of.push(more), side) == own_of(of, side).and(
            if more.0 is Plan {
                Columns::none()
            } else {
                asks(more.0, side)
            },
        ),
{
    hide(asks);
    let all = of.push(more);
    assert(all[of.len() as int] == more);
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] all[i] == of[i] by {}
    let one = if more.0 is Plan {
        Columns::none()
    } else {
        asks(more.0, side)
    };
    let (a, b) = (own_of(all, side), own_of(of, side).and(one));
    assert forall|c: Text| a.names.contains(c) == b.names.contains(c) by {
        if own_of(of, side).names.contains(c) {
            let i = choose|i: int|
                0 <= i < of.len() && !((#[trigger] of[i]).0 is Plan) && asks(
                    of[i].0,
                    side,
                ).names.contains(c);
            assert(all[i] == of[i]);
        }
    }
    assert(a.names =~= b.names);
    if own_of(of, side).whole {
        let i = choose|i: int|
            0 <= i < of.len() && !((#[trigger] of[i]).0 is Plan) && asks(of[i].0, side).whole;
        assert(all[i] == of[i]);
    }
}

/// Whether an order may be any: then it may turn on the whole row.
pub open spec fn may_be_any(order: Choice<Seq<OrderKey>>) -> bool {
    order matches Choice::Open(open) && open.candidates is None
}

/// Whether an aggregate has such an order.
pub open spec fn agg_may_be_any(a: Aggregate) -> bool {
    a.order matches Some(order) && may_be_any(order)
}

/// The whole row, or nothing.
pub open spec fn whole_if(it_is: bool) -> Columns {
    if it_is {
        Columns::all()
    } else {
        Columns::none()
    }
}

/// Whether an order of a node may be any.
pub open spec fn has_any_order(p: Plan) -> bool {
    match p {
        Plan::Group { aggs, .. } => some_agg_any(aggs),
        Plan::Window { order, aggs, .. } => may_be_any(order) || some_agg_any(aggs),
        Plan::Keep { order, .. } => may_be_any(order),
        _ => false,
    }
}

/// Whether one of some aggregates has such an order.
pub open spec fn some_agg_any(of: Seq<Aggregate>) -> bool {
    exists|i: int| 0 <= i < of.len() && agg_may_be_any(#[trigger] of[i])
}

/// What a node reads of each row of its input.
pub open spec fn own_asks(p: Plan) -> Columns {
    own_of(parts(Part::Plan(p)), None).and(whole_if(has_any_order(p)))
}

/// What a join reads of each row of a side: its terms on that side, and what
/// its predicate reads of the side.
pub open spec fn own_on_side(
    on: Seq<(Term, Term)>,
    condition: Option<Predicate>,
    first: bool,
) -> Columns {
    own_of(some_terms(terms_on(on, first)), None).and(
        match condition {
            Some(p) => asks(
                Part::Predicate(p),
                Some(
                    if first {
                        "left"@
                    } else {
                        "right"@
                    },
                ),
            ),
            None => Columns::none(),
        },
    )
}

/// The terms of one side.
pub open spec fn terms_on(on: Seq<(Term, Term)>, first: bool) -> Seq<Term> {
    on.map_values(
        |o: (Term, Term)|
            if first {
                o.0
            } else {
                o.1
            },
    )
}

/// The names of some aggregates.
pub open spec fn names_of_aggs(of: Seq<Aggregate>) -> ISet<Text> {
    ISet::new(|c: Text| exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).name == c)
}

/// What a part asks of the sides.
pub open spec fn own_sides(of: Part) -> Sides {
    |side: Text| asks(of, Some(side))
}

/// Whether a term or a predicate reads the same wherever what it asks for is.
pub open spec fn part_heeds(w: World, of: Part) -> bool {
    match of {
        Part::Term(x) => forall|a: Scope, b: Scope| #[trigger]
            scopes_near(a, b, asks(of, None), own_sides(of)) ==> term(w, x, a) == term(w, x, b),
        Part::Predicate(p) => forall|a: Scope, b: Scope| #[trigger]
            scopes_near(a, b, asks(of, None), own_sides(of)) ==> pred(w, p, a) == pred(w, p, b),
        _ => true,
    }
}

/// Whether each of some parts does, and asks the row for no more than these.
pub closed spec fn parts_heed(w: World, of: Parts, columns: Columns) -> bool {
    forall|i: int|
        0 <= i < of.len() && !((#[trigger] of[i]).0 is Plan) ==> part_heeds(w, of[i].0) && asks(
            of[i].0,
            None,
        ).within(columns)
}

/// Those that do, do with what they ask for.
pub proof fn lemma_parts_heed(w: World, of: Parts)
    requires
        forall|i: int| 0 <= i < of.len() ==> part_heeds(w, (#[trigger] of[i]).0),
    ensures
        parts_heed(w, of, own_of(of, None)),
{
    hide(part_heeds);
    hide(asks);
}

/// `parts_heed` holds of two lots of parts together exactly when it holds of each.
pub broadcast proof fn heed_and(w: World, a: Parts, b: Parts, columns: Columns)
    ensures
        #[trigger] parts_heed(w, a + b, columns) <==> parts_heed(w, a, columns) && parts_heed(
            w,
            b,
            columns,
        ),
{
    hide(part_heeds);
    hide(asks);
    if parts_heed(w, a + b, columns) {
        assert forall|i: int| 0 <= i < a.len() && !((#[trigger] a[i]).0 is Plan) implies part_heeds(
            w,
            a[i].0,
        ) && asks(a[i].0, None).within(columns) by {
            assert((a + b)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() && !((#[trigger] b[i]).0 is Plan) implies part_heeds(
            w,
            b[i].0,
        ) && asks(b[i].0, None).within(columns) by {
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
}

/// Where `parts_heed` holds of the parts of all the lists, it holds of those of each list.
pub proof fn heed_flat(w: World, of: Seq<Parts>, columns: Columns)
    requires
        parts_heed(w, of.flatten(), columns),
    ensures
        forall|i: int| 0 <= i < of.len() ==> parts_heed(w, #[trigger] of[i], columns),
    decreases of.len(),
{
    hide(parts_heed);
    if of.len() > 0 {
        let rest = of.drop_first();
        heed_and(w, of.first(), rest.flatten(), columns);
        heed_flat(w, rest, columns);
        assert forall|i: int| 0 <= i < of.len() implies parts_heed(
            w,
            #[trigger] of[i],
            columns,
        ) by {
            if i > 0 {
                assert(rest[i - 1] == of[i]);
            }
        }
    }
}

/// One of them.
pub proof fn one_heeds(w: World, of: Parts, columns: Columns, i: int)
    requires
        parts_heed(w, of, columns),
        0 <= i < of.len(),
    ensures
        part_heeds(w, of[i].0),
{
    hide(asks);
}

/// What reads some columns reads what it asks for.
pub proof fn heed_least(w: World, of: Parts, columns: Columns)
    requires
        parts_heed(w, of, columns),
    ensures
        parts_heed(w, of, own_of(of, None)),
{
    hide(part_heeds);
    hide(asks);
}

/// One of them alone does too.
pub proof fn heed_one(w: World, of: Parts, one: Parts, columns: Columns, i: int)
    requires
        parts_heed(w, of, columns),
        0 <= i < of.len(),
        one.len() == 1,
        one[0].0 == of[i].0,
    ensures
        parts_heed(w, one, columns),
{
    hide(part_heeds);
    hide(asks);
}

/// Asking for more is no harm.
pub proof fn heed_more(w: World, of: Parts, columns: Columns, more: Columns)
    requires
        parts_heed(w, of, columns),
        columns.within(more),
    ensures
        parts_heed(w, of, more),
{
    hide(part_heeds);
    hide(asks);
}

/// A term of these reads these columns alone.
pub proof fn term_heeds(w: World, of: Parts, columns: Columns, i: int, x: Term)
    requires
        parts_heed(w, of, columns),
        0 <= i < of.len(),
        of[i].0 == Part::Term(x),
    ensures
        heeds(reading(w, x), columns),
{
    hide(asks);
    hide(near);
    reveal(heeds);
    let part = Part::Term(x);
    assert forall|a: Scope, row: Record| near(a.row, row, columns) implies #[trigger] reading(w, x)(
        Scope { row, ..a },
    ) == reading(w, x)(a) by {
        let b = Scope { row, ..a };
        lemma_fewer(a.row, row, columns, asks(part, None));
        lemma_same_sides(a, own_sides(part));
        assert(scopes_near(a, b, asks(part, None), own_sides(part)));
    }
}

/// So does a predicate.
pub proof fn pred_heeds(w: World, of: Parts, columns: Columns, i: int, p: Predicate)
    requires
        parts_heed(w, of, columns),
        0 <= i < of.len(),
        of[i].0 == Part::Predicate(p),
    ensures
        heeds(saying(w, p), columns),
{
    hide(asks);
    hide(near);
    reveal(heeds);
    let part = Part::Predicate(p);
    assert forall|a: Scope, row: Record| near(a.row, row, columns) implies #[trigger] saying(w, p)(
        Scope { row, ..a },
    ) == saying(w, p)(a) by {
        let b = Scope { row, ..a };
        lemma_fewer(a.row, row, columns, asks(part, None));
        lemma_same_sides(a, own_sides(part));
        assert(scopes_near(a, b, asks(part, None), own_sides(part)));
    }
}

/// The sides of one place are near themselves.
proof fn lemma_same_sides(a: Scope, sides: Sides)
    ensures
        forall|side: Text| #[trigger]
            a.of.contains_key(side) ==> near(a.of[side], a.of[side], sides(side)),
{
}

/// The predicate of a join reads the sides, and no row.
pub proof fn condition_heeds(w: World, p: Predicate)
    requires
        part_heeds(w, Part::Predicate(p)),
    ensures
        sides_heed(
            saying(w, p),
            asks(Part::Predicate(p), Some("left"@)),
            asks(Part::Predicate(p), Some("right"@)),
        ),
{
    hide(asks);
    hide(near);
    reveal(sides_heed);
    let part = Part::Predicate(p);
    let (left, right) = (asks(part, Some("left"@)), asks(part, Some("right"@)));
    assert("left"@ != "right"@) by {
        reveal_strlit("left");
        reveal_strlit("right");
        assert("left"@.len() == 4);
        assert("right"@.len() == 5);
    }
    assert forall|at: Scope, a: Record, b: Record, c: Record, d: Record|
        near(a, b, left) && near(c, d, right) implies #[trigger] saying(w, p)(both_sides(at, a, c))
        == #[trigger] saying(w, p)(both_sides(at, b, d)) by {
        let (x, y) = (both_sides(at, a, c), both_sides(at, b, d));
        lemma_same_sides(at, own_sides(part));
        assert(near(at.row, at.row, asks(part, None))) by {
            reveal(near);
        }
        assert(x.of.dom() =~= y.of.dom());
        assert(scopes_near(x, y, asks(part, None), own_sides(part)));
    }
}

/// Terms.
pub proof fn reads_heed(w: World, of: Seq<Term>, columns: Columns)
    requires
        parts_heed(w, some_terms(of), columns),
    ensures
        all_heed(reads(w, of), columns),
{
    hide(parts_heed);
    reveal(reads);
    assert forall|i: int| 0 <= i < of.len() implies heeds(#[trigger] reads(w, of)[i], columns) by {
        term_heeds(w, some_terms(of), columns, i, of[i]);
        assert(reads(w, of)[i] =~= reading(w, of[i]));
    }
}

/// Columns that are set.
pub proof fn sets_heed(w: World, of: Seq<(Text, Term)>, columns: Columns)
    requires
        parts_heed(w, set_terms(of), columns),
    ensures
        all_heed(sets(w, of).map_values(|s: (Text, Reads)| s.1), columns),
{
    hide(parts_heed);
    reveal(sets);
    let made = sets(w, of).map_values(|s: (Text, Reads)| s.1);
    assert forall|i: int| 0 <= i < of.len() implies heeds(#[trigger] made[i], columns) by {
        term_heeds(w, set_terms(of), columns, i, of[i].1);
        assert(made[i] =~= reading(w, of[i].1));
    }
}

/// A predicate that may be left out.
pub proof fn says_heed(w: World, p: Option<Predicate>, columns: Columns)
    requires
        parts_heed(w, maybe_predicate(p), columns),
    ensures
        maybe_heeds(says(w, p), columns),
{
    hide(parts_heed);
    reveal(says);
    if let Some(of) = p {
        pred_heeds(w, maybe_predicate(p), columns, 0, of);
        assert(says(w, p)->0 =~= saying(w, of));
    }
}

/// The keys of an order.
proof fn by_heed(w: World, of: Seq<OrderKey>, columns: Columns)
    requires
        parts_heed(w, key_terms(of), columns),
    ensures
        order_heeds(by(w, of), columns),
{
    hide(parts_heed);
    reveal(by);
    let made = by(w, of).map_values(|b: By| b.term);
    assert forall|i: int| 0 <= i < of.len() implies heeds(#[trigger] made[i], columns) by {
        term_heeds(w, key_terms(of), columns, i, of[i].by);
        assert(made[i] =~= reading(w, of[i].by));
    }
}

/// An order.
pub proof fn ordering_heed(w: World, order: Choice<Seq<OrderKey>>, columns: Columns)
    requires
        parts_heed(w, order_terms(order), columns),
        may_be_any(order) ==> columns.whole,
    ensures
        order_heeds(ordering(w, order), columns),
{
    hide(parts_heed);
    reveal(ordering);
    reveal(by);
    match order {
        Choice::Set(keys) => by_heed(w, keys, columns),
        Choice::Open(open) => match open.candidates {
            Some(of) => {
                heed_flat(w, each_order(of), columns);
                let nth = candidate(w.env, open);
                if 0 <= nth < of.len() {
                    assert(each_order(of)[nth] == key_terms(of[nth]));
                    by_heed(w, of[nth], columns);
                }
            },
            None => {
                let made = ordering(w, order).map_values(|b: By| b.term);
                assert(heeds(made[0], columns)) by {
                    reveal(heeds);
                    assert forall|a: Scope, row: Record| near(a.row, row, columns) implies (
                    #[trigger] made[0](Scope { row, ..a })) == made[0](a) by {
                        assert(Scope { row, ..a } == a);
                    }
                }
                assert(made.len() == 1);
            },
        },
    }
}

/// An aggregate.
#[verifier::spinoff_prover]
proof fn agg_heed(w: World, a: Aggregate, columns: Columns)
    requires
        parts_heed(w, aggregate_own(a), columns),
        agg_may_be_any(a) ==> columns.whole,
    ensures
        aggregate_heeds(agg(w, a), columns),
{
    hide(parts_heed);
    hide(order_heeds);
    reveal(agg);
    reveal(says);
    broadcast use heed_and;

    if let Some(p) = a.condition {
        let one = seq![(Part::Predicate(p), seq![crate::part::Role::Optional])];
        pred_heeds(w, one, columns, 0, p);
        assert(agg(w, a).condition->0 =~= saying(w, p));
    }
    if let Some(order) = a.order {
        ordering_heed(w, order, columns);
    }
    if let Some(x) = a.of {
        term_heeds(w, maybe_term(a.of), columns, 0, x);
        assert(agg(w, a).of->0 =~= reading(w, x));
    }
}

/// Aggregates.
pub proof fn aggs_all_heed(w: World, of: Seq<Aggregate>, columns: Columns)
    requires
        parts_heed(w, aggregate_parts(of), columns),
        forall|i: int| 0 <= i < of.len() && agg_may_be_any(#[trigger] of[i]) ==> columns.whole,
    ensures
        aggs_heed(aggs(w, of), columns),
{
    hide(parts_heed);
    hide(aggregate_heeds);
    reveal(aggs);
    reveal(agg);
    heed_flat(w, each_aggregate(of), columns);
    assert forall|i: int| 0 <= i < of.len() implies aggregate_heeds(
        #[trigger] aggs(w, of)[i],
        columns,
    ) by {
        assert(each_aggregate(of)[i] == aggregate_own(of[i]));
        assert(agg_may_be_any(of[i]) ==> columns.whole);
        agg_heed(w, of[i], columns);
    }
}

/// A frame.
pub proof fn frame_heed(w: World, f: Frame, columns: Columns)
    requires
        parts_heed(w, frame_terms(f), columns),
    ensures
        frame_heeds(frame(w, f), columns),
{
    hide(parts_heed);
    reveal(frame);
    if let Frame::Span { of, .. } = f {
        term_heeds(w, frame_terms(f), columns, 0, of);
        assert((frame(w, f).span->0).0 =~= reading(w, of));
    }
}

/// The keys of a side of a join, which its own terms ask for.
pub proof fn side_heeds(
    w: World,
    on: Seq<(Term, Term)>,
    condition: Option<Predicate>,
    missing: Option<Choice<MissingKey>>,
    list: Choice<ListKey>,
    columns: Columns,
    first: bool,
)
    requires
        parts_heed(w, each_pair(on).flatten(), columns),
    ensures
        all_heed(side_of(w, on, missing, list, first).terms, own_on_side(on, condition, first)),
{
    hide(part_heeds);
    hide(asks);
    let of = some_terms(terms_on(on, first));
    heed_flat(w, each_pair(on), columns);
    assert forall|i: int| 0 <= i < of.len() implies part_heeds(w, (#[trigger] of[i]).0) by {
        let pair = each_pair(on)[i];
        assert(pair == one_term(on[i].0) + one_term(on[i].1));
        one_heeds(
            w,
            pair,
            columns,
            if first {
                0
            } else {
                1
            },
        );
    }
    lemma_parts_heed(w, of);
    let own = own_on_side(on, condition, first);
    heed_more(w, of, own_of(of, None), own);
    let made = side_of(w, on, missing, list, first).terms;
    assert forall|i: int| 0 <= i < on.len() implies heeds(#[trigger] made[i], own) by {
        term_heeds(w, of, own, i, terms_on(on, first)[i]);
        assert(made[i] =~= reading(w, terms_on(on, first)[i]));
    }
}

/// The predicate of a join, which reads no more of each side.
pub proof fn joined_heeds(w: World, on: Seq<(Term, Term)>, p: Predicate)
    requires
        part_heeds(w, Part::Predicate(p)),
    ensures
        sides_heed(saying(w, p), own_on_side(on, Some(p), true), own_on_side(on, Some(p), false)),
{
    hide(asks);
    hide(near);
    condition_heeds(w, p);
    let part = Part::Predicate(p);
    let (left, right) = (own_on_side(on, Some(p), true), own_on_side(on, Some(p), false));
    reveal(sides_heed);
    assert forall|at: Scope, a: Record, b: Record, c: Record, d: Record|
        near(a, b, left) && near(c, d, right) implies #[trigger] saying(w, p)(both_sides(at, a, c))
        == #[trigger] saying(w, p)(both_sides(at, b, d)) by {
        lemma_fewer(a, b, left, asks(part, Some("left"@)));
        lemma_fewer(c, d, right, asks(part, Some("right"@)));
    }
}

} // verus!
