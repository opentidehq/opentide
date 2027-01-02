//! The rows that the plan of `selfJoinFilter()` keeps stand as its stage says: the
//! events that have the key of the call do not depend on the order they stand in, and a
//! row passes where its event has the key. The plans are in [`sieves`](super::sieves).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::stages::read::filters::row_of;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::joins::{decided_all, keys_filtered};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events, in_any_order, joins};
#[cfg(verus_keep_ghost)]
use super::joins_all::keyed;
#[cfg(verus_keep_ghost)]
use super::joins_meets::lemma_holds_all;
#[cfg(verus_keep_ghost)]
use super::sieves::{
    Keeps, Test, all_met, and_test, any_of, has_mate, lemma_kept_same, lemma_row_keys,
    lemma_sound_there, of_event, of_events, one_key, passed, says_of, sieved,
};
#[cfg(verus_keep_ghost)]
use super::{
    May, Shape, Stage, an_order, arranged, asked, behind, event_of, events, in_turn,
    lemma_kept_sits, only, sits, sound,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as Part;
#[cfg(verus_keep_ghost)]
use crate::told::kept;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

verus! {

/// Whether two events meet in a key does not depend on which of them is asked.
proof fn lemma_meet_both_ways(a: Event, b: Event, fields: Seq<Text>)
    requires
        joins::keys_meet(a, fields, b, fields),
    ensures
        joins::keys_meet(b, fields, a, fields),
{
    assert forall|i: int| 0 <= i < fields.len() implies joins::both_have(
        b(#[trigger] fields[i]),
        a(fields[i]),
    ) by {
        assert(joins::both_have(a(fields[i]), b(fields[i])));
    }
}

/// An event that has the key of an event with the key of the call has it too, where the
/// prefilter lets it through.
proof fn lemma_key_closed(
    before: Events,
    fields: Seq<Text>,
    clauses: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    a: Event,
    b: Event,
)
    requires
        joins::has_the_key(before, fields, clauses, prefilter, a),
        joins::keys_meet(a, fields, b, fields),
        prefilter ==> joins::meets_any(b, clauses),
    ensures
        joins::has_the_key(before, fields, clauses, prefilter, b),
{
    assert forall|i: int| 0 <= i < fields.len() implies super::super::stages::there(
        b(#[trigger] fields[i]),
    ) by {
        assert(joins::both_have(a(fields[i]), b(fields[i])));
    }
    assert forall|c: int| 0 <= c < clauses.len() implies joins::clause_met(
        before,
        b,
        fields,
        #[trigger] clauses[c],
    ) by {
        assert(joins::clause_met(before, a, fields, clauses[c]));
        let k = choose|k: int|
            0 <= k < before.len() && joins::keys_meet(a, fields, #[trigger] before[k], fields) && (
            clauses[c])(before[k]);
        assert forall|i: int| 0 <= i < fields.len() implies joins::both_have(
            b(#[trigger] fields[i]),
            before[k](fields[i]),
        ) by {
            assert(joins::both_have(a(fields[i]), b(fields[i])));
            assert(joins::both_have(a(fields[i]), before[k](fields[i])));
        }
        assert(joins::keys_meet(b, fields, before[k], fields));
    }
}

/// Two conditions that agree on each event keep the same ones.
proof fn lemma_filter_alike(of: Events, one: spec_fn(Event) -> bool, other: spec_fn(Event) -> bool)
    requires
        forall|e: Event| of.contains(e) ==> #[trigger] one(e) == other(e),
    ensures
        of.filter(one) == of.filter(other),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|e: Event| less.contains(e) implies #[trigger] one(e) == other(e) by {
            let k = less.index_of(e);
            assert(of[k] == e);
        }
        assert(of.contains(of.last()));
        assert(one(of.last()) == other(of.last()));
        lemma_filter_alike(less, one, other);
    }
}

/// Which events have the key does not depend on the order that the events stand in.
proof fn lemma_same_events(
    one_way: Events,
    other: Events,
    fields: Seq<Text>,
    clauses: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    e: Event,
)
    requires
        forall|k: int| 0 <= k < other.len() ==> one_way.contains(#[trigger] other[k]),
        joins::has_the_key(other, fields, clauses, prefilter, e),
    ensures
        joins::has_the_key(one_way, fields, clauses, prefilter, e),
{
    assert forall|c: int| 0 <= c < clauses.len() implies joins::clause_met(
        one_way,
        e,
        fields,
        #[trigger] clauses[c],
    ) by {
        assert(joins::clause_met(other, e, fields, clauses[c]));
        let k = choose|k: int|
            0 <= k < other.len() && joins::keys_meet(e, fields, #[trigger] other[k], fields) && (
            clauses[c])(other[k]);
        assert(one_way.contains(other[k]));
        let m = choose|m: int| 0 <= m < one_way.len() && one_way[m] == other[k];
        assert(joins::keys_meet(e, fields, one_way[m], fields));
    }
}

/// The side of one clause: the rows that it holds of.
spec fn side_of(s: Shape, test: Test) -> Keeps {
    and_test(|g: Ground, all: Table, row: Record| true, s, test)
}

/// A row is left by each clause where, and only where, it has a mate for each.
proof fn lemma_all_met(
    g: Ground,
    s: Shape,
    fields: Seq<Text>,
    clauses: Seq<Test>,
    all: Table,
    row: Record,
)
    ensures
        (all_met(s, fields, clauses))(g, all, row) == (forall|c: int|
            0 <= c < clauses.len() ==> has_mate(
                g,
                s,
                fields,
                side_of(s, #[trigger] clauses[c]),
                all,
                row,
            )),
    decreases clauses.len(),
{
    hide(has_mate);
    if clauses.len() > 0 {
        let few = clauses.drop_last();
        lemma_all_met(g, s, fields, few, all, row);
        let inner = and_test(|g: Ground, all: Table, row: Record| true, s, clauses.last());
        assert(inner =~= side_of(s, clauses.last()));
        let before = (all_met(s, fields, few))(g, all, row);
        let mate = has_mate(g, s, fields, side_of(s, clauses.last()), all, row);
        assert((all_met(s, fields, clauses))(g, all, row) == (before && mate));
        let every = forall|c: int|
            0 <= c < clauses.len() ==> has_mate(
                g,
                s,
                fields,
                side_of(s, #[trigger] clauses[c]),
                all,
                row,
            );
        if before && mate {
            assert forall|c: int| 0 <= c < clauses.len() implies has_mate(
                g,
                s,
                fields,
                side_of(s, #[trigger] clauses[c]),
                all,
                row,
            ) by {
                if c < few.len() {
                    assert(few[c] == clauses[c]);
                }
            }
        }
        if every {
            assert(clauses.last() == clauses[clauses.len() - 1]);
            assert forall|c: int| 0 <= c < few.len() implies has_mate(
                g,
                s,
                fields,
                side_of(s, #[trigger] few[c]),
                all,
                row,
            ) by {
                assert(few[c] == clauses[c]);
            }
        }
    }
}

/// A row has a mate for a clause where, and only where, its event meets the clause among
/// the events of the table.
proof fn lemma_clause_row(
    g: Ground,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    clauses: Seq<Test>,
    all: Table,
    row: Record,
    c: int,
)
    requires
        sits(g, s, may, all),
        sound(g, s.query, s.cols, row),
        0 <= c < clauses.len(),
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
    ensures
        has_mate(g, s, fields, side_of(s, clauses[c]), all, row) == joins::clause_met(
            events(g, s, all),
            event_of(g, s.query, s.cols, row),
            fields,
            of_events(g, s, clauses)[c],
        ),
{
    hide(sits);
    hide(sound);
    hide(one_key);
    let side = side_of(s, clauses[c]);
    let test = of_events(g, s, clauses)[c];
    let before = events(g, s, all);
    let e = event_of(g, s.query, s.cols, row);
    assert(test == of_event(g, s, clauses[c]));
    assert forall|k: int| 0 <= k < all.len() implies side(g, all, #[trigger] all[k].row) == test(
        before[k],
    ) && one_key(g, s, fields, row, all[k].row) == joins::keys_meet(
        e,
        fields,
        before[k],
        fields,
    ) by {
        lemma_sound_there(g, s, may, all, k);
        lemma_row_keys(g, s, fields, row, all[k].row);
        let r = all[k].row;
        assert(before[k] == event_of(g, s.query, s.cols, r));
        assert(event_of(g, s.query, s.cols, r)(Seq::<char>::empty()) == Value::Map(r));
        assert(row_of(before[k]) == r);
    }
    if has_mate(g, s, fields, side, all, row) {
        let k = choose|k: int|
            0 <= k < all.len() && side(g, all, #[trigger] all[k].row) && one_key(
                g,
                s,
                fields,
                row,
                all[k].row,
            );
        assert(joins::keys_meet(e, fields, before[k], fields) && test(before[k]));
    }
    if joins::clause_met(before, e, fields, test) {
        let k = choose|k: int|
            0 <= k < before.len() && joins::keys_meet(e, fields, #[trigger] before[k], fields)
                && test(before[k]);
        assert(side(g, all, all[k].row) && one_key(g, s, fields, row, all[k].row));
    }
}

/// The call passes a row where, and only where, its event has the key of the call.
proof fn lemma_passed(
    g: Ground,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    clauses: Seq<Test>,
    prefilter: bool,
    all: Table,
    row: Record,
)
    requires
        sits(g, s, may, all),
        sound(g, s.query, s.cols, row),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        clauses.len() > 0,
    ensures
        (passed(s, fields, clauses, prefilter))(g, all, row) == joins::has_the_key(
            events(g, s, all),
            fields,
            of_events(g, s, clauses),
            prefilter,
            event_of(g, s.query, s.cols, row),
        ),
        (any_of(clauses))(asked(g, s.query, s.cols, row)) == joins::meets_any(
            event_of(g, s.query, s.cols, row),
            of_events(g, s, clauses),
        ),
{
    hide(sits);
    hide(sound);
    hide(has_mate);
    let (before, tests) = (events(g, s, all), of_events(g, s, clauses));
    let e = event_of(g, s.query, s.cols, row);
    let q = asked(g, s.query, s.cols, row);
    assert(e(Seq::<char>::empty()) == Value::Map(row));
    assert(row_of(e) == row);
    assert forall|c: int| 0 <= c < clauses.len() implies (#[trigger] tests[c])(e) == (clauses[c])(
        q,
    ) by {}
    if (any_of(clauses))(q) {
        let c = choose|c: int| 0 <= c < clauses.len() && (#[trigger] clauses[c])(q);
        assert((tests[c])(e));
    }
    if joins::meets_any(e, tests) {
        let c = choose|c: int| 0 <= c < tests.len() && (#[trigger] tests[c])(e);
        assert((clauses[c])(q));
    }
    lemma_all_met(g, s, fields, clauses, all, row);
    assert forall|c: int| 0 <= c < clauses.len() implies has_mate(
        g,
        s,
        fields,
        side_of(s, #[trigger] clauses[c]),
        all,
        row,
    ) == joins::clause_met(before, e, fields, tests[c]) by {
        lemma_clause_row(g, s, may, fields, clauses, all, row, c);
    }
    let every = forall|c: int|
        0 <= c < tests.len() ==> joins::clause_met(before, e, fields, #[trigger] tests[c]);
    assert((all_met(s, fields, clauses))(g, all, row) == every) by {
        if (all_met(s, fields, clauses))(g, all, row) {
            assert forall|c: int| 0 <= c < tests.len() implies joins::clause_met(
                before,
                e,
                fields,
                #[trigger] tests[c],
            ) by {
                assert(has_mate(g, s, fields, side_of(s, clauses[c]), all, row));
            }
        }
        if every {
            assert forall|c: int| 0 <= c < clauses.len() implies has_mate(
                g,
                s,
                fields,
                side_of(s, #[trigger] clauses[c]),
                all,
                row,
            ) by {
                assert(joins::clause_met(before, e, fields, tests[c]));
            }
        }
    }
    if every {
        assert(joins::clause_met(before, e, fields, tests[0]));
        let k = choose|k: int|
            0 <= k < before.len() && joins::keys_meet(e, fields, #[trigger] before[k], fields) && (
            tests[0])(before[k]);
        assert forall|i: int| 0 <= i < fields.len() implies super::super::stages::there(
            e(#[trigger] fields[i]),
        ) by {
            assert(joins::both_have(e(fields[i]), before[k](fields[i])));
        }
    }
}

/// The events that the plan of the call keeps, said of the events of the table alone.
spec fn let_through(
    before: Events,
    fields: Seq<Text>,
    tests: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    negated: bool,
) -> spec_fn(Ground, Event) -> bool {
    |g: Ground, e: Event| negated != joins::has_the_key(before, fields, tests, prefilter, e)
}

/// What the plan of the call keeps of a row is what is said of its event.
proof fn lemma_sieved_row(
    g: Ground,
    s: Shape,
    may: May,
    fields: Seq<Text>,
    clauses: Seq<Test>,
    prefilter: bool,
    negated: bool,
    all: Table,
    k: int,
)
    requires
        sits(g, s, may, all),
        0 <= k < all.len(),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        clauses.len() > 0,
    ensures
        (sieved(s, fields, clauses, prefilter, negated))(g, all, all[k].row) == (let_through(
            events(g, s, all),
            fields,
            of_events(g, s, clauses),
            prefilter,
            negated,
        ))(g, event_of(g, s.query, s.cols, all[k].row)),
{
    hide(sits);
    hide(sound);
    hide(passed);
    hide(any_of);
    hide(of_events);
    hide(one_key);
    let (before, tests) = (events(g, s, all), of_events(g, s, clauses));
    let row = all[k].row;
    let e = event_of(g, s.query, s.cols, row);
    lemma_sound_there(g, s, may, all, k);
    lemma_passed(g, s, may, fields, clauses, prefilter, all, row);
    if negated {
        let side = passed(s, fields, clauses, prefilter);
        let test: Test = if prefilter {
            any_of(clauses)
        } else {
            |q: super::Asked| true
        };
        let there = says_of(g, s, test, row) && has_mate(g, s, fields, side, all, row);
        let has = joins::has_the_key(before, fields, tests, prefilter, e);
        assert(prefilter ==> says_of(g, s, test, row) == joins::meets_any(e, tests));
        assert(!prefilter ==> says_of(g, s, test, row));
        if there {
            let m = choose|m: int|
                0 <= m < all.len() && side(g, all, #[trigger] all[m].row) && one_key(
                    g,
                    s,
                    fields,
                    row,
                    all[m].row,
                );
            lemma_sound_there(g, s, may, all, m);
            lemma_passed(g, s, may, fields, clauses, prefilter, all, all[m].row);
            lemma_row_keys(g, s, fields, row, all[m].row);
            let other = event_of(g, s.query, s.cols, all[m].row);
            lemma_meet_both_ways(e, other, fields);
            lemma_key_closed(before, fields, tests, prefilter, other, e);
        }
        if has {
            assert(side(g, all, all[k].row));
            lemma_row_keys(g, s, fields, row, row);
            assert forall|i: int| 0 <= i < fields.len() implies joins::both_have(
                e(#[trigger] fields[i]),
                e(fields[i]),
            ) by {
                assert(super::super::stages::there(e(fields[i])));
            }
            assert(one_key(g, s, fields, row, all[k].row));
        }
        assert(there == has);
    }
}

/// The rows that the plan of the call keeps stand as the stage of the call says.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sieved_sits(
    g: Ground,
    s: Shape,
    may: May,
    stages: Seq<Stage>,
    fields: Seq<Text>,
    clauses: Seq<Test>,
    prefilter: bool,
    negated: bool,
    all: Table,
)
    requires
        sits(g, s, may, all),
        an_order(s.by),
        fields.len() > 0,
        forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0,
        clauses.len() > 0,
        decided_all(g, stages, of_events(g, s, clauses)),
    ensures
        sits(
            g,
            s,
            behind(may, keys_filtered(stages, fields, prefilter, negated)),
            kept(all, |row: Record| (sieved(s, fields, clauses, prefilter, negated))(g, all, row)),
        ),
{
    let (before, tests) = (events(g, s, all), of_events(g, s, clauses));
    let holds = let_through(before, fields, tests, prefilter, negated);
    let narrow: May = |g_: Ground, ev: Events|
        may(g_, ev) && exists|order: Seq<int>| #[trigger]
            in_turn(g_, s.by, all, order) && ev == arranged(events(g_, s, all), order);
    assert(sits(g, s, narrow, all)) by {
        assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, all, order) implies narrow(
            g,
            arranged(before, order),
        ) by {
            assert(may(g, arranged(before, order)));
        }
    }
    lemma_kept_sits(g, s, narrow, all, holds);
    let of_row = |row: Record| holds(g, event_of(g, s.query, s.cols, row));
    let plan = |row: Record| (sieved(s, fields, clauses, prefilter, negated))(g, all, row);
    assert forall|k: int| 0 <= k < all.len() implies of_row(#[trigger] all[k].row) == plan(
        all[k].row,
    ) by {
        lemma_sieved_row(g, s, may, fields, clauses, prefilter, negated, all, k);
    }
    lemma_kept_same(all, of_row, plan);
    let stage = keys_filtered(stages, fields, prefilter, negated);
    assert forall|after: Events| #[trigger] behind(narrow, only(holds))(g, after) implies behind(
        may,
        stage,
    )(g, after) by {
        let (was, made) = choose|was: Events, made: Events| #[trigger]
            narrow(g, was) && #[trigger] only(holds)(g, was, made) && super::all_alike(made, after);
        let order = choose|order: Seq<int>| #[trigger]
            in_turn(g, s.by, all, order) && was == arranged(before, order);
        lemma_stage(g, stages, fields, tests, prefilter, negated, before, order, made);
    }
    lemma_sits_less(g, s, behind(narrow, only(holds)), behind(may, stage), kept(all, plan));
}

/// What holds of the events of every table holds also where less is said of them.
proof fn lemma_sits_less(g: Ground, s: Shape, may: May, less: May, rows: Table)
    requires
        sits(g, s, may, rows),
        forall|after: Events| #[trigger] may(g, after) ==> less(g, after),
    ensures
        sits(g, s, less, rows),
{
}

/// The events that are let through, of the events of a table in an order, are what the
/// stage of the call gives.
proof fn lemma_stage(
    g: Ground,
    stages: Seq<Stage>,
    fields: Seq<Text>,
    tests: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    negated: bool,
    all: Events,
    order: Seq<int>,
    made: Events,
)
    requires
        is_order(order, all.len()),
        decided_all(g, stages, tests),
        made == arranged(all, order).filter(
            |e: Event| (let_through(all, fields, tests, prefilter, negated))(g, e),
        ),
    ensures
        (keys_filtered(stages, fields, prefilter, negated))(g, arranged(all, order), made),
{
    hide(joins::has_the_key);
    hide(decided_all);
    let before = arranged(all, order);
    let passes = |e: Event| joins::has_the_key(all, fields, tests, prefilter, e);
    assert forall|k: int| 0 <= k < all.len() implies before.contains(#[trigger] all[k]) by {
        assert(order.no_duplicates());
        lemma_holds_all(order, all.len(), k);
        let i = order.index_of(k);
        assert(before[i] == all[k]);
    }
    assert forall|k: int| 0 <= k < before.len() implies all.contains(#[trigger] before[k]) by {
        assert(before[k] == all[order[k]]);
    }
    assert(joins::may_pass(before, fields, tests, prefilter, passes)) by {
        assert forall|i: int|
            0 <= i < before.len() && joins::has_the_key(
                before,
                fields,
                tests,
                prefilter,
                #[trigger] before[i],
            ) implies passes(before[i]) by {
            lemma_same_events(all, before, fields, tests, prefilter, before[i]);
        }
        assert forall|i: int|
            0 <= i < before.len() && passes(#[trigger] before[i]) implies joins::keyed(
            before[i],
            fields,
        ) && (prefilter ==> joins::meets_any(before[i], tests)) by {
            reveal(joins::has_the_key);
        }
        assert forall|i: int, j: int|
            0 <= i < before.len() && 0 <= j < before.len() && passes(#[trigger] before[i])
                && joins::keys_meet(before[i], fields, #[trigger] before[j], fields) && (prefilter
                ==> joins::meets_any(before[j], tests)) implies passes(before[j]) by {
            lemma_key_closed(all, fields, tests, prefilter, before[i], before[j]);
        }
    }
    let left = if negated {
        before.filter(|e: Event| !passes(e))
    } else {
        before.filter(passes)
    };
    let holds = |e: Event| (let_through(all, fields, tests, prefilter, negated))(g, e);
    if negated {
        assert(holds =~= (|e: Event| !passes(e)));
    } else {
        assert(holds =~= passes);
    }
    assert(made == left);
    let exact = |e: Event| joins::has_the_key(before, fields, tests, prefilter, e) != negated;
    assert forall|e: Event| before.contains(e) implies #[trigger] exact(e) == holds(e) by {
        if joins::has_the_key(before, fields, tests, prefilter, e) {
            lemma_same_events(all, before, fields, tests, prefilter, e);
        }
        if joins::has_the_key(all, fields, tests, prefilter, e) {
            lemma_same_events(before, all, fields, tests, prefilter, e);
        }
    }
    lemma_filter_alike(before, exact, holds);
    assert(in_any_order(left, made)) by {
        let same = Seq::new(left.len(), |i: int| i);
        assert(is_order(same, left.len()));
        assert(made =~= same.map_values(|i: int| left[i]));
    }
    assert(decided_all(g, stages, tests));
}

} // verus!
