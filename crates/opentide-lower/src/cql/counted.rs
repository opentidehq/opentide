//! The nodes of `match()` that count a key's rows and take one of them.
//!
//! What is proved: a `window` of all rows with one count sets on every row the number of
//! the rows ([`lemma_counted`]); and a `map` of some columns over one row of it, which a
//! `keep` without an order takes, gives no row where there is none, and else one row, of
//! those columns of one of the rows, with the number of the rows in the count's column
//! ([`lemma_one_counted`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::staying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{KeepTies, PastKeep};

#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_keep_sorted_tells, lemma_map_tells, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::windows::{
    frame_rows, frames_by, is_over, is_said_at, lemma_window_whole, reads_over,
};
#[cfg(verus_keep_ghost)]
use crate::told::{first_in, gives, lemma_plain_gives};

verus! {

/// Whether this is a count of the rows of a frame, with no term and no `where`.
pub open spec fn counts_rows(a: means::Aggregate, name: Text) -> bool {
    a.name == name && a.agg is Count && a.of is None && a.condition is None && !a.each
        && a.order is None && a.estimate is None
}

/// A row with the number of the rows.
pub open spec fn numbered_by(row: Record, name: Text, n: nat) -> Record {
    over(row, seq![(name, Value::Int(n as int))])
}

/// What one row of the window holds.
proof fn lemma_count_said(
    e: opentide_semantics::env::Env,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    span: spec_fn(Record) -> Value,
    part: Seq<int>,
    i: int,
    t: Tuple,
    name: Text,
)
    requires
        aggs.len() == 1 && counts_rows(aggs[0], name),
        frame is All,
        is_over(e, rows, aggs, frame, span, seq![None], seq![None], part, i, t),
    ensures
        t.behind == rows[part[i]].behind,
        t.row == numbered_by(rows[part[i]].row, name, part.len()),
{
    let framed = frame_rows(e, frame, rows, span, part, i);
    assert(framed == part);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_said_at(
                e,
                aggs[k],
                rows,
                part,
                i,
                frame_rows(e, frame, rows, span, part, i),
                seq![None::<spec_fn(Record) -> Value>][k],
                seq![None::<spec_fn(Record) -> bool>][k],
                #[trigger] said[k],
            )) && t.row == over(
            rows[part[i]].row,
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert(is_said_at(
        e,
        aggs[0],
        rows,
        part,
        i,
        framed,
        seq![None::<spec_fn(Record) -> Value>][0],
        seq![None::<spec_fn(Record) -> bool>][0],
        said[0],
    ));
    assert(said[0] == Value::Int(part.len() as int));
    let set = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    assert(set =~= seq![(name, Value::Int(part.len() as int))]);
}

/// A `window` of all rows with one count gives each row once, with the number of them.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub proof fn lemma_counted(w: World, p: means::Plan, at: Scope, name: Text)
    requires
        p matches means::Plan::Window { partition, order, frame, before, after, aggs, .. } && {
            &&& partition.terms.len() == 0
            &&& partition.missing is None
            &&& partition.list == means::Choice::Set(opentide_semantics::words::ListKey::Whole)
            &&& order matches means::Choice::Set(of) && of.len() == 0
            &&& frame is All
            &&& before is None && after is None
            &&& aggs.len() == 1 && counts_rows(aggs[0], name)
        },
    ensures
        p matches means::Plan::Window { input, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && out.len() == rows.len() && exists|
                turn: Seq<int>,
            |
                #![trigger is_order(turn, rows.len())]
                {
                    &&& is_order(turn, rows.len())
                    &&& forall|i: int|
                        0 <= i < rows.len() ==> (#[trigger] out[i]).behind == rows[turn[i]].behind
                            && out[i].row == numbered_by(rows[turn[i]].row, name, rows.len())
                },
        },
{
    let values = |row: Record| Seq::<Value>::empty();
    let good = |row: Record| true;
    let span = |row: Record| Value::Missing;
    let read: Seq<Option<spec_fn(Record) -> Value>> = seq![None];
    let meets: Seq<Option<spec_fn(Record) -> bool>> = seq![None];
    if let means::Plan::Window { input, order, frame, aggs, .. } = p {
        assert(reads_over(w, aggs, at, read, meets, good));
        assert(frames_by(w, frame, at, span, good));
        lemma_window_whole(w, p, at, values, read, meets, span, good);
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let ways = crate::told::rows::directions(w.env, order->Set_0);
            let turn = choose|turn: Seq<int>|
                #![trigger is_order(turn, rows.len())]
                {
                    &&& is_order(turn, rows.len())
                    &&& crate::told::rows::is_sorted(rows, turn, ways, values)
                    &&& forall|i: int|
                        0 <= i < rows.len() ==> is_over(
                            w.env,
                            rows,
                            aggs,
                            frame,
                            span,
                            read,
                            meets,
                            turn,
                            i,
                            #[trigger] out[i],
                        )
                };
            assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] out[i]).behind
                == rows[turn[i]].behind && out[i].row == numbered_by(
                rows[turn[i]].row,
                name,
                rows.len(),
            ) by {
                lemma_count_said(w.env, rows, aggs, frame, span, turn, i, out[i], name);
            }
        }
    }
}

/// Some columns of a row, under names of their own, as a `map` that keeps none sets them.
pub open spec fn copied(row: Record, set: Seq<(Text, means::Term)>, from: Seq<Text>) -> Record {
    over(
        Seq::empty(),
        Seq::new(set.len(), |j: int| (set[j].0, one(column(Value::Map(row), from[j])))),
    )
}

/// A `map` that keeps nothing and sets columns of the row gives those alone.
proof fn lemma_copied(
    row: Record,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    from: Seq<Text>,
    values: Seq<Value>,
)
    requires
        keep matches Some(names) && names.names.len() == 0 && names.like.len() == 0,
        drop.names.len() == 0 && drop.like.len() == 0,
        values == Seq::new(set.len(), |j: int| one(column(Value::Map(row), from[j]))),
    ensures
        set_on(row, set, keep, drop, values) == copied(row, set, from),
{
    let left = staying(row, keep, drop);
    broadcast use vstd::seq_lib::group_filter_ensures;

    if left.len() > 0 {
        let c = left[0];
        assert(left.contains(c));
    }
    assert(left =~= Seq::<(Text, Value)>::empty());
    assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= Seq::new(
        set.len(),
        |j: int| (set[j].0, one(column(Value::Map(row), from[j]))),
    ));
}

/// The columns of one of the counted rows, which a `keep` without an order takes: no row
/// where there is none, and else one of them, with the number of all.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
pub proof fn lemma_one_counted(w: World, p: means::Plan, at: Scope, name: Text, from: Seq<Text>)
    requires
        p matches means::Plan::Map { input, set, keep, drop } && {
            &&& keep matches Some(names) && names.names.len() == 0 && names.like.len() == 0
            &&& drop.names.len() == 0 && drop.like.len() == 0
            &&& from.len() == set.len()
            &&& forall|j: int|
                0 <= j < set.len() ==> (#[trigger] set[j]).1 == means::Term::Field(from[j], None)
            &&& *input matches means::Plan::Keep { input: counted, n, per, order, ties, past } && {
                &&& per.terms.len() == 0
                &&& order matches means::Choice::Set(of) && of.len() == 0
                &&& ties == means::Choice::Set(KeepTies::Pick)
                &&& past == means::Choice::Set(PastKeep::Cut)
                &&& taken(w.env, n) == 1
                &&& *counted matches means::Plan::Window {
                    partition,
                    order: by,
                    frame,
                    before,
                    after,
                    aggs,
                    ..
                } && {
                    &&& partition.terms.len() == 0
                    &&& partition.missing is None
                    &&& partition.list == means::Choice::Set(
                        opentide_semantics::words::ListKey::Whole,
                    )
                    &&& by matches means::Choice::Set(of) && of.len() == 0
                    &&& frame is All
                    &&& before is None && after is None
                    &&& aggs.len() == 1 && counts_rows(aggs[0], name)
                }
            }
        },
    ensures
        p matches means::Plan::Map { input, set, .. } && *input matches means::Plan::Keep {
            input: counted,
            ..
        } && *counted matches means::Plan::Window { input: q, .. } && match table(
            w,
            *q,
            at.part(0).part(0).part(0),
        ) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && {
                &&& rows.len() == 0 ==> out.len() == 0
                &&& rows.len() > 0 ==> out.len() == 1 && exists|k: int|
                    0 <= k < rows.len() && out[0] == (Tuple {
                        row: copied(
                            numbered_by((#[trigger] rows[k]).row, name, rows.len()),
                            set,
                            from,
                        ),
                        behind: rows[k].behind,
                    })
            },
        },
{
    let keep_plan = *p->Map_input;
    let window = *keep_plan->Keep_input;
    let set = p->Map_set;
    let q = *window->Window_input;
    let place = at.part(0);
    lemma_counted(w, window, place.part(0), name);
    let nothing = |row: Record| Seq::<Value>::empty();
    lemma_keep_sorted_tells(w, keep_plan, place, nothing);
    let values = |row: Record| Seq::new(set.len(), |j: int| one(column(Value::Map(row), from[j])));
    assert forall|here: Scope, k: int|
        within(here, at) && 0 <= k < set.len() implies #[trigger] gives(
        w,
        set[k].1,
        here,
        values(here.row)[k],
    ) by {
        assert(set[k].1 == means::Term::Field(from[k], None));
        lemma_plain_gives(w, set[k].1, here, values(here.row)[k]);
    }
    lemma_map_tells(w, p, at, values);
    if let Ok(rows) = table(w, q, place.part(0).part(0)) {
        let counted = table(w, window, place.part(0))->Ok_0;
        let turn = choose|turn: Seq<int>|
            #![trigger is_order(turn, rows.len())]
            {
                &&& is_order(turn, rows.len())
                &&& forall|i: int|
                    0 <= i < rows.len() ==> (#[trigger] counted[i]).behind == rows[turn[i]].behind
                        && counted[i].row == numbered_by(rows[turn[i]].row, name, rows.len())
            };
        let kept = table(w, keep_plan, place)->Ok_0;
        let found = choose|found: Seq<int>| #[trigger]
            is_order(found, counted.len()) && kept == first_in(counted, found, 1);
        let out = table(w, p, at)->Ok_0;
        assert(out.len() == kept.len());
        if rows.len() > 0 {
            let i = found[0];
            assert(0 <= i < counted.len());
            let k = turn[i];
            assert(0 <= k < rows.len());
            assert(kept[0] == counted[i]);
            lemma_copied(kept[0].row, set, p->Map_keep, p->Map_drop, from, values(kept[0].row));
            assert(out[0] == (Tuple {
                row: copied(numbered_by(rows[k].row, name, rows.len()), set, from),
                behind: rows[k].behind,
            }));
        }
    }
}

} // verus!
