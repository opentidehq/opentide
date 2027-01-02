//! `mvexpand` of a table whose rows are in no order that is known: its rows are those of
//! [`all_expanded`](super::meaning::stages::rows::all_expanded) of an allowed table, in some order
//! ([`lemma_spread_loose`]). The node that counts the rows that have the field numbers none, and
//! the rows of one row stay together, so an order of the table before gives one of the table after
//! ([`lemma_flat_turned`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table as Tuples, Tuple, is_order, taken};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, listed, one, over, with};
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

use super::Lowering;
use super::cells::{is_plain_row, lemma_reads_itself, lemma_written};
use super::firsts::lemma_reads_order;
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_goes_on_itself, may_run,
    names, order_known, rows_in,
};
use super::held::{Whole, is_flat};
use super::mapped::{maps, no_names};
use super::meaning::stages::rows::{
    at as at_of, expanded, expanded_missing, has_column, mvexpand_command, same_row, same_rows,
    some_has,
};
use super::meaning::stages::{Flow, Searched, command};
use super::meaning::{Layout, column_of, place_of};
use super::pins::{is_read, lemma_alike_row, row_alike};
use super::plain::{Does, Stage};
use super::spread_read::{
    is_bare, is_counted_row, left_of, lemma_all_kept, lemma_kept_among, lemma_order_has,
    lemma_reads_count, lemma_reads_opener, lemma_some_counted, opener, spread_said_of,
};
use super::spread_said::{
    are_alike, filled, given_by, has_place, have_name, have_said, is_early, lemma_alike_follow,
    lemma_counted_rows, lemma_loose_rows, lemma_names, opening, opens, or_else, spread_rows,
};
use super::spread_told::{
    is_like, lemma_alike_same, lemma_all_flat, lemma_gives, most_of, spread_cols, stays_open,
    told_spread,
};
use super::staged::{given, in_reach, reached, stage_said};
use super::table::{Running, Table, reads, runs_by};
use crate::form::{Agg, Frame, Predicate, Term, Value as _};
use crate::made::nodes::{aggregate_json, is_node, lemma_frame, lemma_window_says};
use crate::made::{lemma_absent, lemma_there, says, says_plan, says_term};
use crate::told::expanded::{lemma_expand_tells, spread};
use crate::told::plans::{
    Ground, Names, ground, has_plans, lemma_table_less, lemma_table_of, table_of,
};
use crate::told::rows::{directions, is_sorted, lemma_filter_on, lemma_map_on, set_on, within};
use crate::told::windows::{
    frame_rows, frames_by, is_over, is_said_at, lemma_window_whole, reads_over,
};
use crate::told::{gives, kept, tells, true_when, worth};
use opentide_semantics::canonical::{get, member};

verus! {

// ---- The node
/// The members of the node that counts the rows that have the field, and numbers none.
pub open spec fn counting(input: formal::Json, order: formal::Json, field: Term) -> Seq<
    (Text, formal::Json),
> {
    seq![
        ("input"@, input),
        ("partition"@, formal::Json::List(Seq::empty())),
        ("order"@, order),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, formal::Json::List(seq![aggregate_json("$have"@, Agg::Count(field))])),
    ]
}

/// Whether a node counts the rows of its input that have the field, in no order.
pub(in crate::spl) open spec fn counts(j: formal::Json, input: formal::Json, c: Text) -> bool {
    exists|order: formal::Json, field: Term|
        #![trigger runs_by(order, Seq::empty()), reads(field, c)]
        runs_by(order, Seq::empty()) && reads(field, c) && is_node(
            j,
            "window"@,
            counting(input, order, field),
        )
}

/// What such a node is read as.
spec fn is_counting(p: means::Plan, input: formal::Json, c: Text) -> bool {
    p matches means::Plan::Window { input: q, partition, order, frame, before, after, aggs } && {
        &&& says_plan(input, *q)
        &&& partition.terms.len() == 0
        &&& partition.missing is None
        &&& partition.list == means::Choice::Set(ListKey::Whole)
        &&& frame is All
        &&& before is None && after is None
        &&& aggs.len() == 1
        &&& is_bare(aggs[0]) && aggs[0].agg is Count && aggs[0].name == have_name()
        &&& aggs[0].of matches Some(x) && exists|field: Term| #[trigger]
            reads(field, c) && says_term(field.formal(), x)
        &&& order matches means::Choice::Set(all) && all.len() == 0
    }
}

#[verifier::spinoff_prover]
proof fn lemma_reads_counting(j: formal::Json, input: formal::Json, c: Text, p: means::Plan)
    requires
        counts(j, input, c),
        says_plan(j, p),
    ensures
        is_counting(p, input, c),
{
    letters!["node" "input" "partition" "order" "frame" "aggs" "reset" "window" "name" "agg"];
    letters!["before" "after" "missing_key" "list_key"];
    let (order, field) = choose|order: formal::Json, field: Term|
        #![trigger runs_by(order, Seq::empty()), reads(field, c)]
        runs_by(order, Seq::empty()) && reads(field, c) && is_node(
            j,
            "window"@,
            counting(input, order, field),
        );
    let have = aggregate_json("$have"@, Agg::Count(field));
    let of = counting(input, order, field);
    let all = seq![("node"@, formal::Json::Str("window"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "partition"@) == member(all, "partition"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "frame"@) == member(all, "frame"@));
    assert(get(j, "aggs"@) == member(all, "aggs"@));
    assert(get(j, "reset"@) == member(all, "reset"@));
    assert(get(j, "before"@) == member(all, "before"@));
    assert(get(j, "after"@) == member(all, "after"@));
    assert(get(j, "missing_key"@) == member(all, "missing_key"@));
    assert(get(j, "list_key"@) == member(all, "list_key"@));
    lemma_window_says(j, p);
    lemma_frame(Frame::All, p->Window_frame);
    assert(seq![have][0] == have);
    let a = p->Window_aggs[0];
    lemma_reads_count(have, have_name(), field, a);
    let none: Seq<(Term, bool)> = Seq::empty();
    lemma_reads_order(order, none, p->Window_order);
    assert(reads(field, c) && says_term(field.formal(), a.of->0));
}

// ---- An order of rows of rows
/// The tables at some places, in that order.
pub(in crate::spl) open spec fn turned<A>(all: Seq<A>, found: Seq<int>) -> Seq<A> {
    found.map_values(|i: int| all[i])
}

/// Of tables put one after the other in another order, there is an order of the rows that gives
/// them in the first one.
#[verifier::spinoff_prover]
proof fn lemma_flat_turned<A>(pieces: Seq<Seq<A>>, found: Seq<int>) -> (back: Seq<int>)
    requires
        is_order(found, pieces.len()),
    ensures
        turned(pieces, found).flatten().len() == pieces.flatten().len(),
        is_order(back, pieces.flatten().len()),
        forall|k: int|
            0 <= k < back.len() ==> turned(pieces, found).flatten()[#[trigger] back[k]]
                == pieces.flatten()[k],
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        assert(turned(pieces, found) =~= pieces);
        assert(pieces.flatten() =~= Seq::<A>::empty());
        Seq::empty()
    } else {
        let n = pieces.len() - 1;
        lemma_order_has(found, pieces.len(), n);
        let p = choose|p: int| 0 <= p < found.len() && found[p] == n;
        let less = found.remove(p);
        assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] less[i] < n by {
            let k = if i < p {
                i
            } else {
                i + 1
            };
            assert(less[i] == found[k]);
            assert(found[k] != found[p]);
        }
        assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] less[i]
            != #[trigger] less[j] by {
            let k = if i < p {
                i
            } else {
                i + 1
            };
            let l = if j < p {
                j
            } else {
                j + 1
            };
            assert(less[i] == found[k] && less[j] == found[l]);
            assert(found[k] != found[l]);
        }
        let (init, last) = (pieces.drop_last(), pieces.last());
        let back = lemma_flat_turned(init, less);
        let t1 = turned(init, less);
        let (a, b) = (t1.subrange(0, p), t1.subrange(p, n));
        let t = turned(pieces, found);
        assert(t =~= (a + seq![last]) + b) by {
            assert forall|i: int| 0 <= i < pieces.len() implies #[trigger] t[i] == ((a + seq![last])
                + b)[i] by {
                if i < p {
                    assert(less[i] == found[i]);
                    assert(a[i] == init[less[i]]);
                } else if i > p {
                    assert(less[i - 1] == found[i]);
                    assert(b[i - 1 - p] == init[less[i - 1]]);
                }
            }
        }
        assert(t1 =~= a + b);
        assert(pieces =~= init + seq![last]);
        assert(seq![last].flatten() =~= last) by {
            reveal_with_fuel(Seq::flatten, 2);
            assert(seq![last].drop_first() =~= Seq::<Seq<A>>::empty());
        }
        vstd::seq_lib::lemma_flatten_concat(a + seq![last], b);
        vstd::seq_lib::lemma_flatten_concat(a, seq![last]);
        vstd::seq_lib::lemma_flatten_concat(a, b);
        vstd::seq_lib::lemma_flatten_concat(init, seq![last]);
        let (x, y) = (a.flatten(), b.flatten());
        let (first, width, before) = (
            x.len() as int,
            last.len() as int,
            init.flatten().len() as int,
        );
        assert(t.flatten() == x + last + y);
        assert(t1.flatten() == x + y);
        assert(pieces.flatten() == init.flatten() + last);
        let moved = Seq::new(
            (before + width) as nat,
            |k: int|
                if k < before {
                    if back[k] < first {
                        back[k]
                    } else {
                        back[k] + width
                    }
                } else {
                    first + (k - before)
                },
        );
        assert forall|k: int| 0 <= k < moved.len() implies 0 <= #[trigger] moved[k] < moved.len()
            && t.flatten()[moved[k]] == pieces.flatten()[k] by {
            if k < before {
                let j = back[k];
                assert(0 <= j < before);
                assert(t1.flatten()[j] == init.flatten()[k]);
                if j < first {
                    assert(t.flatten()[j] == x[j]);
                } else {
                    assert(t.flatten()[j + width] == y[j - first]);
                }
            } else {
                assert(t.flatten()[first + (k - before)] == last[k - before]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < moved.len() implies #[trigger] moved[i]
            != #[trigger] moved[j] by {
            if j < before {
                assert(back[i] != back[j]);
            }
        }
        moved
    }
}

/// A table in another order has a value of the field where it had one.
proof fn lemma_some_turned(rows: Seq<Record>, found: Seq<int>, c: Text)
    requires
        is_order(found, rows.len()),
    ensures
        some_has(turned(rows, found), c) == some_has(rows, c),
{
    let t = turned(rows, found);
    if some_has(rows, c) {
        let i = choose|i: int| 0 <= i < rows.len() && !(at_of(#[trigger] rows[i], c) is Missing);
        lemma_order_has(found, rows.len(), i);
        let k = choose|k: int| 0 <= k < found.len() && found[k] == i;
        assert(t[k] == rows[i]);
    }
    if some_has(t, c) {
        let k = choose|k: int| 0 <= k < t.len() && !(at_of(#[trigger] t[k], c) is Missing);
        assert(t[k] == rows[found[k]]);
    }
}

// ---- What the nodes give
/// Whether rows are those of an `mvexpand` of a table that is allowed, whose rows were taken in
/// some order.
pub(in crate::spl) open spec fn spread_loose(
    of: Whole,
    cols: Layout,
    c: Text,
    most: nat,
    may: spec_fn(Ground, Flow) -> bool,
    stays: spec_fn(Ground) -> bool,
) -> spec_fn(Ground, Tuples) -> bool {
    |g: Ground, rows: Tuples|
        exists|was: Flow, found: Seq<int>|
            #![trigger may(g, was), is_order(found, was.rows.len())]
            may(g, was) && was.cols == cols && rows_in(g, of, was) && is_order(
                found,
                was.rows.len(),
            ) && are_alike(
                rows.map_values(|t: Tuple| t.row),
                spread_said_of(turned(was.rows, found), c, most, stays(g)),
            )
}

/// One row that the node makes.
#[verifier::spinoff_prover]
proof fn lemma_loose_row(
    e: opentide_semantics::env::Env,
    rows: Tuples,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    span: spec_fn(Record) -> Value,
    c: Text,
    turn: Seq<int>,
    i: int,
    t: Tuple,
    all: Seq<Record>,
)
    requires
        frame is All,
        aggs.len() == 1,
        aggs[0].agg is Count && aggs[0].name == have_name(),
        is_order(turn, rows.len()),
        0 <= i < rows.len(),
        is_plain_row(rows[turn[i]].row),
        all == Seq::new(rows.len(), |k: int| rows[turn[k]].row),
        is_over(
            e,
            rows,
            aggs,
            frame,
            span,
            seq![Some(|row: Record| at_of(row, c))],
            seq![None],
            turn,
            i,
            t,
        ),
    ensures
        have_said(t.row, some_has(all, c)),
        t.row == with(rows[turn[i]].row, have_name(), at_of(t.row, have_name())),
{
    lemma_names();
    let was = rows[turn[i]].row;
    let value = |row: Record| at_of(row, c);
    let read: Seq<Option<spec_fn(Record) -> Value>> = seq![Some(value)];
    let meets: Seq<Option<spec_fn(Record) -> bool>> = seq![None];
    let framed = frame_rows(e, frame, rows, span, turn, i);
    assert(framed == turn);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_said_at(
                e,
                aggs[k],
                rows,
                turn,
                i,
                frame_rows(e, frame, rows, span, turn, i),
                read[k],
                meets[k],
                #[trigger] said[k],
            )) && t.row == over(was, Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])));
    assert(is_said_at(e, aggs[0], rows, turn, i, framed, read[0], meets[0], said[0]));
    lemma_some_counted(e, aggs[0], rows, turn, c, said[0]);
    assert(Seq::new(rows.len(), |k: int| rows[turn[k]].row) =~= super::spread_read::flow_rows(
        rows,
        turn,
    ));
    let set = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    assert(set =~= seq![(have_name(), said[0])]);
    assert(set.drop_last() =~= Seq::<(Text, Value)>::empty());
    reveal_with_fuel(over, 2);
    assert(t.row == with(was, have_name(), said[0]));
    assert(is_flat(one(said[0]))) by {
        assert(listed(said[0]) =~= seq![said[0]]);
    }
    lemma_written(was, have_name(), said[0]);
    lemma_reads_itself(t.row, have_name());
    assert(at_of(t.row, have_name()) == said[0]);
}

/// The node that counts the rows gives them in some order, each with whether some row has the
/// field: a table that is allowed, the places of its rows that give this order, and the rows.
#[verifier::spinoff_prover]
proof fn lemma_counted_told(
    all: Names,
    of: Whole,
    cols: Layout,
    input: formal::Json,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    c: Text,
    w: World,
    p: means::Plan,
    at: Scope,
) -> (r: (Flow, Seq<int>, Tuples))
    requires
        order_known(all, order, values),
        table_of(input, all, as_told(of, cols, order, values, may)),
        order is Unknown,
        is_read(c),
        has_plans(w, all),
        is_counting(p, input, c),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, opentide_semantics::env::Stop>(r.2),
        may(ground(w), r.0),
        r.0.cols == cols,
        rows_in(ground(w), of, r.0),
        is_order(r.1, r.0.rows.len()),
        r.2.len() == r.0.rows.len(),
        forall|i: int|
            0 <= i < r.2.len() ==> have_said((#[trigger] r.2[i]).row, some_has(r.0.rows, c))
                && r.2[i].row == with(
                r.0.rows[r.1[i]],
                have_name(),
                at_of(r.2[i].row, have_name()),
            ),
{
    hide(is_row);
    let told = as_told(of, cols, order, values, may);
    let g = ground(w);
    let (q, by, aggs) = (*p->Window_input, p->Window_order->Set_0, p->Window_aggs);
    lemma_table_of(w, input, q, at.part(0), all, told);
    let rows = gives_table(w, q, at.part(0))->Ok_0;
    let of_row = |row: Record| Seq::<Value>::empty();
    let good = |row: Record| is_plain_row(row);
    assert(flowing(g, of, cols, order, values, may, rows));
    let found = choose|found: Seq<int>| #[trigger]
        may_run(g, order, values, rows, found) && may(g, flow_in(cols, rows, found));
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        assert(is_row(g, of, cols, rows[i].row));
        reveal(is_row);
    }
    let value = |row: Record| at_of(row, c);
    let read: Seq<Option<spec_fn(Record) -> Value>> = seq![Some(value)];
    let meets: Seq<Option<spec_fn(Record) -> bool>> = seq![None];
    let span = |row: Record| Value::Missing;
    let frame = p->Window_frame;
    let x = aggs[0].of->0;
    let field = choose|field: Term| #[trigger] reads(field, c) && says_term(field.formal(), x);
    assert(reads_over(w, aggs, at, read, meets, good)) by {
        assert forall|here: Scope, k: int|
            #![trigger within(here, at), aggs[k]]
            within(here, at) && good(here.row) && 0 <= k < aggs.len() implies {
            &&& aggs[k].of matches Some(t) ==> gives(w, t, here, (read[k]->Some_0)(here.row))
            &&& aggs[k].condition matches Some(q) ==> tells(
                w,
                q,
                here,
                (meets[k]->Some_0)(here.row),
            )
        } by {
            lemma_reads_itself(here.row, c);
            assert(worth(w, field, here, one(column(Value::Map(here.row), c))));
        }
    }
    assert(frames_by(w, frame, at, span, good));
    lemma_window_whole(w, p, at, of_row, read, meets, span, good);
    let out = gives_table(w, p, at)->Ok_0;
    let turn = choose|turn: Seq<int>|
        #![trigger is_order(turn, rows.len())]
        {
            &&& is_order(turn, rows.len())
            &&& is_sorted(rows, turn, directions(w.env, by), of_row)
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
    let was = flow_in(cols, rows, found);
    let n = rows.len();
    assert forall|i: int| 0 <= i < was.rows.len() implies is_row(
        g,
        of,
        was.cols,
        #[trigger] was.rows[i],
    ) by {
        assert(was.rows[i] == rows[found[i]].row);
        assert(is_row(g, of, cols, rows[found[i]].row));
    }
    let places = Seq::new(n, |k: int| choose|i: int| 0 <= i < n && found[i] == turn[k]);
    assert forall|k: int| 0 <= k < n implies 0 <= #[trigger] places[k] < n && found[places[k]]
        == turn[k] by {
        lemma_order_has(found, n, turn[k]);
        let i = choose|i: int| 0 <= i < found.len() && found[i] == turn[k];
        assert(0 <= i < n && found[i] == turn[k]);
    }
    assert(is_order(places, n)) by {
        assert forall|a: int, b: int| 0 <= a < b < n implies #[trigger] places[a]
            != #[trigger] places[b] by {
            assert(turn[a] != turn[b]);
        }
    }
    let taken_rows = Seq::new(n, |k: int| rows[turn[k]].row);
    assert forall|i: int| 0 <= i < out.len() implies have_said(
        (#[trigger] out[i]).row,
        some_has(was.rows, c),
    ) && out[i].row == with(was.rows[places[i]], have_name(), at_of(out[i].row, have_name())) by {
        assert(good(rows[turn[i]].row));
        assert(is_over(w.env, rows, aggs, frame, span, read, meets, turn, i, out[i]));
        lemma_loose_row(w.env, rows, aggs, frame, span, c, turn, i, out[i], taken_rows);
        assert(turned(was.rows, places) =~= taken_rows) by {
            assert forall|k: int| 0 <= k < n implies #[trigger] turned(was.rows, places)[k]
                == taken_rows[k] by {
                assert(was.rows[places[k]] == rows[found[places[k]]].row);
            }
        }
        lemma_some_turned(was.rows, places, c);
        assert(was.rows[places[i]] == rows[found[places[i]]].row);
    }
    (was, places, out)
}

/// What the nodes of an `mvexpand` give, of rows in no known order.
#[verifier::spinoff_prover]
proof fn lemma_nodes_loose(
    all: Names,
    of: Whole,
    cols: Layout,
    input: formal::Json,
    j: formal::Json,
    a: formal::Json,
    b: formal::Json,
    d: formal::Json,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    c: Text,
    most: nat,
    test: Predicate,
    value: Term,
    stays: spec_fn(Ground) -> bool,
)
    requires
        order_known(all, order, values),
        table_of(input, all, as_told(of, cols, order, values, may)),
        order is Unknown,
        counts(a, input, c),
        is_node(b, "expand"@, opener(a, c)),
        most == 0 ==> d == b,
        most > 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(d, p) ==> (p matches means::Plan::Filter { input: q, condition } && says_plan(
                b,
                *q,
            ) && says(test.formal(), condition)),
        most > 0 ==> forall|w: World, here: Scope| #[trigger]
            has_plans(w, all) && has_place(here.row) ==> #[trigger] true_when(
                w,
                test,
                here,
                is_early(most)(here.row),
            ),
        maps(j, d, seq![(c, value.formal())], None, no_names()),
        forall|w: World, here: Scope|
            has_plans(w, all) && is_counted_row(here.row) ==> #[trigger] worth(
                w,
                value,
                here,
                or_else(at_of(here.row, c), left_of(here.row, c, stays(ground(w)))),
            ),
        is_read(c),
        forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols && 0 <= i < f.rows.len() ==> opens(f.rows[i], c),
    ensures
        table_of(j, all, spread_loose(of, cols, c, most, may, stays)),
{
    hide(opens);
    hide(given_by);
    hide(filled);
    hide(is_early);
    reveal(table_of);
    let next = spread_loose(of, cols, c, most, may, stays);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, all) && #[trigger] says_plan(j, p) implies (#[trigger] gives_table(
        w,
        p,
        at,
    ) matches Ok(rows) && next(ground(w), rows)) by {
        let g = ground(w);
        let cut = *p->Map_input;
        let under = at.part(0);
        let (open, below) = if most == 0 {
            (cut, under)
        } else {
            (*cut->Filter_input, under.part(0))
        };
        assert(says_plan(b, open));
        lemma_reads_opener(b, a, c, open);
        let n = *open->Expand_input;
        lemma_reads_counting(a, input, c, n);
        let (was, places, rows) = lemma_counted_told(
            all,
            of,
            cols,
            input,
            order,
            values,
            may,
            c,
            w,
            n,
            below.part(0),
        );
        let some = some_has(was.rows, c);
        let stay = stays(g);
        let v = expanded_missing(some || stay, c);
        assert(is_flat(one(v))) by {
            assert(listed(v) =~= seq![v]);
        }
        let taken_rows = turned(was.rows, places);
        let counted = rows.map_values(|t: Tuple| t.row);
        assert forall|i: int| 0 <= i < taken_rows.len() implies opens(
            #[trigger] taken_rows[i],
            c,
        ) by {
            assert(may(g, was));
            assert(taken_rows[i] == was.rows[places[i]]);
        }
        assert forall|i: int| 0 <= i < taken_rows.len() implies have_said(
            #[trigger] counted[i],
            some,
        ) && counted[i] == with(taken_rows[i], have_name(), at_of(counted[i], have_name())) by {
            assert(counted[i] == rows[i].row);
        }
        lemma_counted_rows(taken_rows, counted, c, most, v, some);
        assert forall|i: int| 0 <= i < rows.len() implies opens((#[trigger] rows[i]).row, c)
            && have_said(rows[i].row, some) by {
            assert(rows[i].row == counted[i]);
        }
        let pairs = seq![(c, value.formal())];
        lemma_loose_rows(rows, c, pairs, v, most, some);
        lemma_expand_tells(w, open, below, rows);
        let opened = spread(rows, opening(c));
        assert(gives_table(w, open, below) == Ok::<Tuples, opentide_semantics::env::Stop>(opened));
        let there = kept(opened, is_early(most));
        if most > 0 {
            let condition = cut->Filter_condition;
            assert forall|here: Scope|
                within(here, under) && has_place(here.row) implies #[trigger] tells(
                w,
                condition,
                here,
                is_early(most)(here.row),
            ) by {
                assert(true_when(w, test, here, is_early(most)(here.row)));
            }
            lemma_filter_on(w, cut, under, is_early(most), |row: Record| has_place(row));
        } else {
            reveal(is_early);
            lemma_all_kept(opened, is_early(most));
        }
        assert(gives_table(w, cut, under) == Ok::<Tuples, opentide_semantics::env::Stop>(there));
        let set = p->Map_set;
        let worths = |row: Record| seq![or_else(at_of(row, c), left_of(row, c, stay))];
        let good = |row: Record| is_counted_row(row) && have_said(row, some);
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] gives(
            w,
            set[k].1,
            here,
            worths(here.row)[k],
        ) by {
            assert(worth(w, value, here, or_else(at_of(here.row, c), left_of(here.row, c, stay))));
        }
        assert forall|i: int| 0 <= i < there.len() implies good((#[trigger] there[i]).row) by {
            lemma_kept_among(opened, is_early(most), i);
            let k = choose|k: int| 0 <= k < opened.len() && #[trigger] opened[k] == there[i];
            assert(has_place(opened[k].row) && have_said(opened[k].row, some));
        }
        lemma_map_on(w, p, at, worths, good);
        let out = spread_rows(rows, c, pairs, v, most);
        let got = gives_table(w, p, at)->Ok_0;
        assert(got =~= out) by {
            assert forall|i: int| 0 <= i < there.len() implies #[trigger] got[i] == out[i] by {
                let row = there[i].row;
                reveal(filled);
                assert(good(row));
                assert(left_of(row, c, stay) == v);
                assert(Seq::new(1, |k: int| (pairs[k].0, worths(row)[k])) =~= Seq::new(
                    set.len(),
                    |k: int| (set[k].0, worths(row)[k]),
                ));
                assert(filled(c, pairs, v)(row) == set_on(row, set, None, no_names(), worths(row)));
            }
        }
        assert(rows.map_values(|t: Tuple| given_by(t.row, c, most, v)) =~= counted.map_values(
            |row: Record| given_by(row, c, most, v),
        ));
        lemma_some_turned(was.rows, places, c);
        lemma_alike_follow(
            got.map_values(|t: Tuple| t.row),
            counted.map_values(|row: Record| given_by(row, c, most, v)).flatten(),
            spread_said_of(taken_rows, c, most, stay),
        );
        assert(may(g, was) && was.cols == cols && is_order(places, was.rows.len()));
        assert(next(g, got));
    }
}

/// The rows of the nodes are a table that the meaning allows, in some order.
#[verifier::spinoff_prover]
proof fn lemma_allowed_loose(
    me: Lowering,
    cols: Layout,
    of: Stage,
    first: bool,
    name: Text,
    most: nat,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    rows: Tuples,
)
    requires
        of.does matches Does::Mvexpand(Some(n)) && n@ == name,
        told_spread(cols, of, name),
        most_of(of) == Some(most),
        cols.elements == Map::<Text, Text>::empty(),
        reached(me.whole(), cols, of, may),
        spread_loose(me.whole(), cols, column_of(name), most, may, stays_open(of.starts, name))(
            g,
            rows,
        ),
    ensures
        flowing(
            g,
            me.whole(),
            spread_cols(cols, name),
            Running::Unknown,
            |g: Ground, row: Record| Seq::<Value>::empty(),
            given(me.whole(), of, first, may),
            rows,
        ),
{
    hide(given_by);
    hide(is_row);
    hide(row_alike);
    reveal(told_spread);
    let (whole, c, to) = (me.whole(), column_of(name), spread_cols(cols, name));
    let s = asks_of(g, whole);
    let stay = stays_open(of.starts, name)(g);
    let out = rows.map_values(|t: Tuple| t.row);
    let (was, places) = choose|was: Flow, places: Seq<int>|
        #![trigger may(g, was), is_order(places, was.rows.len())]
        may(g, was) && was.cols == cols && rows_in(g, whole, was) && is_order(
            places,
            was.rows.len(),
        ) && are_alike(out, spread_said_of(turned(was.rows, places), c, most, stay));
    let some = some_has(was.rows, c) || stay;
    assert(some == has_column(s, of, "mvexpand"@, was.rows, c, name));
    lemma_some_turned(was.rows, places, c);
    let v = expanded_missing(some, c);
    let f = |row: Record| expanded(some, c, most, row);
    let pieces = was.rows.map_values(f);
    let like = |row: Record| is_like(g, whole, to, row);
    assert forall|j: int| 0 <= j < was.rows.len() implies given_by(
        #[trigger] was.rows[j],
        c,
        most,
        v,
    ) == pieces[j] && forall|i: int| 0 <= i < pieces[j].len() ==> like(#[trigger] pieces[j][i]) by {
        assert(is_row(g, whole, cols, was.rows[j]));
        assert(in_reach(s, cols, of, was.rows[j]));
        lemma_gives(g, whole, cols, name, was.rows[j], most, some);
    }
    let h = |row: Record| given_by(row, c, most, v);
    let said_pieces = turned(was.rows, places).map_values(h);
    assert(said_pieces =~= turned(pieces, places)) by {
        assert forall|k: int| 0 <= k < places.len() implies #[trigger] said_pieces[k] == turned(
            pieces,
            places,
        )[k] by {
            assert(given_by(was.rows[places[k]], c, most, v) == pieces[places[k]]);
        }
    }
    let said = turned(pieces, places).flatten();
    assert(spread_said_of(turned(was.rows, places), c, most, stay) == said);
    assert forall|j: int, i: int|
        0 <= j < turned(pieces, places).len() && 0 <= i < turned(
            pieces,
            places,
        )[j].len() implies like(#[trigger] turned(pieces, places)[j][i]) by {
        let k = places[j];
        assert(turned(pieces, places)[j] == pieces[k]);
        assert(given_by(was.rows[k], c, most, v) == pieces[k]);
        assert(like(pieces[k][i]));
    }
    lemma_all_flat(turned(pieces, places), like);
    assert forall|i: int| 0 <= i < rows.len() implies is_row(g, whole, to, (#[trigger] rows[i]).row)
        && is_plain_row(rows[i].row) && same_row(to, out[i], said[i]) by {
        assert(out[i] == rows[i].row);
        assert(row_alike(out[i], said[i]));
        assert(like(said[i]));
        let a = choose|like: Record| #[trigger]
            is_row(g, whole, to, like) && row_alike(like, said[i]);
        assert(row_alike(out[i], a) && is_plain_row(out[i])) by {
            reveal(row_alike);
        }
        lemma_alike_row(g, whole, to, a, out[i]);
        lemma_alike_same(to, out[i], said[i]);
    }
    let back = lemma_flat_turned(pieces, places);
    let more = given(whole, of, first, may);
    let none = |g: Ground, row: Record| Seq::<Value>::empty();
    assert(may_run(g, Running::Unknown, none, rows, back));
    let after = flow_in(to, rows, back);
    assert(place_of(cols, name) == c);
    assert(was.rows.map_values(|row: Record| expanded(some, c, most, row)) =~= pieces);
    assert(same_rows(to, after.rows, pieces.flatten())) by {
        assert forall|k: int| 0 <= k < after.rows.len() implies same_row(
            to,
            #[trigger] after.rows[k],
            pieces.flatten()[k],
        ) by {
            let i = back[k];
            assert(after.rows[k] == out[i]);
            assert(same_row(to, out[i], said[i]));
            assert(said[i] == pieces.flatten()[k]);
        }
    }
    if let Does::Mvexpand(field) = of.does {
        assert(mvexpand_command(s, of, field, first, was, after));
    }
    assert(command(s, of, first, was, after));
    assert(more(g, after));
}

/// The table after an `mvexpand` of rows in no known order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_spread_loose(
    me: Lowering,
    from: Table,
    to: Table,
    of: Stage,
    first: bool,
    name: Text,
    most: nat,
    a: formal::Json,
    b: formal::Json,
    d: formal::Json,
    test: Predicate,
    value: Term,
)
    requires
        of.does matches Does::Mvexpand(Some(n)) && n@ == name,
        told_spread(cols_of(from), of, name),
        most_of(of) == Some(most),
        from.order is Unknown,
        counts(a, from.plan.formal(), column_of(name)),
        is_node(b, "expand"@, opener(a, column_of(name))),
        most == 0 ==> d == b,
        most > 0 ==> forall|p: means::Plan| #[trigger]
            says_plan(d, p) ==> (p matches means::Plan::Filter { input: q, condition } && says_plan(
                b,
                *q,
            ) && says(test.formal(), condition)),
        most > 0 ==> forall|w: World, here: opentide_semantics::env::Scope|
            has_plans(w, names(me)) && has_place(here.row) ==> #[trigger] true_when(
                w,
                test,
                here,
                is_early(most)(here.row),
            ),
        maps(to.plan.formal(), d, seq![(column_of(name), value.formal())], None, no_names()),
        forall|w: World, here: opentide_semantics::env::Scope|
            has_plans(w, names(me)) && is_counted_row(here.row) ==> #[trigger] worth(
                w,
                value,
                here,
                or_else(
                    at_of(here.row, column_of(name)),
                    left_of(here.row, column_of(name), stays_open(of.starts, name)(ground(w))),
                ),
            ),
        cols_of(to) == spread_cols(cols_of(from), name),
        to.order is Unknown,
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    let (whole, cols, all, c) = (me.whole(), cols_of(from), names(me), column_of(name));
    super::pins::lemma_places_read(cols);
    assert(is_read(c));
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(me, from, may) && reached(whole, cols, of, may) implies flows(
        me,
        to,
        given(whole, of, first, may),
    ) by {
        reveal(flows);
        let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
            order_known(all, from.order, values) && table_of(
                from.plan.formal(),
                all,
                as_told(whole, cols, from.order, values, may),
            );
        assert forall|g: Ground, f: Flow, i: int|
            #![trigger may(g, f), f.rows[i]]
            may(g, f) && f.cols == cols && 0 <= i < f.rows.len() implies opens(f.rows[i], c) by {
            assert(in_reach(asks_of(g, whole), cols, of, f.rows[i]));
            reveal(super::spread_told::spread_in_reach);
            assert(super::spread_told::spread_in_reach(name, f.rows[i]));
        }
        lemma_nodes_loose(
            all,
            whole,
            cols,
            from.plan.formal(),
            to.plan.formal(),
            a,
            b,
            d,
            from.order,
            values,
            may,
            c,
            most,
            test,
            value,
            stays_open(of.starts, name),
        );
        let more = given(whole, of, first, may);
        let none = |g: Ground, row: Record| Seq::<Value>::empty();
        let (one_way, next) = (
            spread_loose(whole, cols, c, most, may, stays_open(of.starts, name)),
            as_told(whole, cols_of(to), to.order, none, more),
        );
        assert forall|g: Ground, rows: Tuples| #[trigger] one_way(g, rows) implies next(
            g,
            rows,
        ) by {
            lemma_allowed_loose(me, cols, of, first, name, most, may, g, rows);
        }
        lemma_table_less(to.plan.formal(), all, one_way, next);
        assert(order_known(all, to.order, none));
    }
}

} // verus!
