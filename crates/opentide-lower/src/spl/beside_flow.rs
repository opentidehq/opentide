//! What a table whose rows have the values of some aggregates beside them says of the table
//! before it: the `window` of `eventstats` and `streamstats`.
//!
//! What is proved: where the node's keys read the fields after `by`, its aggregates are those
//! that are asked ([`is_window`]), and no key of the order is a column that it writes, its rows
//! are those of every table that is allowed before it, in their order, each with what Splunk's
//! functions give of the rows with its key among those that it reads ([`Seen`]), or with nothing where it lacks one ([`sits_beside`],
//! [`lemma_beside_flow`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Stop, Table as Tuples, is_order, taken};
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Record, Text, Value, column as column_at, one, over};
use opentide_semantics::words::{Dir, ListKey, MissingKey, Place};
use vstd::prelude::*;

use super::Lowering;
use super::beside_key::{lemma_has_key, lemma_same_key};
use super::beside_seen::{
    Seen, frame_of, is_short, lemma_frame_rows, lemma_parted, order_so, parted, seen_at, untied,
    values_in, ways_in,
};
use super::cells::{cell, is_plain_row, lemma_reads_itself};
use super::counted_flow::{
    ask_read, asks_read, is_ask, keys_read, lemma_ask_so, lemma_key_gives, reads_texts,
};
use super::counted_gives::{is_unordered, lemma_gives_bag, lemma_ready_bag};
use super::counted_rows::{lemma_arranged_bag, rows_in_turn};
use super::counted_said::{
    asks_told, is_told, lemma_ask_told, lemma_over_cells, lemma_well_flat, most_values, rows_at,
    texts_found, well,
};
use super::counted_sums::is_ready;
use super::counted_table::{few_texts, lemma_fewer_texts};
use super::counted_tests::{Source, lemma_reached_bag, row_reached, rows_reached};
use super::firsts::lemma_reads_order;
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, keys_known, lemma_a_flow, may_run,
    names as plans_of, names_field, order_known, rows_in, ways,
};
use super::held::{Whole, is_flat};
use super::meaning::Layout;
use super::meaning::stages::rows::row_key;
use super::meaning::stages::statistics::{Asked, gives as gives_of, held_in, of_key, read_of};
use super::meaning::stages::{Flow, Searched};
use super::pins::runs_by_none;
use super::table::{Running, Table, runs_by};
use crate::form::Term;
use crate::form::Value as _;
use crate::made::nodes::says_order;
use crate::made::{says_plan, says_term};
use crate::told::arranged::{arranged, lemma_order_has};
use crate::told::besides::{
    besides, framed_at, has_all, is_beside, is_part, is_said_beside, key_at, lemma_besides,
    reads_frame, row_beside,
};
use crate::told::gives;
use crate::told::plans::{Ground, ground, has_plans, lemma_table_of, table_of};
use crate::told::repeated::each_told;
use crate::told::rows::{directions, is_sorted, stands, within};
use crate::told::windowed::lemma_filter_once;
use crate::told::windows::all_rows_are;
use crate::told::worth;

verus! {

// ---- What is said
/// A row with some values in it.
pub open spec fn said_row(row: Record, names: Seq<Text>, said: Seq<Value>) -> Record {
    over(row, Seq::new(names.len(), |k: int| (names[k], said[k])))
}

/// Whether these are what the aggregates give beside a row: nothing where it lacks a key.
pub(in crate::spl) open spec fn is_given_beside(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    rows: Seq<Record>,
    row: Record,
    said: Seq<Value>,
) -> bool {
    &&& said.len() == asks.len()
    &&& forall|k: int|
        0 <= k < asks.len() ==> is_one_beside(s, cols, by, asks[k], rows, row, #[trigger] said[k])
}

/// The same of one of them.
pub(in crate::spl) open spec fn is_one_beside(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    ask: Asked,
    rows: Seq<Record>,
    row: Record,
    v: Value,
) -> bool {
    if row_key(s, cols, by, row) is None {
        v is Missing
    } else {
        let of = of_key(s, cols, by, rows, row);
        let most = texts_found(s, cols, of, ask.of).len();
        &&& gives_of(s, cols, of, false, ask, one(v))
        &&& well(cols, ask, v, most)
        &&& most <= most_values()
    }
}

/// Whether the rows of a table are those of another with the aggregates beside them.
pub(in crate::spl) open spec fn sits_beside(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    seen: Seen,
    was: Seq<Record>,
    now: Seq<Record>,
) -> bool {
    &&& now.len() == was.len()
    &&& forall|i: int|
        0 <= i < was.len() ==> sits(
            s,
            cols,
            by,
            asks,
            names,
            seen_at(s, cols, by, seen, was, i),
            was[i],
            #[trigger] now[i],
        )
}

/// The same of a row.
pub(in crate::spl) open spec fn sits(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    rows: Seq<Record>,
    row: Record,
    now: Record,
) -> bool {
    exists|said: Seq<Value>| #[trigger]
        is_given_beside(s, cols, by, asks, rows, row, said) && now == said_row(row, names, said)
}

/// What the table after is, for one that is allowed before it.
pub(in crate::spl) open spec fn beside_of(
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    seen: Seen,
    after: Layout,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && f.cols == after && rows_in(g, of, was)
                && sits_beside(asks_of(g, of), cols, by, asks, names, seen, was.rows, f.rows)
}

/// Whether the rows of a table are such that the aggregates beside them are proved.
pub(in crate::spl) open spec fn beside_ready(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    seen: Seen,
    rows: Seq<Record>,
) -> bool {
    &&& few_texts(s, cols, asks, rows)
    &&& rows_reached(s, cols, asks, rows)
    &&& forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < asks.len() ==> #[trigger] is_ready(
            asks[j],
            held_in(
                s,
                cols,
                of_key(s, cols, by, seen_at(s, cols, by, seen, rows, i), #[trigger] rows[i]),
                asks[j].of,
            ),
        )
}

/// Whether a plan is the node.
pub(in crate::spl) open spec fn is_window(
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    seen: Seen,
    p: means::Plan,
) -> bool {
    p matches means::Plan::Window { input, partition, order, frame, before, after, aggs, .. } && {
        &&& says_plan(from.plan.formal(), *input)
        &&& partition.terms.len() == by.len()
        &&& forall|k: int|
            0 <= k < by.len() ==> says_term(keys[k].formal(), #[trigger] partition.terms[k])
        &&& by.len() > 0 ==> partition.missing == Some(means::Choice::Set(MissingKey::Alone))
        &&& partition.list == means::Choice::Set(ListKey::Whole)
        &&& order_so(seen, from.order, order)
        &&& before is None && after is None && frame == frame_of(seen)
        &&& aggs.len() == asks.len()
        &&& forall|j: int|
            0 <= j < asks.len() ==> is_ask(
                cols_of(from),
                asks[j],
                names[j],
                terms[j],
                #[trigger] aggs[j],
            )
    }
}

// ---- The rows of a key
/// A filter of what is read of some numbers is what is read of those that pass.
proof fn lemma_read_filter(
    found: Seq<int>,
    f: spec_fn(int) -> Record,
    keep: spec_fn(Record) -> bool,
    pass: spec_fn(int) -> bool,
)
    requires
        forall|i: int| 0 <= i < found.len() ==> pass(#[trigger] found[i]) == keep(f(found[i])),
    ensures
        found.map_values(f).filter(keep) == found.filter(pass).map_values(f),
    decreases found.len(),
{
    reveal(Seq::filter);
    if found.len() > 0 {
        let (rest, last) = (found.drop_last(), found.last());
        assert forall|i: int| 0 <= i < rest.len() implies pass(#[trigger] rest[i]) == keep(
            f(rest[i]),
        ) by {
            assert(rest[i] == found[i]);
        }
        lemma_read_filter(rest, f, keep, pass);
        let all = found.map_values(f);
        assert(all.drop_last() =~= rest.map_values(f));
        assert(all.last() == f(last));
        assert(pass(found[found.len() - 1]) == keep(f(last)));
        let done = rest.filter(pass);
        assert(done.push(last).map_values(f) =~= done.map_values(f).push(f(last)));
    } else {
        assert(found.map_values(f).filter(keep) =~= found.filter(pass).map_values(f));
    }
}

/// A row that has the keys of another has the key that Splunk gives it.
pub(in crate::spl) proof fn lemma_key_of(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    rows: Tuples,
    j: int,
    r: int,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        0 <= j < rows.len(),
        0 <= r < rows.len(),
        has_all(keys_read(asks_of(g, of), cols, by), rows, r),
    ensures
        ({
            let (s, keys) = (asks_of(g, of), keys_read(asks_of(g, of), cols, by));
            (row_key(s, cols, by, rows[j].row) == row_key(s, cols, by, rows[r].row)) <==> has_all(
                keys,
                rows,
                j,
            ) && key_at(keys, rows, j) == key_at(keys, rows, r)
        }),
{
    hide(is_row);
    hide(row_key);
    lemma_has_key(g, of, cols, by, rows[j].row);
    lemma_has_key(g, of, cols, by, rows[r].row);
    if has_all(keys_read(asks_of(g, of), cols, by), rows, j) {
        lemma_same_key(g, of, cols, by, rows[j].row, rows[r].row);
    }
}

/// Tests that agree on each of some numbers keep the same of them.
proof fn lemma_same_members(of: Seq<int>, f: spec_fn(int) -> bool, g: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> f(#[trigger] of[i]) == g(of[i]),
    ensures
        of.filter(f) == of.filter(g),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let before = of.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies f(#[trigger] before[i]) == g(
            before[i],
        ) by {
            assert(before[i] == of[i]);
        }
        lemma_same_members(before, f, g);
        assert(f(of[of.len() - 1]) == g(of[of.len() - 1]));
    }
}

/// Of rows in an order, those with the key of one are the rows of the numbers whose rows have it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_key_filter(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    rows: Tuples,
    found: Seq<int>,
    r: int,
    pass: spec_fn(int) -> bool,
)
    requires
        forall|i: int|
            0 <= i < found.len() ==> pass(#[trigger] found[i]) == (row_key(
                asks_of(g, of),
                cols,
                by,
                rows[found[i]].row,
            ) == row_key(asks_of(g, of), cols, by, rows[r].row)),
    ensures
        of_key(asks_of(g, of), cols, by, arranged(rows, found), rows[r].row) == arranged(
            rows,
            found.filter(pass),
        ),
{
    hide(row_key);
    let s = asks_of(g, of);
    let f = |i: int| rows[i].row;
    let k = row_key(s, cols, by, rows[r].row);
    let keep = |row: Record| row_key(s, cols, by, row) == k;
    let same = |i: int| row_key(s, cols, by, rows[i].row) == k;
    lemma_read_filter(found, f, keep, same);
    lemma_same_members(found, same, pass);
    assert(arranged(rows, found) =~= found.map_values(f));
    super::cells::lemma_same_filter(
        arranged(rows, found),
        keep,
        |row: Record| row_key(s, cols, by, row) == row_key(s, cols, by, rows[r].row),
    );
    assert(arranged(rows, found.filter(pass)) =~= found.filter(pass).map_values(f));
}

/// The rows of some that have the key of a row are, in some order, those that Splunk takes for it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_part_rows(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    rows: Tuples,
    found: Seq<int>,
    r: int,
    part: Seq<int>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        found.no_duplicates(),
        forall|i: int| 0 <= i < found.len() ==> 0 <= #[trigger] found[i] < rows.len(),
        0 <= r < rows.len(),
        has_all(keys_read(asks_of(g, of), cols, by), rows, r),
        part.no_duplicates(),
        forall|j: int| #[trigger]
            part.contains(j) <==> found.contains(j) && has_all(
                keys_read(asks_of(g, of), cols, by),
                rows,
                j,
            ) && key_at(keys_read(asks_of(g, of), cols, by), rows, j) == key_at(
                keys_read(asks_of(g, of), cols, by),
                rows,
                r,
            ),
    ensures
        rows_at(rows, part).to_multiset() == of_key(
            asks_of(g, of),
            cols,
            by,
            arranged(rows, found),
            rows[r].row,
        ).to_multiset(),
{
    hide(is_row);
    hide(row_key);
    let s = asks_of(g, of);
    let keys = keys_read(s, cols, by);
    let f = |i: int| rows[i].row;
    let k = row_key(s, cols, by, rows[r].row);
    let keep = |row: Record| row_key(s, cols, by, row) == k;
    let pass = |i: int| row_key(s, cols, by, rows[i].row) == k;
    lemma_read_filter(found, f, keep, pass);
    let ids = found.filter(pass);
    lemma_filter_once(found, pass);
    assert(of_key(s, cols, by, arranged(rows, found), rows[r].row) == ids.map_values(f)) by {
        assert(arranged(rows, found) =~= found.map_values(f));
        super::cells::lemma_same_filter(
            arranged(rows, found),
            keep,
            |row: Record| row_key(s, cols, by, row) == row_key(s, cols, by, rows[r].row),
        );
    }
    lemma_has_key(g, of, cols, by, rows[r].row);
    assert forall|j: int| ids.contains(j) <==> part.contains(j) by {
        if found.contains(j) {
            let i = choose|i: int| 0 <= i < found.len() && found[i] == j;
            assert(0 <= found[i] < rows.len());
            lemma_has_key(g, of, cols, by, rows[j].row);
            if has_all(keys, rows, j) {
                lemma_same_key(g, of, cols, by, rows[j].row, rows[r].row);
            }
        }
    }
    ids.lemma_multiset_has_no_duplicates();
    part.lemma_multiset_has_no_duplicates();
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert forall|j: int| ids.to_multiset().count(j) == part.to_multiset().count(j) by {
        assert(ids.contains(j) <==> part.contains(j));
    }
    assert(ids.to_multiset() =~= part.to_multiset());
    crate::told::pending::order::lemma_map_multiset(ids, part, f);
    assert(rows_at(rows, part) =~= part.map_values(f));
}

/// What a row of the node has beside it.
#[verifier::spinoff_prover]
proof fn lemma_sits(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    rows: Tuples,
    found: Seq<int>,
    o: int,
    seen: Seen,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    part: Seq<int>,
    t: opentide_semantics::env::Tuple,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        is_order(found, rows.len()),
        0 <= o < found.len(),
        names.len() == asks.len() && aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> is_told(cols, #[trigger] asks[j]),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == names[j],
        beside_ready(asks_of(g, of), cols, by, asks, seen, arranged(rows, found)),
        seen is UpTo ==> is_sorted(rows, found, ways, values) && parted(rows, ways, values),
        has_all(keys_read(asks_of(g, of), cols, by), rows, found[o]) ==> part.no_duplicates() && (
        seen is UpTo ==> is_sorted(rows, part, ways, values)) && forall|j: int| #[trigger]
            part.contains(j) <==> 0 <= j < rows.len() && has_all(
                keys_read(asks_of(g, of), cols, by),
                rows,
                j,
            ) && key_at(keys_read(asks_of(g, of), cols, by), rows, j) == key_at(
                keys_read(asks_of(g, of), cols, by),
                rows,
                found[o],
            ),
        is_beside(
            g.env,
            rows,
            keys_read(asks_of(g, of), cols, by),
            aggs,
            frame_of(seen),
            asks_told(asks_of(g, of), cols, asks),
            part,
            found[o],
            t,
        ),
    ensures
        sits(
            asks_of(g, of),
            cols,
            by,
            asks,
            names,
            seen_at(asks_of(g, of), cols, by, seen, arranged(rows, found), o),
            rows[found[o]].row,
            t.row,
        ),
{
    hide(is_row);
    hide(row_key);
    hide(has_all);
    hide(key_at);
    hide(few_texts);
    hide(rows_reached);
    hide(is_ready);
    hide(held_in);
    hide(well);
    hide(gives_of);
    hide(texts_found);
    hide(is_told);
    hide(stands);
    let (s, r) = (asks_of(g, of), found[o]);
    let keys = keys_read(s, cols, by);
    let told = asks_told(s, cols, asks);
    let all = arranged(rows, found);
    let before = seen_at(s, cols, by, seen, all, o);
    let row = rows[r].row;
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && t.row == row_beside(row, aggs, said) && is_said_beside(
            g.env,
            rows,
            keys,
            frame_of(seen),
            told,
            part,
            r,
            said,
        );
    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= Seq::new(
        names.len(),
        |k: int| (names[k], said[k]),
    ));
    lemma_arranged_bag(rows, found);
    lemma_has_key(g, of, cols, by, row);
    assert(has_all(keys, rows, r) <==> row_key(s, cols, by, row) is Some) by {
        reveal(has_all);
    }
    assert forall|k: int| 0 <= k < asks.len() implies is_one_beside(
        s,
        cols,
        by,
        asks[k],
        before,
        row,
        #[trigger] said[k],
    ) by {
        if has_all(keys, rows, r) {
            let i = choose|i: int|
                0 <= i < part.len() && #[trigger] part[i] == r && forall|k: int|
                    0 <= k < said.len() ==> told(
                        k,
                        rows,
                        framed_at(g.env, frame_of(seen), rows, part, i),
                        #[trigger] said[k],
                    );
            let mine = framed_at(g.env, frame_of(seen), rows, part, i);
            assert(told(k, rows, mine, said[k]));
            let (a, b) = (rows_at(rows, mine), of_key(s, cols, by, before, row));
            lemma_frame_rows(g, of, cols, by, seen, ways, values, rows, found, o, part, i);
            assert(all[o] == row);
            assert(is_ready(asks[k], held_in(s, cols, b, asks[k].of)));
            lemma_ready_bag(s, cols, b, a, asks[k]);
            assert(is_told(cols, asks[k]));
            assert(is_unordered(asks[k].function)) by {
                reveal(is_told);
            }
            lemma_gives_bag(s, cols, a, b, asks[k], one(said[k]));
            lemma_fewer_texts(s, cols, asks, rows, all, mine, k);
            assert(texts_found(s, cols, a, asks[k].of) == texts_found(s, cols, b, asks[k].of)) by {
                reveal(texts_found);
                super::counted_gives::lemma_held_bag(s, cols, a, b, asks[k].of);
            }
        }
    }
    assert(is_given_beside(s, cols, by, asks, before, row, said));
    assert(t.row == said_row(row, names, said));
}

// ---- One run
/// What the node gives in one run.
#[verifier::spinoff_prover]
proof fn lemma_window_node(
    me: Lowering,
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    seen: Seen,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Tuples,
) -> (r: (Seq<int>, spec_fn(Seq<Key>) -> Seq<int>))
    requires
        has_plans(w, plans_of(me)),
        me.elements() == Map::<Text, Text>::empty(),
        keys.len() == by.len(),
        names.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> is_told(cols_of(from), #[trigger] asks[j]),
        forall|k: int| 0 <= k < by.len() ==> reads_texts(me, from, #[trigger] by[k], keys[k]),
        asks_read(me, from, asks, terms),
        is_window(from, by, asks, names, keys, terms, seen, p),
        seen is UpTo ==> from.order is By && order_known(plans_of(me), from.order, values),
        gives_table(w, *p->Window_input, at.part(0)) == Ok::<Tuples, Stop>(rows),
        forall|i: int|
            0 <= i < rows.len() ==> is_row(
                ground(w),
                me.whole(),
                cols_of(from),
                (#[trigger] rows[i]).row,
            ) && row_reached(asks_of(ground(w), me.whole()), cols_of(from), asks, rows[i].row),
    ensures
        ({
            let s = asks_of(ground(w), me.whole());
            gives_table(w, p, at) matches Ok(out) && besides(
                w.env,
                rows,
                keys_read(s, cols_of(from), by),
                ways_in(seen, from.order),
                values_in(seen, ground(w), values),
                p->Window_aggs,
                frame_of(seen),
                asks_told(s, cols_of(from), asks),
                r.0,
                r.1,
                out,
            )
        }),
{
    hide(is_row);
    hide(super::counted_said::asks_so);
    hide(asks_read);
    hide(is_ask);
    hide(is_told);
    hide(row_reached);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let good = |row: Record| is_row(g, of, cols, row) && row_reached(s, cols, asks, row);
    let read = keys_read(s, cols, by);
    let told = asks_told(s, cols, asks);
    let places = values_in(seen, g, values);
    let (partition, aggs, o) = (p->Window_partition, p->Window_aggs, p->Window_order->Set_0);
    assert(p->Window_order is Set && directions(w.env, o) == ways_in(seen, from.order)) by {
        if let (Seen::UpTo(..), Running::By(held)) = (seen, from.order) {
            let j = choose|j: opentide_semantics::json::Json| #[trigger]
                says_order(j, p->Window_order) && runs_by(j, held@);
            lemma_reads_order(j, held@, p->Window_order);
        }
        assert(seen is All ==> directions(w.env, o) =~= Seq::empty());
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < o.len() implies #[trigger] gives(
        w,
        o[k].by,
        here,
        places(here.row)[k],
    ) by {
        if let (Seen::UpTo(..), Running::By(held)) = (seen, from.order) {
            let j = choose|j: opentide_semantics::json::Json| #[trigger]
                says_order(j, p->Window_order) && runs_by(j, held@);
            lemma_reads_order(j, held@, p->Window_order);
            assert(is_plain_row(here.row)) by {
                reveal(is_row);
            }
            assert(worth(w, held@[k].0, here, values(g, here.row)[k]));
            assert(says_term(held@[k].0.formal(), o[k].by));
        }
    }
    assert(forall|row: Record| #[trigger] places(row).len() == o.len()) by {
        if let (Seen::UpTo(..), Running::By(held)) = (seen, from.order) {
            let j = choose|j: opentide_semantics::json::Json| #[trigger]
                says_order(j, p->Window_order) && runs_by(j, held@);
            lemma_reads_order(j, held@, p->Window_order);
        }
    }
    assert forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k
            < partition.terms.len() implies #[trigger] gives(
        w,
        partition.terms[k],
        here,
        read(here.row)[k],
    ) by {
        assert(says_term(keys[k].formal(), partition.terms[k]));
        assert(reads_texts(me, from, by[k], keys[k]));
        lemma_key_gives(me, from, w, here, by, k, keys[k], partition.terms[k]);
    }
    assert(each_told(w, aggs, at, good, told)) by {
        reveal(each_told);
        assert forall|
            k: int,
            table: Tuples,
            members: Seq<int>,
            turn: opentide_semantics::env::Site,
            here: Scope,
        |
            0 <= k < aggs.len() && within(here, at) && crate::told::repeated::all_in(
                table,
                members,
                good,
            ) implies (#[trigger] opentide_semantics::aggregate::aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, aggs[k]),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && told(k, table, members, v)) by {
            let value = |row: Record| ask_read(cols, asks[k], read_of(s, cols, row, asks[k].of));
            assert(is_ask(cols, asks[k], names[k], terms[k], aggs[k]));
            assert(is_told(cols, asks[k]));
            lemma_ask_so(me, from, w, at, asks, terms, k, names[k], aggs[k], good, value);
            lemma_ask_told(
                w,
                s,
                cols,
                asks,
                k,
                aggs[k],
                at,
                good,
                value,
                table,
                members,
                turn,
                here,
            );
        }
    }
    assert forall|k: int| 0 <= k < aggs.len() implies reads_frame(#[trigger] aggs[k]) by {
        assert(is_ask(cols, asks[k], names[k], terms[k], aggs[k]));
        reveal(is_ask);
    }
    lemma_besides(w, p, at, read, places, told, good, rows)
}

/// A row with values beside it has under each other name what it had.
pub(in crate::spl) proof fn lemma_said_row(row: Record, names: Seq<Text>, said: Seq<Value>)
    requires
        is_plain_row(row),
        names.no_duplicates(),
        said.len() == names.len(),
        forall|k: int| 0 <= k < said.len() ==> is_flat(one(#[trigger] said[k])),
    ensures
        is_plain_row(said_row(row, names, said)),
        forall|k: int|
            0 <= k < names.len() ==> cell(said_row(row, names, said), #[trigger] names[k])
                == said[k],
        forall|n: Text|
            !names.contains(n) ==> #[trigger] cell(said_row(row, names, said), n) == cell(row, n),
{
    let other = Seq::new(names.len(), |k: int| (names[k], said[k]));
    lemma_over_cells(row, other);
    assert forall|k: int| 0 <= k < names.len() implies cell(
        said_row(row, names, said),
        #[trigger] names[k],
    ) == said[k] by {
        assert(other[k].0 == names[k]);
    }
    assert forall|n: Text| !names.contains(n) implies #[trigger] cell(said_row(row, names, said), n)
        == cell(row, n) by {
        assert forall|i: int| 0 <= i < other.len() implies (#[trigger] other[i]).0 != n by {
            assert(names.contains(names[i]));
        }
    }
}

/// What is beside a row is one value, a list of texts, or none.
pub(in crate::spl) proof fn lemma_given_flat(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    rows: Seq<Record>,
    row: Record,
    said: Seq<Value>,
)
    requires
        is_given_beside(s, cols, by, asks, rows, row, said),
        is_plain_row(row),
        names.no_duplicates(),
        names.len() == asks.len(),
    ensures
        is_plain_row(said_row(row, names, said)),
        forall|k: int|
            0 <= k < names.len() ==> cell(said_row(row, names, said), #[trigger] names[k])
                == said[k],
        forall|n: Text|
            !names.contains(n) ==> #[trigger] cell(said_row(row, names, said), n) == cell(row, n),
        forall|k: int| 0 <= k < said.len() ==> is_flat(one(#[trigger] said[k])),
{
    hide(row_key);
    hide(well);
    hide(gives_of);
    hide(texts_found);
    assert forall|k: int| 0 <= k < said.len() implies is_flat(one(#[trigger] said[k])) by {
        assert(is_one_beside(s, cols, by, asks[k], rows, row, said[k]));
        if row_key(s, cols, by, row) is Some {
            let of = of_key(s, cols, by, rows, row);
            lemma_well_flat(cols, asks[k], said[k], texts_found(s, cols, of, asks[k].of).len());
        }
    }
    lemma_said_row(row, names, said);
}

/// The values of the order's keys are those of the row before.
#[verifier::spinoff_prover]
proof fn lemma_same_place(
    me: Lowering,
    from: Table,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    g: Ground,
    names: Seq<Text>,
    row: Record,
    now: Record,
)
    requires
        from.order is By,
        order_known(plans_of(me), from.order, values),
        runs_by_none(from.order, names),
        is_plain_row(row),
        is_plain_row(now),
        forall|n: Text| !names.contains(n) ==> #[trigger] cell(now, n) == cell(row, n),
    ensures
        values(g, now) == values(g, row),
{
    if let Running::By(keys) = from.order {
        assert forall|k: int| 0 <= k < keys@.len() implies #[trigger] values(g, now)[k] == values(
            g,
            row,
        )[k] by {
            assert(keys@[k].0.formal() == keys@[k].0.formal());
            assert forall|name: Text|
                names_field(keys@[k].0.formal(), name) implies #[trigger] column_at(
                Value::Map(now),
                name,
            ) == column_at(Value::Map(row), name) by {
                lemma_reads_itself(now, name);
                lemma_reads_itself(row, name);
                if names.contains(name) {
                    let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
                    assert(!names_field(keys@[k].0.formal(), names[i]));
                }
            }
        }
        assert(values(g, now) =~= values(g, row));
    }
}

/// An order of the rows after is one of the rows before.
proof fn lemma_through(from: Seq<int>, found: Seq<int>, n: nat)
    requires
        is_order(from, n),
        is_order(found, n),
    ensures
        is_order(Seq::new(n, |i: int| from[found[i]]), n),
{
    let all = Seq::new(n, |i: int| from[found[i]]);
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] all[i] != #[trigger] all[j] by {
        assert(found[i] != found[j]);
        if found[i] < found[j] {
            assert(from[found[i]] != from[found[j]]);
        } else {
            assert(from[found[j]] != from[found[i]]);
        }
    }
}

/// Rows with the same values stand in the same order.
proof fn lemma_sorted_as(
    out: Tuples,
    found: Seq<int>,
    rows: Tuples,
    was: Seq<int>,
    by: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        is_sorted(out, found, by, values),
        found.len() == was.len(),
        forall|i: int|
            0 <= i < found.len() ==> values(out[#[trigger] found[i]].row) == values(
                rows[was[i]].row,
            ),
    ensures
        is_sorted(rows, was, by, values),
{
    assert forall|i: int, j: int| #![trigger was[i], was[j]] 0 <= i < j < was.len() implies !(
    stands(
        by,
        as_keys(values(rows[was[i]].row)),
        as_keys(values(rows[was[j]].row)),
        by.len(),
    ) is After) by {
        let (a, b) = (found[i], found[j]);
        assert(values(out[a].row) == values(rows[was[i]].row));
        assert(values(out[b].row) == values(rows[was[j]].row));
    }
}

/// And each order of the rows before is one of an order of those after.
pub(in crate::spl) proof fn lemma_back(from: Seq<int>, found: Seq<int>, n: nat) -> (r: Seq<int>)
    requires
        is_order(from, n),
        is_order(found, n),
    ensures
        is_order(r, n),
        forall|i: int| 0 <= i < n ==> from[#[trigger] r[i]] == found[i],
{
    let r = Seq::new(n, |i: int| choose|k: int| 0 <= k < n && from[k] == found[i]);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] r[i] < n && from[r[i]] == found[i] by {
        lemma_order_has(from, n, found[i]);
        let k = choose|k: int| 0 <= k < from.len() && from[k] == found[i];
        assert(0 <= k < n && from[k] == found[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] r[i] != #[trigger] r[j] by {
        assert(found[i] != found[j]);
    }
    r
}

/// The rows after in an order, each from the row that it was.
#[verifier::spinoff_prover]
proof fn lemma_sat(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    seen: Seen,
    ways: Seq<(Dir, Place)>,
    values: spec_fn(Record) -> Seq<Value>,
    rows: Tuples,
    from: Seq<int>,
    parts: spec_fn(Seq<Key>) -> Seq<int>,
    out: Tuples,
    found: Seq<int>,
    was: Seq<int>,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row),
        names.len() == asks.len() && aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> is_told(cols, #[trigger] asks[j]),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == names[j],
        besides(
            g.env,
            rows,
            keys_read(asks_of(g, of), cols, by),
            ways,
            values,
            aggs,
            frame_of(seen),
            asks_told(asks_of(g, of), cols, asks),
            from,
            parts,
            out,
        ),
        is_order(found, out.len()),
        is_order(was, rows.len()),
        forall|i: int| 0 <= i < out.len() ==> #[trigger] was[i] == from[found[i]],
        beside_ready(asks_of(g, of), cols, by, asks, seen, arranged(rows, was)),
        seen is UpTo ==> is_sorted(rows, was, ways, values) && parted(rows, ways, values),
    ensures
        sits_beside(
            asks_of(g, of),
            cols,
            by,
            asks,
            names,
            seen,
            arranged(rows, was),
            arranged(out, found),
        ),
{
    hide(is_row);
    hide(beside_ready);
    hide(sits);
    hide(is_beside);
    hide(is_told);
    hide(has_all);
    hide(key_at);
    hide(stands);
    let s = asks_of(g, of);
    let (before, after) = (arranged(rows, was), arranged(out, found));
    let keys = keys_read(s, cols, by);
    assert forall|i: int| 0 <= i < before.len() implies sits(
        s,
        cols,
        by,
        asks,
        names,
        seen_at(s, cols, by, seen, before, i),
        before[i],
        #[trigger] after[i],
    ) by {
        let (o, r) = (found[i], was[i]);
        assert(0 <= o < out.len() && r == from[o]);
        let part = parts(key_at(keys, rows, r));
        assert(out[o] == out[o]);
        if has_all(keys, rows, r) {
            assert(is_part(rows, keys, ways, values, key_at(keys, rows, r), part));
        }
        lemma_sits(
            g,
            of,
            cols,
            by,
            asks,
            names,
            aggs,
            rows,
            was,
            i,
            seen,
            ways,
            values,
            part,
            out[o],
        );
    }
}

// ---- The flow
/// Whether what is beside each row makes it one of the columns after.
pub(in crate::spl) open spec fn all_fit(
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    after: Layout,
) -> bool {
    forall|g: Ground, rows: Seq<Record>, row: Record, said: Seq<Value>|
        is_row(g, of, cols, row) && #[trigger] is_given_beside(
            asks_of(g, of),
            cols,
            by,
            asks,
            rows,
            row,
            said,
        ) ==> is_row(g, of, after, said_row(row, names, said))
}

/// The rows of one run are such a table's.
#[verifier::spinoff_prover]
proof fn lemma_beside_flowing(
    me: Lowering,
    from: Table,
    after: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    seen: Seen,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    aggs: Seq<means::Aggregate>,
    rows: Tuples,
    at: Seq<int>,
    parts: spec_fn(Seq<Key>) -> Seq<int>,
    out: Tuples,
)
    requires
        cols_of(from).elements == Map::<Text, Text>::empty(),
        order_known(plans_of(me), from.order, values),
        runs_by_none(from.order, names),
        names.no_duplicates(),
        names.len() == asks.len() && aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> is_told(cols_of(from), #[trigger] asks[j]),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == names[j],
        all_fit(me.whole(), cols_of(from), by, asks, names, after),
        forall|f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) ==> beside_ready(
                asks_of(g, me.whole()),
                cols_of(from),
                by,
                asks,
                seen,
                f.rows,
            ),
        flowing(g, me.whole(), cols_of(from), from.order, values, may, rows),
        besides(
            g.env,
            rows,
            keys_read(asks_of(g, me.whole()), cols_of(from), by),
            ways_in(seen, from.order),
            values_in(seen, g, values),
            aggs,
            frame_of(seen),
            asks_told(asks_of(g, me.whole()), cols_of(from), asks),
            at,
            parts,
            out,
        ),
        seen is UpTo ==> from.order is By && untied(cols_of(from), may),
    ensures
        flowing(
            g,
            me.whole(),
            after,
            from.order,
            values,
            beside_of(me.whole(), cols_of(from), by, asks, names, seen, after, may),
            out,
        ),
{
    hide(is_row);
    hide(beside_ready);
    hide(is_told);
    hide(sits_beside);
    hide(is_given_beside);
    hide(runs_by_none);
    hide(untied);
    hide(parted);
    hide(stands);
    hide(order_known);
    let (of, cols, n) = (me.whole(), cols_of(from), rows.len());
    let s = asks_of(g, of);
    let keys = keys_read(s, cols, by);
    let more = beside_of(of, cols, by, asks, names, seen, after, may);
    let first = lemma_a_flow(g, of, cols, from.order, values, may, rows);
    let back = lemma_back(at, first, n);
    let (order, mine) = (ways_in(seen, from.order), values_in(seen, g, values));
    if seen is UpTo {
        lemma_parted(g, of, cols, from.order, values, may, rows);
    }
    lemma_sat(
        g,
        of,
        cols,
        by,
        asks,
        names,
        aggs,
        seen,
        order,
        mine,
        rows,
        at,
        parts,
        out,
        back,
        first,
    );
    let (was, now) = (arranged(rows, first), arranged(out, back));
    // Each row after is one, and stands where it stood.
    assert forall|i: int| 0 <= i < n implies is_row(g, of, after, (#[trigger] out[i]).row) && (
    from.order is By ==> values(g, out[i].row) == values(g, rows[at[i]].row)) by {
        lemma_order_has(back, n, i);
        let k = choose|k: int| 0 <= k < back.len() && back[k] == i;
        assert(now[k] == out[i].row);
        assert(was[k] == rows[first[k]].row);
        assert(at[back[k]] == first[k]);
        let row = rows[at[i]].row;
        assert(is_row(g, of, cols, rows[at[i]].row));
        assert(sits(s, cols, by, asks, names, seen_at(s, cols, by, seen, was, k), was[k], now[k]))
            by {
            reveal(sits_beside);
        }
        let said = choose|said: Seq<Value>| #[trigger]
            is_given_beside(s, cols, by, asks, seen_at(s, cols, by, seen, was, k), was[k], said)
                && now[k] == said_row(was[k], names, said);
        assert(is_plain_row(row)) by {
            reveal(is_row);
        }
        lemma_given_flat(s, cols, by, asks, names, seen_at(s, cols, by, seen, was, k), row, said);
        if from.order is By {
            lemma_same_place(me, from, values, g, names, row, out[i].row);
        }
    }
    if let Running::By(held) = from.order {
        assert forall|found: Seq<int>| #[trigger]
            may_run(g, from.order, values, out, found) implies more(
            g,
            flow_in(after, out, found),
        ) by {
            let f0 = Seq::new(n, |i: int| at[found[i]]);
            lemma_through(at, found, n);
            let read = |row: Record| values(g, row);
            assert(is_sorted(rows, f0, ways(held@), read)) by {
                assert(is_sorted(out, found, ways(held@), read));
                assert forall|i: int| 0 <= i < n implies read(out[#[trigger] found[i]].row) == read(
                    rows[f0[i]].row,
                ) by {
                    let a = found[i];
                    assert(values(g, out[a].row) == values(g, rows[at[a]].row));
                }
                lemma_sorted_as(out, found, rows, f0, ways(held@), read);
            }
            assert(may_run(g, from.order, values, rows, f0));
            let was = flow_in(cols, rows, f0);
            assert(may(g, was));
            assert(rows_in(g, of, was)) by {
                assert forall|i: int| 0 <= i < was.rows.len() implies is_row(
                    g,
                    of,
                    cols,
                    #[trigger] was.rows[i],
                ) by {
                    assert(was.rows[i] == rows[f0[i]].row);
                }
            }
            lemma_sat(
                g,
                of,
                cols,
                by,
                asks,
                names,
                aggs,
                seen,
                order,
                mine,
                rows,
                at,
                parts,
                out,
                found,
                f0,
            );
        }
    } else {
        let f = flow_in(cols, rows, first);
        assert(may(g, f));
        assert(rows_in(g, of, f)) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies is_row(
                g,
                of,
                cols,
                #[trigger] f.rows[i],
            ) by {
                assert(f.rows[i] == rows[first[i]].row);
            }
        }
        assert(may_run(g, from.order, values, out, back));
        assert(more(g, flow_in(after, out, back)));
    }
}

/// A table with aggregates beside its rows says that of each table before it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_beside_flow(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    names: Seq<Text>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    seen: Seen,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        to.order == from.order,
        runs_by_none(from.order, names),
        names.no_duplicates(),
        names.len() == asks.len(),
        keys.len() == by.len(),
        forall|j: int| 0 <= j < asks.len() ==> is_told(cols_of(from), #[trigger] asks[j]),
        forall|k: int| 0 <= k < by.len() ==> reads_texts(me, from, #[trigger] by[k], keys[k]),
        asks_read(me, from, asks, terms),
        all_fit(me.whole(), cols_of(from), by, asks, names, cols_of(to)),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) ==> beside_ready(
                asks_of(g, me.whole()),
                cols_of(from),
                by,
                asks,
                seen,
                f.rows,
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_window(
                from,
                by,
                asks,
                names,
                keys,
                terms,
                seen,
                p,
            ),
        seen is UpTo ==> from.order is By && untied(cols_of(from), may),
    ensures
        flows(
            me,
            to,
            beside_of(me.whole(), cols_of(from), by, asks, names, seen, cols_of(to), may),
        ),
{
    hide(is_row);
    hide(few_texts);
    hide(asks_read);
    hide(is_ask);
    hide(is_told);
    hide(order_known);
    hide(cols_of);
    hide(all_fit);
    hide(runs_by_none);
    hide(besides);
    hide(untied);
    reveal(flows);
    let (of, cols, all, after) = (me.whole(), cols_of(from), plans_of(me), cols_of(to));
    let more = beside_of(of, cols, by, asks, names, seen, after, may);
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    let told = as_told(of, cols, from.order, values, may);
    let next = as_told(of, after, to.order, values, more);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            assert(is_window(from, by, asks, names, keys, terms, seen, p));
            let input = *p->Window_input;
            lemma_table_of(w, from.plan.formal(), input, at.part(0), all, told);
            let rows = gives_table(w, input, at.part(0))->Ok_0;
            assert(flowing(g, of, cols, from.order, values, may, rows));
            let found = lemma_a_flow(g, of, cols, from.order, values, may, rows);
            lemma_arranged_bag(rows, found);
            let f = flow_in(cols, rows, found);
            assert(may(g, f));
            assert(rows_reached(asks_of(g, of), cols, asks, f.rows));
            lemma_reached_bag(asks_of(g, of), cols, asks, f.rows, rows);
            let (from_at, parts) = lemma_window_node(
                me,
                from,
                by,
                asks,
                names,
                keys,
                terms,
                seen,
                values,
                w,
                p,
                at,
                rows,
            );
            let out = gives_table(w, p, at)->Ok_0;
            assert forall|j: int| 0 <= j < asks.len() implies (#[trigger] p->Window_aggs[j]).name
                == names[j] by {
                assert(is_ask(cols, asks[j], names[j], terms[j], p->Window_aggs[j]));
                reveal(is_ask);
            }
            lemma_beside_flowing(
                me,
                from,
                after,
                by,
                asks,
                names,
                seen,
                values,
                may,
                g,
                p->Window_aggs,
                rows,
                from_at,
                parts,
                out,
            );
        }
    }
}

} // verus!
