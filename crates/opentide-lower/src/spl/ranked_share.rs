//! `top` and `rare` with the share of each value.
//!
//! The rows that have every field are counted beside each, the rows of each `by` apart, and the
//! groups of them keep the greatest of that number, which is one in all rows of a `by`: the share
//! is the count times a hundred over it. So a row whose field has several values is one row of
//! the number, as Splunk has it. Of a limit and a `by` the first groups of each `by` are kept
//! ([`cut_each`](super::ranked_each::cut_each)).
//!
//! What is proved: [`shared`] gives what the meaning's `ranking` asks for ([`lemma_shared`]).
//!
//! Left out of what is said, by name ([`is_shared`], [`are_single`]): a field of `by` that may
//! hold a list (such a `by` keeps the lowering of `statistics.rs`, which opens it into rows), a
//! `percentfield` with a `*`, and one that is `_time` or `_indextime` or that holds a time. The
//! table is in reach where the count of each group times a hundred has 64 bits, and with a `by`
//! where it has no more rows than can be counted (`staged::table_in_reach`).
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::beside::hidden_name;
use super::beside::{Rows, window, with_columns};
#[cfg(verus_keep_ghost)]
use super::beside_flow::all_fit;
#[cfg(verus_keep_ghost)]
use super::beside_flow::{
    beside_of, beside_ready, is_given_beside, is_one_beside, lemma_beside_flow, said_row, sits,
    sits_beside,
};
#[cfg(verus_keep_ghost)]
use super::beside_rows::{beside_cols, beside_column, is_always, told_beside};
#[cfg(verus_keep_ghost)]
use super::beside_seen::Seen;
#[cfg(verus_keep_ghost)]
use super::beside_table::{is_beside_node, is_plain_write, lemma_direct_fit};
#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row, lemma_column_of, lemma_reads_itself, lemma_shown};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
use super::counted::{Ask, What, Word as Function, counted, places};
#[cfg(verus_keep_ghost)]
use super::counted::{
    all_tested, ask_columns, asked_all, groups_said, is_plain_item, is_plain_name, told_stats,
};
#[cfg(verus_keep_ghost)]
use super::counted_flow::{all_few, every_has, groups_of};
#[cfg(verus_keep_ghost)]
use super::counted_said::most_values;
#[cfg(verus_keep_ghost)]
use super::counted_said::{grouped_cols, is_told, lemma_after_place, texts_found, told_groups};
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
#[cfg(verus_keep_ghost)]
use super::firsts::first_each;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flows, is_given, is_row, lemma_a_flow, lemma_filtered_flow,
    lemma_mapped_flow, lemma_wider_flow, made_flow, may_run, names, order_known, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
use super::looked::all_there;
#[cfg(verus_keep_ghost)]
use super::looked::{asks_there, stands_on};
#[cfg(verus_keep_ghost)]
use super::looked_said::{are_there, seconds};
#[cfg(verus_keep_ghost)]
use super::mapped::{lemma_made_row, lemma_maps, lemma_maps_made, made_row, no_names, sets};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, field_of, shown};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{
    Asked, Of, Ranked, all_asked, asked, cells_of, grouped, has_keys, held_in, keys_said, members,
    names_of, ranking, said_again, times_in, values_of,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, column_of, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::pins::{is_held, lemma_alike_row, lemma_set_row, row_alike, set_layout};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Aggregation, Counts, Item, Reads, Stage};
#[cfg(verus_keep_ghost)]
use super::ranked::is_cut_of;
use super::ranked::{Asks, cut, joined};
use super::ranked_each::cut_each;
#[cfg(verus_keep_ghost)]
use super::ranked_each::unlimited;
#[cfg(verus_keep_ghost)]
use super::ranked_each::{by_values, each_of, is_each_of, lemma_each_flow};
#[cfg(verus_keep_ghost)]
use super::ranked_flow::{lemma_picked_flow, picked_of};
#[cfg(verus_keep_ghost)]
use super::ranked_said::{is_counted, picks, plainly};
#[cfg(verus_keep_ghost)]
use super::ranked_said::{rank_values, rank_ways};
#[cfg(verus_keep_ghost)]
use super::ranked_share_by::{by_cells, flat, lemma_shares_by};
#[cfg(verus_keep_ghost)]
use super::ranked_share_said::{
    all_asks, are_shared, has_name, have_all, have_rows, is_share_row, lemma_shares, part_asks,
    reads_bare, share_value, shares_cols, shares_fit,
};
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_known_held;
#[cfg(verus_keep_ghost)]
use super::table::Column;
#[cfg(verus_keep_ghost)]
use super::table::reads;
use super::table::{Kind, Running, Table, own, read_column, whole};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_table_less, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use crate::worked::{Work, work};

verus! {

// ---- What is said
/// Whether the column of the shares may be proved.
pub(in crate::spl) open spec fn is_shared(cols: Layout, name: Text) -> bool {
    &&& is_plain_name(name)
    &&& name != "_time"@ && name != "_indextime"@
    &&& !(known_of(cols, name).kind is Time)
}

/// Whether no field holds a time.
pub(in crate::spl) open spec fn are_untimed(cols: Layout, fields: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < fields.len() ==> !(known_of(cols, #[trigger] fields[i]).kind is Time)
}

/// What is asked, where it is proved: no field of `by` may hold a list.
pub(in crate::spl) open spec fn is_part(cols: Layout, of: Ranked) -> bool {
    &&& of.fields.len() > 0
    &&& of.has_count && of.has_percent && of.count != of.percent
    &&& keys_said(flat(of).fields) && are_untimed(cols, flat(of).fields)
    &&& !flat(of).fields.contains(of.count) && !flat(of).fields.contains(of.percent)
    &&& forall|i: int| 0 <= i < of.by.len() ==> !(known_of(cols, #[trigger] of.by[i])).list
    &&& is_plain_name(of.count) && is_shared(cols, of.percent)
}

// ---- The rows that have every field
/// The rows that have every field, of a table that is allowed.
pub(in crate::spl) open spec fn there_of(
    of: Whole,
    cols: Layout,
    fields: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && rows_in(g, of, was) && f == (Flow {
                rows: was.rows.filter(|row: Record| are_there(cols, row, fields)),
                cols,
            })
}

/// A table whose order is let go of is the table.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_let_go(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        cols_of(to) == cols_of(from),
        to.plan == from.plan,
        to.order is Unknown,
    ensures
        flows(me, to, may),
{
    hide(is_row);
    hide(cols_of);
    reveal(flows);
    let (of, cols) = (me.whole(), cols_of(from));
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), from.order, values) && table_of(
            from.plan.formal(),
            names(me),
            as_told(of, cols, from.order, values, may),
        );
    let (a, b) = (
        as_told(of, cols, from.order, values, may),
        as_told(of, cols, to.order, values, may),
    );
    assert forall|g: Ground, rows: opentide_semantics::env::Table| #[trigger] a(g, rows) implies b(
        g,
        rows,
    ) by {
        let found = lemma_a_flow(g, of, cols, from.order, values, may, rows);
        assert(may_run(g, to.order, values, rows, found) && may(g, flow_in(cols, rows, found)));
    }
    lemma_table_less(from.plan.formal(), names(me), a, b);
    assert(order_known(names(me), to.order, values));
}

/// The rows that the filter keeps.
#[verifier::spinoff_prover]
proof fn lemma_there_flow(
    me: Lowering,
    from: Table,
    to: Table,
    test: crate::form::Predicate,
    fields: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        cols_of(to) == cols_of(from),
        to.order == from.order,
        asks_there(me, from, test, fields),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(from.plan.formal(), *input) && crate::made::says(
                test.formal(),
                condition,
            )),
    ensures
        flows(me, to, there_of(me.whole(), cols_of(from), fields, may)),
{
    hide(is_row);
    hide(cols_of);
    hide(are_there);
    let (of, cols) = (me.whole(), cols_of(from));
    let some = |g: Ground, f: Flow| may(g, f) && rows_in(g, of, f);
    lemma_wider_flow(me, from, may, some);
    let holds = |g: Ground, row: Record| are_there(cols, row, fields);
    let more = there_of(of, cols, fields, may);
    assert(me.elements() == Map::<Text, Text>::empty()) by {
        reveal(flows);
    }
    assert forall|w: World, here: Scope|
        has_plans(w, names(me)) && is_row(ground(w), of, cols, here.row) && super::flows::is_among(
            some,
            ground(w),
            cols,
            here.row,
        ) implies #[trigger] crate::told::true_when(w, test, here, holds(ground(w), here.row)) by {
        assert(stands_on(me, from, w, here));
    }
    assert forall|g: Ground, f: Flow| #[trigger] some(g, f) && f.cols == cols implies more(
        g,
        Flow { rows: f.rows.filter(|row: Record| holds(g, row)), cols: f.cols },
    ) by {
        super::cells::lemma_same_filter(
            f.rows,
            |row: Record| holds(g, row),
            |row: Record| are_there(cols, row, fields),
        );
        assert(may(g, f));
    }
    lemma_filtered_flow(me, from, to, test, holds, some, more);
}

// ---- How many they are, beside each
/// A count of rows reads no value.
proof fn lemma_reads_none(s: Searched, cols: Layout, rows: Seq<Record>)
    ensures
        held_in(s, cols, rows, Of::Rows) == Seq::<Value>::empty(),
        texts_found(s, cols, rows, Of::Rows).len() == 0,
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_reads_none(s, cols, rows.drop_last());
        assert(held_in(s, cols, rows, Of::Rows) =~= Seq::<Value>::empty());
    }
    reveal(Seq::filter);
    assert(texts_found(s, cols, rows, Of::Rows) =~= Set::<Text>::empty());
}

/// The number beside a row is one that its column may hold, where it is written over whatever
/// was there.
#[verifier::spinoff_prover]
proof fn lemma_number_fit(whole: Whole, cols: Layout, of: Ranked)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        all_fit(
            whole,
            cols,
            of.by,
            all_asks(of),
            ask_columns(all_asks(of)),
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
        ),
{
    hide(is_row);
    hide(beside_cols);
    hide(known_of);
    hide(is_part);
    hide(is_given_beside);
    hide(said_row);
    let (asks, p) = (all_asks(of), of.percent);
    let names = ask_columns(asks);
    let c = Column { kind: Kind::Num, list: false, evaluated: false };
    assert(asks.len() == 1 && asks[0].name == p && names =~= seq![column_of(p)]);
    lemma_number_cols(cols, of);
    assert forall|g: Ground, rows: Seq<Record>, row: Record, said: Seq<Value>|
        is_row(g, whole, cols, row) && #[trigger] is_given_beside(
            asks_of(g, whole),
            cols,
            of.by,
            asks,
            rows,
            row,
            said,
        ) implies is_row(
        g,
        whole,
        beside_cols(cols, Seq::empty(), asks, 1),
        said_row(row, names, said),
    ) by {
        assert(said.len() == 1 && is_one_beside(
            asks_of(g, whole),
            cols,
            of.by,
            asks[0],
            rows,
            row,
            said[0],
        )) by {
            reveal(is_given_beside);
        }
        lemma_number_held(asks_of(g, whole), cols, of.by, asks[0], rows, row, said[0]);
        lemma_written_number(g, whole, cols, p, row, said);
    }
}

/// A count of rows beside a row is a whole number, or nothing.
#[verifier::spinoff_prover]
proof fn lemma_number_held(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    ask: Asked,
    rows: Seq<Record>,
    row: Record,
    v: Value,
)
    requires
        ask.function is Count && ask.of is Rows,
        is_one_beside(s, cols, by, ask, rows, row, v),
    ensures
        v is Int || v is Missing,
{
    hide(texts_found);
    hide(held_in);
    hide(super::meaning::stages::statistics::numbers_in);
    hide(super::meaning::stages::statistics::texts_in);
    hide(super::meaning::stages::rows::row_key);
    hide(super::meaning::stages::statistics::of_key);
}

/// So the row with it is one.
#[verifier::spinoff_prover]
proof fn lemma_written_number(
    g: Ground,
    whole: Whole,
    cols: Layout,
    name: Text,
    row: Record,
    said: Seq<Value>,
)
    requires
        is_row(g, whole, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        said.len() == 1,
        said[0] is Int || said[0] is Missing,
    ensures
        is_row(
            g,
            whole,
            set_layout(cols, name, Column { kind: Kind::Num, list: false, evaluated: false }),
            said_row(row, seq![column_of(name)], said),
        ),
{
    hide(is_row);
    let (p, v) = (column_of(name), said[0]);
    let c = Column { kind: Kind::Num, list: false, evaluated: false };
    let names = seq![p];
    let now = said_row(row, names, said);
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    assert(one(v) == v && is_flat(v) && is_held(c, v));
    super::beside_flow::lemma_said_row(row, names, said);
    lemma_set_row(g, whole, cols, row, name, c, v);
    let other = opentide_semantics::value::with(row, p, v);
    super::cells::lemma_written(row, p, v);
    assert(names[0] == p);
    assert forall|n: Text| n != p implies #[trigger] cell(now, n) == cell(row, n) by {
        assert(!names.contains(n));
    }
    assert(row_alike(now, other));
    lemma_alike_row(g, whole, set_layout(cols, name, c), other, now);
}

/// The table with the number beside each row.
#[verifier::spinoff_prover]
proof fn lemma_number_flow(
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Ranked,
    keys: Seq<Term>,
    terms: Seq<super::counted_tests::Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        from.order is Unknown,
        is_part(cols_of(from), of),
        is_beside_node(
            me,
            from,
            mid,
            of.by,
            all_asks(of),
            ask_columns(all_asks(of)),
            keys,
            terms,
            Seen::All,
        ),
        to.plan == mid.plan && to.order == mid.order,
        cols_of(to) == beside_cols(cols_of(from), Seq::empty(), all_asks(of), 1),
    ensures
        flows(
            me,
            to,
            beside_of(
                me.whole(),
                cols_of(from),
                of.by,
                all_asks(of),
                ask_columns(all_asks(of)),
                Seen::All,
                cols_of(to),
                may,
            ),
        ),
{
    hide(is_row);
    hide(cols_of);
    hide(super::counted_flow::is_ask);
    hide(super::beside_flow::is_window);
    hide(beside_cols);
    hide(all_fit);
    let (cols, asks, by) = (cols_of(from), all_asks(of), of.by);
    let at = ask_columns(asks);
    assert(asks.len() == 1 && at.len() == 1);
    assert(names_of(asks) =~= seq![of.percent]);
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    assert(is_told(cols, asks[0]));
    lemma_number_fit(me.whole(), cols, of);
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies beside_ready(
        asks_of(g, me.whole()),
        cols,
        by,
        asks,
        Seen::All,
        f.rows,
    ) by {
        lemma_reads_none(asks_of(g, me.whole()), cols, f.rows);
        assert forall|i: int| 0 <= i < f.rows.len() implies lemma_reads_none_of(
            asks_of(g, me.whole()),
            cols,
            super::meaning::stages::statistics::of_key(
                asks_of(g, me.whole()),
                cols,
                by,
                f.rows,
                #[trigger] f.rows[i],
            ),
        ) by {
            lemma_reads_none(
                asks_of(g, me.whole()),
                cols,
                super::meaning::stages::statistics::of_key(
                    asks_of(g, me.whole()),
                    cols,
                    by,
                    f.rows,
                    f.rows[i],
                ),
            );
        }
    }
    lemma_beside_flow(me, from, to, by, asks, at, keys, terms, Seen::All, may);
}

/// Nothing is read of these rows by a count of rows.
spec fn lemma_reads_none_of(s: Searched, cols: Layout, rows: Seq<Record>) -> bool {
    held_in(s, cols, rows, Of::Rows) == Seq::<Value>::empty()
}

/// What is known of the columns after.
#[verifier::spinoff_prover]
proof fn lemma_number_cols(cols: Layout, of: Ranked)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        ({
            let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
            &&& to == set_layout(
                cols,
                of.percent,
                Column { kind: Kind::Num, list: false, evaluated: false },
            )
            &&& known_of(to, of.percent) == (Column {
                kind: Kind::Num,
                list: false,
                evaluated: false,
            })
            &&& to.elements == cols.elements && to.clock == cols.clock
            &&& forall|n: Text| n != of.percent ==> #[trigger] known_of(to, n) == known_of(cols, n)
            &&& forall|n: Text| n != of.percent ==> #[trigger] place_of(to, n) == place_of(cols, n)
            &&& place_of(to, of.percent) == column_of(of.percent)
        }),
{
    reveal(beside_column);
    reveal_with_fuel(beside_cols, 2);
    let a = all_asks(of)[0];
    assert(a.name == of.percent);
    assert(is_always(Seq::empty(), a));
}

/// The one number beside a row that has its keys.
#[verifier::spinoff_prover]
proof fn lemma_one_number(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    ask: Asked,
    rows: Seq<Record>,
    row: Record,
    v: Value,
)
    requires
        ask.function is Count && ask.of is Rows,
        is_one_beside(s, cols, by, ask, rows, row, v),
        super::meaning::stages::rows::row_key(s, cols, by, row) is Some,
    ensures
        v == Value::Int(
            super::meaning::stages::statistics::of_key(s, cols, by, rows, row).len() as int,
        ),
{
    hide(texts_found);
    hide(held_in);
    hide(super::meaning::stages::statistics::numbers_in);
    hide(super::meaning::stages::statistics::texts_in);
    hide(super::meaning::stages::rows::row_key);
    hide(super::meaning::stages::statistics::of_key);
    assert(v is Int);
    assert(one(v) == v);
    let of = super::meaning::stages::statistics::of_key(s, cols, by, rows, row);
    assert(super::meaning::stages::statistics::gives(s, cols, of, false, ask, v));
    assert(super::meaning::stages::statistics::counts_rows(s, cols, of, ask.of, v));
    lemma_that_many(v, of.len() as int);
}

/// A whole number that is as many as these is their number.
proof fn lemma_that_many(v: Value, n: int)
    requires
        v is Int,
        super::meaning::stages::statistics::is_number(v, (n, 1)),
    ensures
        v == Value::Int(n),
{
    let m = v->Int_0;
    assert(m * (n, 1int).1 == (n, 1int).0);
    assert(m * 1 == m) by (nonlinear_arith);
    assert(m == n);
}

/// What stands in a row of such a table.
#[verifier::spinoff_prover]
proof fn lemma_number_row(
    s: Searched,
    cols: Layout,
    of: Ranked,
    rows: Seq<Record>,
    row: Record,
    now: Record,
)
    requires
        is_plain_row(row),
        sits(s, cols, of.by, all_asks(of), ask_columns(all_asks(of)), rows, row, now),
        super::meaning::stages::rows::row_key(s, cols, of.by, row) is Some,
    ensures
        cell(now, column_of(of.percent)) == Value::Int(
            super::meaning::stages::statistics::of_key(s, cols, of.by, rows, row).len() as int,
        ),
        forall|n: Text| n != column_of(of.percent) ==> #[trigger] cell(now, n) == cell(row, n),
        is_plain_row(now),
{
    hide(is_plain_row);
    hide(said_row);
    hide(is_one_beside);
    hide(cell);
    hide(column_of);
    hide(super::meaning::stages::rows::row_key);
    hide(super::meaning::stages::statistics::of_key);
    let (asks, by, p) = (all_asks(of), of.by, column_of(of.percent));
    let at = ask_columns(asks);
    assert(asks.len() == 1 && asks[0].name == of.percent);
    assert(at =~= seq![p]);
    let said = choose|said: Seq<Value>| #[trigger]
        is_given_beside(s, cols, by, asks, rows, row, said) && now == said_row(row, at, said);
    assert(is_one_beside(s, cols, by, asks[0], rows, row, said[0]));
    lemma_one_number(s, cols, by, asks[0], rows, row, said[0]);
    assert(said.len() == 1);
    assert(is_flat(one(said[0])));
    super::beside_flow::lemma_said_row(row, at, said);
    assert(at[0] == p);
    assert forall|n: Text| n != p implies #[trigger] cell(now, n) == cell(row, n) by {
        assert(!at.contains(n));
    }
}

/// What its fields are read as.
#[verifier::spinoff_prover]
proof fn lemma_number_cells(s: Searched, cols: Layout, of: Ranked, row: Record, now: Record, n: int)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        is_plain_row(row) && is_plain_row(now),
        cell(now, column_of(of.percent)) == Value::Int(n),
        forall|n: Text| n != column_of(of.percent) ==> #[trigger] cell(now, n) == cell(row, n),
    ensures
        ({
            let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
            &&& cells_of(s, cols, flat(of).fields)(row) == cells_of(s, to, flat(of).fields)(now)
            &&& values_of(
                super::meaning::stages::statistics::read_of(s, to, now, Of::Field(of.percent)),
            ) == seq![Value::Int(n)]
        }),
{
    hide(beside_cols);
    hide(known_of);
    hide(place_of);
    hide(is_part);
    hide(all_asks);
    hide(is_plain_row);
    hide(cell);
    let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
    lemma_number_cols(cols, of);
    assert(!flat(of).fields.contains(of.percent)) by {
        reveal(is_part);
    }
    lemma_number_keys(s, cols, to, flat(of), row, now);
    lemma_number_read(s, to, of.percent, now, n);
}

/// The number is read as it is.
#[verifier::spinoff_prover]
proof fn lemma_number_read(s: Searched, to: Layout, name: Text, now: Record, n: int)
    requires
        to.elements == Map::<Text, Text>::empty(),
        is_plain_row(now),
        place_of(to, name) == column_of(name),
        cell(now, column_of(name)) == Value::Int(n),
    ensures
        values_of(super::meaning::stages::statistics::read_of(s, to, now, Of::Field(name))) == seq![
            Value::Int(n),
        ],
{
    hide(is_plain_row);
    hide(cell);
    hide(place_of);
    hide(super::meaning::field);
    lemma_field_cell(s, to, now, name);
    assert(one(Value::Int(n)) == Value::Int(n));
    assert(listed(Value::Int(n)) =~= seq![Value::Int(n)]);
}

/// The fields are read as they were.
#[verifier::spinoff_prover]
proof fn lemma_number_keys(
    s: Searched,
    cols: Layout,
    to: Layout,
    of: Ranked,
    row: Record,
    now: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty() && to.elements == cols.elements,
        !of.fields.contains(of.percent),
        is_plain_row(row) && is_plain_row(now),
        forall|n: Text| n != of.percent ==> #[trigger] place_of(to, n) == place_of(cols, n),
        forall|n: Text| n != column_of(of.percent) ==> #[trigger] cell(now, n) == cell(row, n),
    ensures
        cells_of(s, cols, of.fields)(row) == cells_of(s, to, of.fields)(now),
{
    hide(is_plain_row);
    hide(cell);
    hide(super::meaning::field);
    hide(one);
    hide(place_of);
    hide(column_of);
    let (x, y) = (cells_of(s, cols, of.fields)(row), cells_of(s, to, of.fields)(now));
    assert forall|j: int| 0 <= j < of.fields.len() implies x[j] == y[j] by {
        let name = of.fields[j];
        assert(of.fields.contains(name));
        lemma_field_cell(s, cols, row, name);
        lemma_field_cell(s, to, now, name);
        lemma_plain_place(cols, name, of.percent);
    }
    assert(x =~= y);
}

/// Without elements a field stands under no other's column.
proof fn lemma_plain_place(cols: Layout, name: Text, other: Text)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        name != other,
    ensures
        place_of(cols, name) != column_of(other),
{
    lemma_column_of(name, other);
    lemma_column_of(other, name);
}

/// A row that has every field has one value in each field of `by`, none a list.
#[verifier::spinoff_prover]
proof fn lemma_by_scalar(g: Ground, whole: Whole, cols: Layout, of: Ranked, row: Record)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        is_row(g, whole, cols, row),
        are_there(cols, row, flat(of).fields),
    ensures
        ({
            let cells = cells_of(asks_of(g, whole), cols, flat(of).fields)(row);
            &&& cells.len() == flat(of).fields.len()
            &&& are_scalar(cells.take(of.by.len() as int))
        }),
{
    hide(is_row);
    hide(are_there);
    hide(super::meaning::field);
    hide(super::looked_said::side);
    hide(is_part);
    hide(known_of);
    hide(cells_of);
    hide(super::ranked_share_said::all_valued);
    hide(asks_of);
    let (s, all) = (asks_of(g, whole), flat(of).fields);
    assert(are_untimed(cols, all)) by {
        reveal(is_part);
    }
    lemma_bare(g, whole, cols, all, row);
    super::ranked_share_said::lemma_all_valued(s, cols, all, row);
    let cells = cells_of(s, cols, all)(row);
    assert(cells.len() == all.len()) by {
        reveal(cells_of);
    }
    let front = cells.take(of.by.len() as int);
    assert forall|t: int| 0 <= t < front.len() implies !(#[trigger] front[t] is Missing) && !(
    front[t] is List) by {
        let name = of.by[t];
        assert(all[t] == name);
        assert(front[t] == cells[t]);
        assert(values_of(cells[t]).len() > 0) by {
            reveal(super::ranked_share_said::all_valued);
        }
        assert(cells[t] == field_of(s, cols, row, name)) by {
            reveal(cells_of);
        }
        assert(!known_of(cols, name).list) by {
            reveal(is_part);
        }
        lemma_one_of(g, whole, cols, row, name);
    }
}

/// A value of a field that holds no list is none.
#[verifier::spinoff_prover]
proof fn lemma_one_of(g: Ground, whole: Whole, cols: Layout, row: Record, name: Text)
    requires
        is_row(g, whole, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        !known_of(cols, name).list,
    ensures
        !(field_of(asks_of(g, whole), cols, row, name) is List),
{
    hide(is_row);
    hide(known_of);
    hide(cell);
    hide(place_of);
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    lemma_field_cell(asks_of(g, whole), cols, row, name);
    lemma_known_held(g, whole, cols, row, name);
}

/// Whether each of some cells has one value.
pub(in crate::spl) open spec fn are_scalar(cells: Seq<Value>) -> bool {
    forall|t: int| 0 <= t < cells.len() ==> !(#[trigger] cells[t] is Missing) && !(cells[t] is List)
}

/// Whether the texts of some cells are these.
pub(in crate::spl) open spec fn are_read(cells: Seq<Value>, k: Seq<Text>) -> bool {
    forall|t: int|
        0 <= t < cells.len() ==> super::meaning::terms::text_of(#[trigger] cells[t]) == Some(k[t])
}

/// Cells of one value each are of a key once, or not at all.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_times_scalar(cells: Seq<Value>, k: Seq<Text>)
    requires
        cells.len() == k.len(),
        are_scalar(cells),
    ensures
        times_in(cells, k, false) == if are_read(cells, k) {
            1nat
        } else {
            0nat
        },
    decreases k.len(),
{
    hide(super::meaning::terms::text_of);
    if k.len() > 0 {
        let (c, j) = (cells.drop_last(), k.drop_last());
        let last = cells.last();
        assert(last == cells[cells.len() - 1]);
        assert(are_scalar(c)) by {
            assert forall|t: int| 0 <= t < c.len() implies !(#[trigger] c[t] is Missing) && !(
            c[t] is List) by {
                assert(c[t] == cells[t]);
            }
        }
        lemma_times_scalar(c, j);
        let f = |x: Value| super::meaning::terms::text_of(x) == Some(k.last());
        assert(one(last) == last);
        assert(values_of(last) =~= seq![last]);
        reveal_with_fuel(Seq::filter, 2);
        assert(seq![last].drop_last() =~= Seq::<Value>::empty());
        assert(values_of(last).filter(f).len() == if f(last) {
            1nat
        } else {
            0nat
        });
        assert(are_read(cells, k) <==> are_read(c, j) && f(last)) by {
            if are_read(cells, k) {
                assert forall|t: int| 0 <= t < c.len() implies super::meaning::terms::text_of(
                    #[trigger] c[t],
                ) == Some(j[t]) by {
                    assert(c[t] == cells[t]);
                }
            }
            if are_read(c, j) && f(last) {
                assert forall|t: int| 0 <= t < cells.len() implies super::meaning::terms::text_of(
                    #[trigger] cells[t],
                ) == Some(k[t]) by {
                    if t < c.len() {
                        assert(c[t] == cells[t]);
                    }
                }
            }
        }
    }
}

/// The rows with the key of one that has these texts are those that have them.
#[verifier::spinoff_prover]
proof fn lemma_by_keyed(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    w: Record,
    row: Record,
    a: Seq<Value>,
    b: Seq<Value>,
    k: Seq<Text>,
)
    requires
        a.len() == by.len() && b.len() == by.len() && k.len() == by.len(),
        forall|t: int| 0 <= t < by.len() ==> a[t] == field_of(s, cols, w, #[trigger] by[t]),
        forall|t: int| 0 <= t < by.len() ==> b[t] == field_of(s, cols, row, #[trigger] by[t]),
        are_scalar(a) && are_scalar(b),
        are_read(b, k),
    ensures
        super::meaning::stages::rows::row_key(s, cols, by, row) is Some,
        (super::meaning::stages::rows::row_key(s, cols, by, w)
            == super::meaning::stages::rows::row_key(s, cols, by, row)) == are_read(a, k),
{
    use super::meaning::stages::rows::{key_of, row_key, texts_held};
    use super::meaning::terms::text_of;
    hide(text_of);
    assert forall|t: int| 0 <= t < by.len() implies {
        &&& key_of(field_of(s, cols, w, #[trigger] by[t])) == Some(seq![text_of(a[t])])
        &&& key_of(field_of(s, cols, row, by[t])) == Some(seq![text_of(b[t])])
    } by {
        lemma_scalar_key(a[t]);
        lemma_scalar_key(b[t]);
    }
    let (x, y) = (row_key(s, cols, by, w), row_key(s, cols, by, row));
    assert(x is Some && y is Some);
    let (x, y) = (x->0, y->0);
    assert(x.len() == by.len() && y.len() == by.len());
    assert forall|t: int| 0 <= t < by.len() implies #[trigger] x[t] == seq![text_of(a[t])] && y[t]
        == seq![text_of(b[t])] by {
        assert(key_of(field_of(s, cols, w, by[t])) == Some(seq![text_of(a[t])]));
    }
    if x == y {
        assert forall|t: int| 0 <= t < a.len() implies text_of(#[trigger] a[t]) == Some(k[t]) by {
            assert(x[t] == y[t]);
            assert(seq![text_of(a[t])][0] == seq![text_of(b[t])][0]);
        }
    }
    if are_read(a, k) {
        assert forall|t: int| 0 <= t < by.len() implies x[t] == #[trigger] y[t] by {
            assert(x[t] == seq![text_of(a[t])]);
            assert(text_of(a[t]) == Some(k[t]) && text_of(b[t]) == Some(k[t]));
        }
        assert(x =~= y);
    }
}

/// The key of one value is its text.
proof fn lemma_scalar_key(v: Value)
    requires
        !(v is Missing) && !(v is List),
    ensures
        super::meaning::stages::rows::key_of(v) == Some(seq![super::meaning::terms::text_of(v)]),
{
    hide(super::meaning::terms::text_of);
    assert(one(v) == v);
    assert(listed(v) =~= seq![v]);
    assert(super::meaning::stages::rows::texts_held(v) =~= seq![super::meaning::terms::text_of(v)]);
}

/// As many rows pass a test as are members of a key, where each is one once or not at all.
proof fn lemma_counted_members(
    a: Seq<Record>,
    keep: spec_fn(Record) -> bool,
    b: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
)
    requires
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> times_in(cells(b[i]), k, false) == if keep(#[trigger] a[i]) {
                1nat
            } else {
                0nat
            },
    ensures
        a.filter(keep).len() == members(b, cells, k, false).len(),
    decreases a.len(),
{
    hide(times_in);
    reveal(Seq::filter);
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies times_in(cells(y[i]), k, false) == if keep(
            #[trigger] x[i],
        ) {
            1nat
        } else {
            0nat
        } by {
            assert(x[i] == a[i] && y[i] == b[i]);
        }
        lemma_counted_members(x, keep, y, cells, k);
        assert(a.last() == a[a.len() - 1] && b.last() == b[b.len() - 1]);
    }
}

/// Whether a row has these texts in the fields of `by`, as often as it has them.
pub(in crate::spl) open spec fn has_by(
    s: Searched,
    cols: Layout,
    of: Ranked,
    row: Record,
    k: Seq<Text>,
) -> bool {
    times_in(by_cells(s, cols, of)(row), k, false) > 0
}

/// Whether the rows of a table are those that have every field, each with how many of them have
/// its `by`.
pub(in crate::spl) open spec fn numbered_so(
    s: Searched,
    before: Flow,
    of: Ranked,
    beside: Flow,
) -> bool {
    &&& have_rows(s, before, flat(of), beside)
    &&& forall|i: int|
        0 <= i < beside.rows.len() ==> (#[trigger] values_of(
            super::meaning::stages::statistics::read_of(
                s,
                beside.cols,
                beside.rows[i],
                Of::Field(of.percent),
            ),
        )).len() == 1
    &&& forall|i: int, k: Seq<Text>|
        0 <= i < beside.rows.len() && k.len() == of.by.len() && #[trigger] has_by(
            s,
            beside.cols,
            of,
            beside.rows[i],
            k,
        ) ==> values_of(
            super::meaning::stages::statistics::read_of(
                s,
                beside.cols,
                beside.rows[i],
                Of::Field(of.percent),
            ),
        ) == seq![
            Value::Int(members(beside.rows, by_cells(s, beside.cols, of), k, false).len() as int),
        ]
}

/// What stands in each row of such a table.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_number_rows(
    g: Ground,
    whole: Whole,
    cols: Layout,
    of: Ranked,
    before: Flow,
    was: Flow,
    beside: Flow,
)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        before.cols == cols && was.cols == cols,
        was.rows == before.rows.filter(|row: Record| are_there(cols, row, flat(of).fields)),
        rows_in(g, whole, was),
        beside.cols == beside_cols(cols, Seq::empty(), all_asks(of), 1),
        sits_beside(
            asks_of(g, whole),
            cols,
            of.by,
            all_asks(of),
            ask_columns(all_asks(of)),
            Seen::All,
            was.rows,
            beside.rows,
        ),
    ensures
        numbered_so(asks_of(g, whole), before, of, beside),
{
    hide(is_row);
    hide(beside_cols);
    hide(known_of);
    hide(place_of);
    hide(are_there);
    hide(is_plain_row);
    hide(is_part);
    hide(sits);
    hide(cells_of);
    hide(values_of);
    hide(times_in);
    hide(members);
    hide(super::meaning::stages::statistics::read_of);
    hide(super::meaning::stages::rows::row_key);
    hide(are_scalar);
    hide(are_read);
    hide(ask_columns);
    hide(all_asks);
    let (s, asks, by, all) = (asks_of(g, whole), all_asks(of), of.by, flat(of).fields);
    let at = ask_columns(asks);
    let n = was.rows.len();
    let cells = by_cells(s, beside.cols, of);
    super::cells::lemma_same_filter(
        before.rows,
        |row: Record| are_there(cols, row, all),
        |row: Record| are_there(before.cols, row, all),
    );
    assert(have_rows(s, before, flat(of), beside)) by {
        assert forall|i: int| 0 <= i < n implies cells_of(s, cols, all)(#[trigger] was.rows[i])
            == cells_of(s, beside.cols, all)(beside.rows[i]) by {
            lemma_number_at(g, whole, cols, of, before, was, beside, i);
        }
    }
    assert forall|i: int| 0 <= i < n implies (#[trigger] values_of(
        super::meaning::stages::statistics::read_of(
            s,
            beside.cols,
            beside.rows[i],
            Of::Field(of.percent),
        ),
    )).len() == 1 by {
        lemma_number_at(g, whole, cols, of, before, was, beside, i);
    }
    assert forall|i: int, k: Seq<Text>|
        0 <= i < n && k.len() == by.len() && #[trigger] has_by(
            s,
            beside.cols,
            of,
            beside.rows[i],
            k,
        ) implies values_of(
        super::meaning::stages::statistics::read_of(
            s,
            beside.cols,
            beside.rows[i],
            Of::Field(of.percent),
        ),
    ) == seq![Value::Int(members(beside.rows, cells, k, false).len() as int)] by {
        let row = was.rows[i];
        lemma_number_at(g, whole, cols, of, before, was, beside, i);
        let mine = cells(beside.rows[i]);
        lemma_times_scalar(mine, k);
        assert(are_read(mine, k));
        let keep = |r: Record|
            super::meaning::stages::rows::row_key(s, cols, by, r)
                == super::meaning::stages::rows::row_key(s, cols, by, row);
        assert forall|w: int| 0 <= w < n implies times_in(cells(beside.rows[w]), k, false)
            == if keep(#[trigger] was.rows[w]) {
            1nat
        } else {
            0nat
        } by {
            let r = was.rows[w];
            lemma_number_at(g, whole, cols, of, before, was, beside, w);
            let theirs = cells(beside.rows[w]);
            lemma_times_scalar(theirs, k);
            lemma_by_fields(s, cols, of, r);
            lemma_by_fields(s, cols, of, row);
            lemma_by_keyed(s, cols, by, r, row, theirs, mine, k);
        }
        lemma_counted_members(was.rows, keep, beside.rows, cells, k);
        assert(super::meaning::stages::statistics::of_key(s, cols, by, was.rows, row)
            == was.rows.filter(keep));
        lemma_by_fields(s, cols, of, row);
        lemma_by_keyed(s, cols, by, row, row, mine, mine, k);
    }
}

/// What a row has of the fields of `by` is what is read of each.
proof fn lemma_by_fields(s: Searched, cols: Layout, of: Ranked, row: Record)
    ensures
        ({
            let cells = cells_of(s, cols, flat(of).fields)(row).take(of.by.len() as int);
            &&& cells.len() == of.by.len()
            &&& forall|t: int|
                0 <= t < of.by.len() ==> #[trigger] cells[t] == field_of(s, cols, row, of.by[t])
            &&& forall|t: int|
                0 <= t < of.by.len() ==> cells[t] == field_of(s, cols, row, #[trigger] of.by[t])
        }),
{
    let cells = cells_of(s, cols, flat(of).fields)(row).take(of.by.len() as int);
    assert forall|t: int| 0 <= t < of.by.len() implies #[trigger] cells[t] == field_of(
        s,
        cols,
        row,
        of.by[t],
    ) by {
        assert(flat(of).fields[t] == of.by[t]);
    }
}

/// One row of such a table.
#[verifier::spinoff_prover]
proof fn lemma_number_at(
    g: Ground,
    whole: Whole,
    cols: Layout,
    of: Ranked,
    before: Flow,
    was: Flow,
    beside: Flow,
    i: int,
)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        was.cols == cols,
        before.cols == cols,
        was.rows == before.rows.filter(|row: Record| are_there(cols, row, flat(of).fields)),
        rows_in(g, whole, was),
        beside.cols == beside_cols(cols, Seq::empty(), all_asks(of), 1),
        sits_beside(
            asks_of(g, whole),
            cols,
            of.by,
            all_asks(of),
            ask_columns(all_asks(of)),
            Seen::All,
            was.rows,
            beside.rows,
        ),
        0 <= i < was.rows.len(),
    ensures
        ({
            let s = asks_of(g, whole);
            let row = was.rows[i];
            &&& cells_of(s, cols, flat(of).fields)(row) == cells_of(
                s,
                beside.cols,
                flat(of).fields,
            )(beside.rows[i])
            &&& by_cells(s, beside.cols, of)(beside.rows[i]) == cells_of(s, cols, flat(of).fields)(
                row,
            ).take(of.by.len() as int)
            &&& are_scalar(by_cells(s, beside.cols, of)(beside.rows[i]))
            &&& by_cells(s, beside.cols, of)(beside.rows[i]).len() == of.by.len()
            &&& values_of(
                super::meaning::stages::statistics::read_of(
                    s,
                    beside.cols,
                    beside.rows[i],
                    Of::Field(of.percent),
                ),
            ) == seq![
                Value::Int(
                    super::meaning::stages::statistics::of_key(
                        s,
                        cols,
                        of.by,
                        was.rows,
                        row,
                    ).len() as int,
                ),
            ]
        }),
{
    hide(is_row);
    hide(beside_cols);
    hide(known_of);
    hide(place_of);
    hide(are_there);
    hide(is_plain_row);
    hide(is_part);
    hide(sits);
    hide(cells_of);
    hide(values_of);
    hide(super::meaning::stages::statistics::read_of);
    hide(super::meaning::stages::statistics::of_key);
    hide(super::meaning::stages::rows::row_key);
    hide(are_scalar);
    hide(ask_columns);
    hide(all_asks);
    let (s, asks, by, all) = (asks_of(g, whole), all_asks(of), of.by, flat(of).fields);
    let at = ask_columns(asks);
    let (row, now) = (was.rows[i], beside.rows[i]);
    assert(is_row(g, whole, cols, row));
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    assert(are_there(cols, row, all)) by {
        before.rows.lemma_filter_pred(|row: Record| are_there(cols, row, all), i);
    }
    assert(sits(s, cols, by, asks, at, was.rows, row, now)) by {
        reveal(sits_beside);
    }
    lemma_by_scalar(g, whole, cols, of, row);
    lemma_by_fields(s, cols, of, row);
    let mine = cells_of(s, cols, all)(row).take(by.len() as int);
    assert(are_scalar(mine));
    // The row has its key.
    let k = Seq::new(by.len(), |t: int| super::meaning::terms::text_of(mine[t])->0);
    assert(super::meaning::stages::rows::row_key(s, cols, by, row) is Some) by {
        lemma_has_by_key(s, cols, by, row, mine);
    }
    lemma_number_row(s, cols, of, was.rows, row, now);
    let n = super::meaning::stages::statistics::of_key(s, cols, by, was.rows, row).len() as int;
    lemma_number_cells(s, cols, of, row, now, n);
}

/// A row of one value in each field has a key.
proof fn lemma_has_by_key(s: Searched, cols: Layout, by: Seq<Text>, row: Record, a: Seq<Value>)
    requires
        a.len() == by.len(),
        forall|t: int| 0 <= t < by.len() ==> a[t] == field_of(s, cols, row, #[trigger] by[t]),
        are_scalar(a),
    ensures
        super::meaning::stages::rows::row_key(s, cols, by, row) is Some,
{
    use super::meaning::stages::rows::key_of;
    assert forall|t: int| 0 <= t < by.len() implies key_of(
        field_of(s, cols, row, #[trigger] by[t]),
    ) is Some by {
        assert(a[t] == field_of(s, cols, row, by[t]));
        assert(!(a[t] is Missing));
    }
}

// ---- The groups
/// What the first of such counts asks.
#[verifier::spinoff_prover]
proof fn lemma_part_first(of: Ranked, counts: Counts)
    requires
        is_parting(counts, of),
        is_plain_name(of.count),
    ensures
        asked(counts.items@[0]) == Some(part_asks(of)[0]),
        is_plain_item(counts.items@[0]),
{
    hide(super::meaning::stages::statistics::function);
    hide(is_plain_name);
    super::counted::lemma_words();
}

/// What the second asks.
#[verifier::spinoff_prover]
proof fn lemma_part_second(of: Ranked, counts: Counts)
    requires
        is_parting(counts, of),
        is_plain_name(of.percent),
    ensures
        asked(counts.items@[1]) == Some(part_asks(of)[1]),
        is_plain_item(counts.items@[1]),
{
    hide(super::meaning::stages::statistics::function);
    super::counted::lemma_words();
}

/// What such counts ask.
#[verifier::spinoff_prover]
proof fn lemma_part_asked(of: Ranked, counts: Counts)
    requires
        is_parting(counts, of),
        of.count != of.percent,
        is_plain_name(of.count) && is_plain_name(of.percent),
    ensures
        all_asked(counts.items@) == part_asks(of),
        is_plain_item(counts.items@[0]) && is_plain_item(counts.items@[1]),
        !said_again(all_asked(counts.items@), 0) && !said_again(all_asked(counts.items@), 1),
{
    hide(asked);
    hide(is_plain_item);
    hide(is_plain_name);
    let (items, asks) = (counts.items@, part_asks(of));
    lemma_part_first(of, counts);
    lemma_part_second(of, counts);
    assert(items.len() == 2 && asks.len() == 2);
    assert(all_asked(items) =~= asks);
    assert(asks[0].function is Count && asks[1].function is Greatest);
}

/// Each is proved of a table with the number.
#[verifier::spinoff_prover]
proof fn lemma_part_groups(to: Layout, of: Ranked)
    requires
        keys_said(of.fields) && of.fields.len() > 0,
        of.count != of.percent,
        !of.fields.contains(of.count) && !of.fields.contains(of.percent),
        known_of(to, of.percent).kind is Num,
        are_untimed(to, of.fields),
    ensures
        told_groups(to, of.fields, part_asks(of)),
{
    hide(known_of);
    hide(keys_said);
    let asks = part_asks(of);
    assert(asks.len() == 2 && asks[0].name == of.count && asks[1].name == of.percent);
    assert(names_of(asks) =~= seq![of.count, of.percent]);
    assert(is_told(to, asks[0]));
    assert(is_told(to, asks[1]));
}

/// No field of them is a time.
#[verifier::spinoff_prover]
proof fn lemma_part_no_clock(cols: Layout, of: Ranked)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        !super::counted_said::has_clock(
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            flat(of).fields,
        ),
{
    hide(known_of);
    hide(beside_cols);
    hide(all_asks);
    hide(keys_said);
    hide(is_plain_name);
    hide(place_of);
    lemma_number_cols(cols, of);
    let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
    let all = flat(of).fields;
    assert forall|i: int| 0 <= i < all.len() implies !(known_of(
        to,
        #[trigger] all[i],
    ).kind is Time) by {
        assert(all.contains(all[i]));
    }
}

/// What the groups are asked of is proved.
#[verifier::spinoff_prover]
proof fn lemma_part_told(cols: Layout, of: Ranked, stats: Stage, counts: Counts)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        stats.name@ == "stats"@ && stats.options@.len() == 0,
        is_parting(counts, of),
    ensures
        told_stats(beside_cols(cols, Seq::empty(), all_asks(of), 1), stats, counts),
        all_asked(counts.items@) == part_asks(of),
{
    hide(known_of);
    hide(beside_cols);
    hide(all_asks);
    hide(all_asked);
    hide(part_asks);
    hide(super::counted_said::keyed_groups);
    hide(is_plain_item);
    hide(said_again);
    hide(keys_said);
    hide(is_plain_name);
    hide(place_of);
    reveal(told_stats);
    lemma_number_cols(cols, of);
    let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
    let all = flat(of).fields;
    assert forall|i: int| 0 <= i < all.len() implies !(known_of(
        to,
        #[trigger] all[i],
    ).kind is Time) by {
        assert(all.contains(all[i]));
    }
    lemma_part_asked(of, counts);
    assert(part_asks(flat(of)) =~= part_asks(of)) by {
        reveal(part_asks);
    }
    lemma_part_groups(to, flat(of));
}

/// Whether some counts are those.
pub(in crate::spl) open spec fn is_parting(counts: Counts, of: Ranked) -> bool {
    &&& !counts.has_where && counts.over@.len() == 0
    &&& counts.by matches Some(by) && texts_of(by@) == flat(of).fields
    &&& counts.items@.len() == 2
    &&& counts.items@[0].same matches Some((_, same)) && same@ == "count"@
    &&& counts.items@[0].asks matches Some(a) && a.function@ == "count"@ && a.of is None && (
    a.alias matches Some(name) && name@ == of.count)
    &&& counts.items@[1].same matches Some((_, same)) && same@ == of.percent
    &&& counts.items@[1].asks matches Some(a) && a.function@ == "max"@ && (a.of matches Some(
        Reads::Name(_, name),
    ) && name@ == of.percent) && (a.alias matches Some(name) && name@ == of.percent)
}

/// Values that are all one have one text.
proof fn lemma_same_texts(items: Seq<Value>, v: Value)
    requires
        forall|i: int| 0 <= i < items.len() ==> #[trigger] items[i] == v,
    ensures
        forall|i: int|
            0 <= i < super::meaning::stages::statistics::texts_in(items).len()
                ==> #[trigger] super::meaning::stages::statistics::texts_in(items)[i]
                == super::meaning::terms::text_of(v)->0,
    decreases items.len(),
{
    hide(text_of);
    use super::meaning::stages::statistics::texts_in;
    use super::meaning::terms::text_of;
    reveal(Seq::filter);
    if items.len() > 0 {
        let less = items.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] less[i] == v by {
            assert(less[i] == items[i]);
        }
        lemma_same_texts(less, v);
        assert(items.last() == v);
        if text_of(v) is Some {
            assert(texts_in(items) =~= texts_in(less).push(text_of(v)->0));
        } else {
            assert(texts_in(items) =~= texts_in(less));
        }
    }
}

/// Where each row has one number, one text is found.
#[verifier::spinoff_prover]
proof fn lemma_one_text(s: Searched, cols: Layout, rows: Seq<Record>, of: Of, x: int)
    requires
        every_has(s, cols, rows, of, x),
    ensures
        texts_found(s, cols, rows, of).len() <= 1,
{
    hide(held_in);
    hide(every_has);
    hide(text_of);
    hide(texts_in);
    use super::meaning::stages::statistics::texts_in;
    use super::meaning::terms::text_of;
    super::counted_flow::lemma_every_held(s, cols, rows, of, x);
    let held = held_in(s, cols, rows, of);
    lemma_same_texts(held, Value::Int(x));
    let only = Set::<Text>::empty().insert(text_of(Value::Int(x))->0);
    let found = texts_found(s, cols, rows, of);
    assert forall|u: Text| #[trigger] found.contains(u) implies only.contains(u) by {
        let texts = texts_in(held);
        let i = choose|i: int| 0 <= i < texts.len() && texts[i] == u;
        assert(texts[i] == u);
    }
    vstd::set_lib::lemma_len_subset(found, only);
}

/// The rows with the number can be counted.
#[verifier::spinoff_prover]
proof fn lemma_part_ready(s: Searched, to: Layout, of: Ranked, rows: Seq<Record>)
    requires
        texts_found(s, to, rows, Of::Field(of.percent)).len() <= most_values(),
    ensures
        super::counted_table::few_texts(s, to, part_asks(of), rows),
        super::counted_table::all_ready(s, to, flat(of).fields, part_asks(of), rows),
        super::counted_tests::rows_reached(s, to, part_asks(of), rows),
{
    hide(texts_found);
    hide(held_in);
    hide(members);
    hide(cells_of);
    hide(super::counted_sums::sum_fits);
    hide(super::meaning::stages::statistics::numbers_in);
    let asks = part_asks(of);
    assert(asks.len() == 2 && asks[0].of is Rows && asks[1].of == Of::Field(of.percent));
    assert(asks[0].function is Count && asks[1].function is Greatest);
    lemma_reads_none(s, to, rows);
    assert(super::counted_table::few_texts(s, to, asks, rows));
    assert(super::counted_table::all_ready(s, to, flat(of).fields, asks, rows));
    assert(super::counted_tests::rows_reached(s, to, asks, rows));
}

/// Where each row has one value, there are no more texts than rows.
#[verifier::spinoff_prover]
proof fn lemma_few_of(s: Searched, cols: Layout, rows: Seq<Record>, of: Of)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] values_of(
                super::meaning::stages::statistics::read_of(s, cols, rows[i], of),
            )).len() == 1,
    ensures
        texts_found(s, cols, rows, of).len() <= rows.len(),
{
    hide(held_in);
    hide(values_of);
    hide(texts_in);
    use super::meaning::stages::statistics::texts_in;
    lemma_one_each(s, cols, rows, of);
    let held = held_in(s, cols, rows, of);
    lemma_no_more_texts(held);
    texts_in(held).lemma_cardinality_of_set();
}

/// And as many values.
proof fn lemma_one_each(s: Searched, cols: Layout, rows: Seq<Record>, of: Of)
    requires
        forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] values_of(
                super::meaning::stages::statistics::read_of(s, cols, rows[i], of),
            )).len() == 1,
    ensures
        held_in(s, cols, rows, of).len() == rows.len(),
    decreases rows.len(),
{
    hide(values_of);
    hide(super::meaning::stages::statistics::read_of);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies (#[trigger] values_of(
            super::meaning::stages::statistics::read_of(s, cols, front[i], of),
        )).len() == 1 by {
            assert(front[i] == rows[i]);
        }
        lemma_one_each(s, cols, front, of);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

/// Some values have no more texts than they are.
proof fn lemma_no_more_texts(items: Seq<Value>)
    ensures
        super::meaning::stages::statistics::texts_in(items).len() <= items.len(),
{
    hide(super::meaning::terms::text_of);
    items.lemma_filter_len(|x: Value| super::meaning::terms::text_of(x) is Some);
}

/// No list is asked for, so none has to be settled.
#[verifier::spinoff_prover]
proof fn lemma_no_lists(whole: Whole, to: Layout, of: Ranked, may: spec_fn(Ground, Flow) -> bool)
    ensures
        super::counted_lists::lists_settled(whole, to, part_asks(of), may),
{
    hide(held_in);
    hide(asks_of);
    let asks = part_asks(of);
    assert(asks.len() == 2 && asks[0].function is Count && asks[1].function is Greatest);
    assert forall|j: int| 0 <= j < asks.len() implies !((#[trigger] asks[j]).function is List) by {
        assert(j == 0 || j == 1);
    }
}

/// Each table with the number is one that can be counted.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_part_few(whole: Whole, cols: Layout, of: Ranked, may: spec_fn(Ground, Flow) -> bool)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> shares_fit(asks_of(g, whole), cols, of, f.rows),
    ensures
        all_few(
            whole,
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            flat(of).fields,
            part_asks(of),
            numbered_of(whole, cols, of, may),
        ),
{
    hide(super::counted_lists::lists_settled);
    hide(beside_cols);
    hide(rows_in);
    hide(asks_of);
    hide(super::counted_table::few_texts);
    hide(super::counted_table::all_ready);
    hide(super::counted_tests::rows_reached);
    hide(numbered_of);
    hide(part_asks);
    hide(is_part);
    hide(shares_fit);
    let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
    let asks = part_asks(of);
    let more = numbered_of(whole, cols, of, may);
    lemma_no_lists(whole, to, of, more);
    assert forall|g: Ground, f: Flow| #[trigger]
        more(g, f) && f.cols == to implies super::counted_table::few_texts(
        asks_of(g, whole),
        to,
        asks,
        f.rows,
    ) && super::counted_table::all_ready(asks_of(g, whole), to, flat(of).fields, asks, f.rows)
        && super::counted_tests::rows_reached(asks_of(g, whole), to, asks, f.rows) by {
        lemma_one_few(whole, cols, of, may, g, f);
    }
}

/// One table with the number is one that can be counted.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_one_few(
    whole: Whole,
    cols: Layout,
    of: Ranked,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        numbered_of(whole, cols, of, may)(g, f),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> shares_fit(asks_of(g, whole), cols, of, f.rows),
    ensures
        super::counted_table::few_texts(asks_of(g, whole), f.cols, part_asks(of), f.rows),
        super::counted_table::all_ready(
            asks_of(g, whole),
            f.cols,
            flat(of).fields,
            part_asks(of),
            f.rows,
        ),
        super::counted_tests::rows_reached(asks_of(g, whole), f.cols, part_asks(of), f.rows),
{
    hide(super::counted_table::few_texts);
    hide(super::counted_table::all_ready);
    hide(super::counted_tests::rows_reached);
    hide(numbered_of);
    hide(part_asks);
    hide(is_part);
    hide(asks_of);
    hide(texts_found);
    hide(numbered_so);
    hide(super::looked_said::are_there);
    let before = lemma_numbered(whole, cols, of, may, g, f);
    assert(shares_fit(asks_of(g, whole), cols, of, before.rows));
    lemma_part_texts(asks_of(g, whole), cols, before, of, f);
    lemma_part_ready(asks_of(g, whole), f.cols, of, f.rows);
}

/// Their numbers have no more texts than can be counted.
#[verifier::spinoff_prover]
proof fn lemma_part_texts(s: Searched, cols: Layout, before: Flow, of: Ranked, f: Flow)
    requires
        before.cols == cols,
        numbered_so(s, before, of, f),
        of.by.len() > 0 ==> before.rows.len() <= most_values(),
    ensures
        texts_found(s, f.cols, f.rows, Of::Field(of.percent)).len() <= most_values(),
{
    hide(super::looked_said::are_there);
    hide(cells_of);
    hide(values_of);
    hide(times_in);
    hide(members);
    hide(texts_found);
    hide(super::meaning::stages::statistics::read_of);
    let field = Of::Field(of.percent);
    let keep = |row: Record| super::looked_said::are_there(before.cols, row, flat(of).fields);
    before.rows.lemma_filter_len(keep);
    if of.by.len() > 0 {
        lemma_few_of(s, f.cols, f.rows, field);
    } else {
        lemma_number_of_all(s, before, of, f);
        lemma_one_text(s, f.cols, f.rows, field, f.rows.len() as int);
    }
}

/// Without `by` every row has how many they all are.
#[verifier::spinoff_prover]
proof fn lemma_number_of_all(s: Searched, before: Flow, of: Ranked, f: Flow)
    requires
        of.by.len() == 0,
        numbered_so(s, before, of, f),
    ensures
        every_has(s, f.cols, f.rows, Of::Field(of.percent), f.rows.len() as int),
{
    hide(super::looked_said::are_there);
    hide(super::meaning::stages::statistics::read_of);
    hide(values_of);
    hide(cells_of);
    let field = Of::Field(of.percent);
    let none = Seq::<Text>::empty();
    let cells = by_cells(s, f.cols, of);
    super::counted_rows::lemma_no_key_members(f.rows, cells);
    assert forall|i: int| 0 <= i < f.rows.len() implies values_of(
        super::meaning::stages::statistics::read_of(s, f.cols, #[trigger] f.rows[i], field),
    ) == seq![Value::Int(f.rows.len() as int)] by {
        assert(has_by(s, f.cols, of, f.rows[i], none));
    }
}

/// The tables with the number, of those that are allowed.
pub(in crate::spl) open spec fn numbered_of(
    whole: Whole,
    cols: Layout,
    of: Ranked,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    beside_of(
        whole,
        cols,
        of.by,
        all_asks(of),
        ask_columns(all_asks(of)),
        Seen::All,
        beside_cols(cols, Seq::empty(), all_asks(of), 1),
        there_of(whole, cols, flat(of).fields, may),
    )
}

/// The table that one of them comes from.
#[verifier::spinoff_prover]
proof fn lemma_numbered(
    whole: Whole,
    cols: Layout,
    of: Ranked,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
) -> (before: Flow)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        numbered_of(whole, cols, of, may)(g, f),
    ensures
        may(g, before) && before.cols == cols && rows_in(g, whole, before),
        numbered_so(asks_of(g, whole), before, of, f),
        f.cols == beside_cols(cols, Seq::empty(), all_asks(of), 1),
{
    hide(beside_cols);
    hide(numbered_so);
    hide(rows_in);
    hide(sits_beside);
    hide(is_part);
    let less = there_of(whole, cols, flat(of).fields, may);
    let was = choose|was: Flow| #[trigger]
        less(g, was) && was.cols == cols && rows_in(g, whole, was) && sits_beside(
            asks_of(g, whole),
            cols,
            of.by,
            all_asks(of),
            ask_columns(all_asks(of)),
            Seen::All,
            was.rows,
            f.rows,
        );
    let before = choose|before: Flow| #[trigger]
        may(g, before) && before.cols == cols && rows_in(g, whole, before) && was == (Flow {
            rows: before.rows.filter(|row: Record| are_there(cols, row, flat(of).fields)),
            cols,
        });
    lemma_number_rows(g, whole, cols, of, before, was, f);
    before
}

/// The rows of a group have the number that each row with its key has.
#[verifier::spinoff_prover]
proof fn lemma_members_have(
    s: Searched,
    cols: Layout,
    rows: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    of: Of,
    x: int,
)
    requires
        forall|i: int|
            0 <= i < rows.len() && times_in(cells(rows[i]), k, false) > 0 ==> values_of(
                super::meaning::stages::statistics::read_of(s, cols, #[trigger] rows[i], of),
            ) == seq![Value::Int(x)],
    ensures
        every_has(s, cols, members(rows, cells, k, false), of, x),
    decreases rows.len(),
{
    hide(values_of);
    hide(times_in);
    hide(super::meaning::stages::statistics::read_of);
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int|
            0 <= i < front.len() && times_in(cells(front[i]), k, false) > 0 implies values_of(
            super::meaning::stages::statistics::read_of(s, cols, #[trigger] front[i], of),
        ) == seq![Value::Int(x)] by {
            assert(front[i] == rows[i]);
        }
        lemma_members_have(s, cols, front, cells, k, of, x);
        assert(rows.last() == rows[rows.len() - 1]);
    }
}

// ---- The share
/// A number or nothing over another is one or nothing.
proof fn lemma_share_held(a: Value, b: Value)
    requires
        a is Int || a is Real || a is Missing,
        b is Int || b is Real || b is Missing,
    ensures
        share_value(a, b) is Real || share_value(a, b) is Missing,
{
    hide(opentide_semantics::number::nearest);
    assert(one(a) == a && one(b) == b && one(Value::Int(100)) == Value::Int(100));
    let c = opentide_semantics::number::arithmetic(
        opentide_semantics::number::Operation::Multiply,
        a,
        Value::Int(100),
    );
    assert(c is Int || c is Real || c is Missing);
    assert(one(c) == c);
}

/// A name of a record that is there is one of its places.
proof fn lemma_a_place(r: Record, n: Text)
    requires
        as_map(r).contains_key(n),
    ensures
        exists|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == n,
    decreases r.len(),
{
    if r.len() > 0 {
        if r.last().0 == n {
            assert(r[r.len() - 1].0 == n);
        } else {
            lemma_a_place(r.drop_last(), n);
            let i = choose|i: int|
                0 <= i < r.drop_last().len() && (#[trigger] r.drop_last()[i]).0 == n;
            assert(r[i].0 == n);
        }
    }
}

/// What the column of the shares is set to.
pub(in crate::spl) open spec fn share_cells(of: Ranked, row: Record) -> Seq<Value> {
    seq![share_value(at(row, column_of(of.count)), at(row, column_of(of.percent)))]
}

/// The `map` that writes it.
pub(in crate::spl) open spec fn share_set(of: Ranked, t: Term) -> Seq<(Text, formal::Json)> {
    seq![(column_of(of.percent), t.formal())]
}

/// A row with its share.
#[verifier::spinoff_prover]
proof fn lemma_share_row(g: Ground, whole: Whole, cols: Layout, of: Ranked, t: Term, row: Record)
    requires
        is_row(g, whole, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        forall|n: Text| #[trigger] place_of(cols, n) == column_of(n),
        known_of(cols, of.count).kind is Num && known_of(cols, of.percent) == (Column {
            kind: Kind::Num,
            list: false,
            evaluated: false,
        }),
        cols.known.contains_key(of.percent) && cols.known[of.percent] == known_of(cols, of.percent),
        !known_of(cols, of.count).list,
        is_shared(cols, of.percent),
    ensures
        ({
            let now = made_row(row, share_set(of, t), None, no_names(), share_cells(of, row));
            &&& is_row(g, whole, cols, now)
            &&& is_plain_row(row) && is_plain_row(now)
            &&& cell(now, column_of(of.percent)) == share_cells(of, row)[0]
            &&& forall|n: Text|
                n != column_of(of.percent) ==> #[trigger] cell(now, n) == cell(row, n)
        }),
{
    hide(is_row);
    hide(share_value);
    let p = column_of(of.percent);
    let (c, v) = (known_of(cols, of.percent), share_cells(of, row)[0]);
    let set = share_set(of, t);
    let now = made_row(row, set, None, no_names(), share_cells(of, row));
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    lemma_known_held(g, whole, cols, row, of.count);
    lemma_known_held(g, whole, cols, row, of.percent);
    lemma_reads_itself(row, column_of(of.count));
    lemma_reads_itself(row, p);
    let (a, b) = (at(row, column_of(of.count)), at(row, p));
    assert(a is Int || a is Real || a is Missing) by {
        assert(listed(a).len() == 1 ==> listed(a)[0] == a);
    }
    assert(b is Int || b is Real || b is Missing) by {
        assert(listed(b).len() == 1 ==> listed(b)[0] == b);
    }
    lemma_share_held(a, b);
    assert(one(v) == v && is_flat(v) && is_held(c, v));
    lemma_set_row(g, whole, cols, row, of.percent, c, v);
    assert(cols.known.insert(of.percent, c) =~= cols.known);
    assert(set_layout(cols, of.percent, c) == cols);
    let other = opentide_semantics::value::with(row, p, v);
    lemma_made_row(row, set, None, no_names(), share_cells(of, row));
    super::cells::lemma_written(row, p, v);
    assert(set[0].0 == p);
    assert forall|n: Text| n != p implies #[trigger] cell(now, n) == cell(row, n) by {
        assert(super::mapped::stays(None, no_names(), n));
    }
    assert(row_alike(now, other));
    lemma_alike_row(g, whole, cols, other, now);
}

/// The rows with their shares are such.
#[verifier::spinoff_prover]
proof fn lemma_are_shared(of: Ranked, was: Record, now: Record)
    requires
        is_plain_row(was) && is_plain_row(now),
        !(at(was, column_of(of.percent)) is Missing),
        cell(now, column_of(of.percent)) == share_cells(of, was)[0],
        forall|n: Text| n != column_of(of.percent) ==> #[trigger] cell(now, n) == cell(was, n),
    ensures
        is_share_row(of, was, now),
{
    hide(share_value);
    hide(is_plain_row);
    hide(shown);
    let p = column_of(of.percent);
    assert forall|n: Text| n != p implies #[trigger] at(now, n) == at(was, n) by {
        lemma_reads_itself(now, n);
        lemma_reads_itself(was, n);
    }
    lemma_reads_itself(now, p);
    lemma_reads_itself(was, p);
    lemma_shown(was);
    lemma_shown(now);
    let (x, y) = (shown(was), shown(now));
    assert forall|k: int| 0 <= k < y.len() implies #[trigger] has_name(x, y[k].0) by {
        let n = y[k].0;
        super::counted_table::lemma_there(y, k);
        assert(as_map(y).contains_key(n));
        assert(!(cell(was, n) is Missing));
        assert(as_map(x).contains_key(n));
        lemma_a_place(x, n);
    }
}

/// What the fields of a row are read as.
#[verifier::spinoff_prover]
proof fn lemma_bare(g: Ground, whole: Whole, cols: Layout, fields: Seq<Text>, row: Record)
    requires
        is_row(g, whole, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        are_untimed(cols, fields),
    ensures
        reads_bare(asks_of(g, whole), cols, fields, row),
{
    let s = asks_of(g, whole);
    assert forall|j: int| 0 <= j < fields.len() implies {
        let v = field_of(s, cols, row, #[trigger] fields[j]);
        !(v is Time) && one(v) == v && super::looked_said::side(cols, row, fields[j])
            == super::meaning::plain(v)
    } by {
        let v = field_of(s, cols, row, fields[j]);
        lemma_field_cell(s, cols, row, fields[j]);
        lemma_known_held(g, whole, cols, row, fields[j]);
        assert(v is Time ==> listed(v)[0] == v);
    }
}

/// What is known of the columns of the groups.
#[verifier::spinoff_prover]
proof fn lemma_mid_cols(cols: Layout, of: Ranked, mid: Layout)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        grouped_cols(
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            flat(of).fields,
            part_asks(of),
            mid,
        ),
    ensures
        shares_cols(cols, beside_cols(cols, Seq::empty(), all_asks(of), 1), mid, flat(of)),
        mid.elements == Map::<Text, Text>::empty(),
        mid.known.contains_key(of.percent) && mid.known[of.percent] == known_of(mid, of.percent),
        known_of(mid, of.count).kind is Num && !known_of(mid, of.count).list,
{
    hide(beside_cols);
    let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
    lemma_number_cols(cols, of);
    let asks = part_asks(of);
    assert(asks[0].name == of.count && asks[1].name == of.percent);
    assert(names_of(asks) =~= seq![of.count, of.percent]);
    assert(seq![of.count, of.percent][0] == of.count && seq![of.count, of.percent][1]
        == of.percent);
    assert(names_of(asks).contains(of.count) && names_of(asks).contains(of.percent));
    assert(mid.known.contains_key(of.count) && mid.known.contains_key(of.percent));
    assert forall|n: Text| #[trigger] place_of(mid, n) == column_of(n) by {
        lemma_after_place(to, flat(of).fields, asks, mid, n);
    }
    let all = flat(of).fields;
    assert forall|j: int| 0 <= j < all.len() implies known_of(to, #[trigger] all[j]) == known_of(
        cols,
        all[j],
    ) by {
        assert(all.contains(all[j]));
    }
}

/// The rows that `keep` leaves of each `by`, or all of the groups in their order.
pub(in crate::spl) open spec fn cut_of(
    whole: Whole,
    mid: Layout,
    of: Ranked,
    rare: bool,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    if is_each(of) {
        each_of(whole, mid, of, rare, may)
    } else {
        picked_of(whole, mid, of, rare, may)
    }
}

/// Whether the first groups of each `by` are kept.
pub(in crate::spl) open spec fn is_each(of: Ranked) -> bool {
    of.by.len() > 0 && of.most > 0
}

/// The groups that a cut table is of.
#[verifier::spinoff_prover]
proof fn lemma_uncut(
    whole: Whole,
    mid: Layout,
    of: Ranked,
    rare: bool,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
) -> (r: (Flow, Seq<int>, Seq<Record>))
    requires
        cut_of(whole, mid, of, rare, may)(g, f),
    ensures
        may(g, r.0) && r.0.cols == mid,
        picks(mid, unlimited(of), rare, r.0.rows, r.1, r.2) || (!is_each(of) && picks(
            mid,
            of,
            rare,
            r.0.rows,
            r.1,
            r.2,
        )),
        of.by.len() == 0 ==> picks(mid, of, rare, r.0.rows, r.1, f.rows),
        of.by.len() > 0 ==> picks(mid, unlimited(of), rare, r.0.rows, r.1, r.2),
        of.by.len() > 0 ==> f.rows == if of.most > 0 {
            first_each(r.2, |row: Record| by_values(mid, of, row), of.most)
        } else {
            r.2
        },
        f.cols == mid,
        forall|i: int| 0 <= i < f.rows.len() ==> r.0.rows.contains(#[trigger] f.rows[i]),
{
    hide(first_each);
    hide(rank_values);
    hide(rank_ways);
    hide(by_values);
    let of_all = if is_each(of) {
        unlimited(of)
    } else {
        of
    };
    let run = if is_each(of) {
        let run = choose|run: Flow| #[trigger]
            picked_of(whole, mid, unlimited(of), rare, may)(g, run) && f == (Flow {
                rows: first_each(run.rows, |row: Record| by_values(mid, of, row), of.most),
                cols: mid,
            });
        run
    } else {
        f
    };
    let (before, found) = choose|before: Flow, found: Seq<int>| #[trigger]
        may(g, before) && before.cols == mid && #[trigger] picks(
            mid,
            of_all,
            rare,
            before.rows,
            found,
            run.rows,
        );
    if of.by.len() > 0 && of.most == 0 {
        assert(unlimited(of) == of);
    }
    assert forall|i: int| 0 <= i < run.rows.len() implies before.rows.contains(
        #[trigger] run.rows[i],
    ) by {
        assert(run.rows[i] == before.rows[found[i]]);
        assert(0 <= found[i] < before.rows.len());
    }
    if is_each(of) {
        let values = |row: Record| by_values(mid, of, row);
        lemma_first_within(run.rows, values, of.most);
        assert forall|i: int| 0 <= i < f.rows.len() implies before.rows.contains(
            #[trigger] f.rows[i],
        ) by {
            assert(run.rows.contains(f.rows[i]));
            let j = choose|j: int| 0 <= j < run.rows.len() && run.rows[j] == f.rows[i];
            assert(before.rows.contains(run.rows[j]));
        }
    }
    (before, found, run.rows)
}

/// What `keep` leaves are rows of what it reads.
proof fn lemma_first_within(rows: Seq<Record>, values: spec_fn(Record) -> Seq<Value>, n: nat)
    ensures
        forall|i: int|
            0 <= i < first_each(rows, values, n).len() ==> rows.contains(
                #[trigger] first_each(rows, values, n)[i],
            ),
{
    let test = |i: int|
        crate::told::deduped::is_early(rows, |r: Record| super::firsts::whole_key(values(r)), n, i);
    let all = Seq::new(rows.len(), |i: int| (i, rows[i]));
    let keep = |p: (int, Record)| test(p.0);
    let kept = all.filter(keep);
    let out = first_each(rows, values, n);
    assert(out == kept.map_values(|p: (int, Record)| p.1));
    assert forall|i: int| 0 <= i < out.len() implies rows.contains(#[trigger] out[i]) by {
        all.lemma_filter_contains_rev(keep, kept[i]);
        let j = choose|j: int| 0 <= j < all.len() && all[j] == kept[i];
        assert(rows[j] == out[i]);
    }
}

/// The groups of the rows with their numbers: each has its count, and the number of its `by`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_share_groups(
    whole: Whole,
    cols: Layout,
    mid: Layout,
    of: Ranked,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    groups: Flow,
) -> (r: (Flow, Flow))
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        grouped_cols(
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            flat(of).fields,
            part_asks(of),
            mid,
        ),
        groups_of(
            whole,
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            flat(of).fields,
            part_asks(of),
            numbered_of(whole, cols, of, may),
        )(g, groups),
        groups.cols == mid,
    ensures
        ({
            let (before, beside) = r;
            let (s, to, all) = (
                asks_of(g, whole),
                beside_cols(cols, Seq::empty(), all_asks(of), 1),
                flat(of).fields,
            );
            &&& may(g, before) && before.cols == cols && rows_in(g, whole, before)
            &&& beside.cols == to
            &&& numbered_so(s, before, of, beside)
            &&& grouped(
                s,
                to,
                beside.rows,
                cells_of(s, to, all),
                all,
                part_asks(of),
                plainly(),
                groups,
            )
            &&& forall|i: int|
                0 <= i < groups.rows.len() ==> is_counted(mid, of, #[trigger] groups.rows[i])
            &&& forall|i: int, k: Seq<Text>|
                0 <= i < groups.rows.len() && k.len() == all.len() && #[trigger] has_keys(
                    mid,
                    all,
                    k,
                    #[trigger] groups.rows[i],
                ) ==> at(groups.rows[i], column_of(of.percent)) == Value::Int(
                    members(
                        beside.rows,
                        by_cells(s, to, of),
                        k.take(of.by.len() as int),
                        false,
                    ).len() as int,
                )
        }),
{
    hide(beside_cols);
    hide(numbered_so);
    hide(grouped);
    hide(numbered_of);
    hide(grouped_cols);
    hide(shares_cols);
    hide(cells_of);
    hide(members);
    hide(is_row);
    hide(place_of);
    hide(column_of);
    hide(at);
    hide(super::meaning::terms::text_of);
    hide(is_part);
    hide(has_keys);
    hide(known_of);
    hide(super::counted_flow::are_steady);
    hide(all_asks);
    let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
    let (s, asks, all) = (asks_of(g, whole), part_asks(of), flat(of).fields);
    let less = numbered_of(whole, cols, of, may);
    let beside = choose|beside: Flow| #[trigger]
        less(g, beside) && beside.cols == to && grouped(
            s,
            to,
            beside.rows,
            cells_of(s, to, all),
            all,
            asks,
            plainly(),
            groups,
        ) && super::counted_flow::are_shaped(all, asks, groups.rows) && (all.len() > 0
            ==> super::counted_flow::are_steady(s, to, all, asks, beside.rows, groups.rows));
    let before = lemma_numbered(whole, cols, of, may, g, beside);
    lemma_mid_cols(cols, of, mid);
    assert(asks[0].name == of.count && asks[1].name == of.percent);
    assert(all.len() > 0) by {
        reveal(is_part);
    }
    assert forall|n: Text| #[trigger] place_of(mid, n) == column_of(n) by {
        reveal(shares_cols);
    }
    assert forall|i: int| 0 <= i < groups.rows.len() implies is_counted(
        mid,
        of,
        #[trigger] groups.rows[i],
    ) by {
        let row = groups.rows[i];
        assert(at(row, column_of(asks[0].name)) is Int);
        assert forall|t: int| 0 <= t < (of.by + of.fields).len() implies at(
            row,
            place_of(mid, #[trigger] (of.by + of.fields)[t]),
        ) is Str by {
            assert((of.by + of.fields)[t] == all[t]);
            assert(at(groups.rows[i], column_of(all[t])) is Str);
        }
    }
    assert forall|i: int, k: Seq<Text>|
        0 <= i < groups.rows.len() && k.len() == all.len() && #[trigger] has_keys(
            mid,
            all,
            k,
            #[trigger] groups.rows[i],
        ) implies at(groups.rows[i], column_of(of.percent)) == Value::Int(
        members(beside.rows, by_cells(s, to, of), k.take(of.by.len() as int), false).len() as int,
    ) by {
        lemma_group_percent(s, to, mid, of, before, beside, groups, i, k);
    }
    (before, beside)
}

/// A group has the number of its `by`.
#[verifier::spinoff_prover]
proof fn lemma_group_percent(
    s: Searched,
    to: Layout,
    mid: Layout,
    of: Ranked,
    before: Flow,
    beside: Flow,
    groups: Flow,
    i: int,
    k: Seq<Text>,
)
    requires
        numbered_so(s, before, of, beside),
        beside.cols == to,
        forall|n: Text| #[trigger] place_of(mid, n) == column_of(n),
        super::counted_flow::are_shaped(flat(of).fields, part_asks(of), groups.rows),
        super::counted_flow::are_steady(
            s,
            to,
            flat(of).fields,
            part_asks(of),
            beside.rows,
            groups.rows,
        ),
        0 <= i < groups.rows.len(),
        k.len() == flat(of).fields.len(),
        has_keys(mid, flat(of).fields, k, groups.rows[i]),
    ensures
        at(groups.rows[i], column_of(of.percent)) == Value::Int(
            members(
                beside.rows,
                by_cells(s, to, of),
                k.take(of.by.len() as int),
                false,
            ).len() as int,
        ),
{
    hide(numbered_so);
    hide(members);
    hide(cells_of);
    hide(at);
    hide(column_of);
    hide(place_of);
    hide(super::meaning::terms::text_of);
    hide(super::meaning::stages::statistics::read_of);
    hide(values_of);
    let (all, asks, row) = (flat(of).fields, part_asks(of), groups.rows[i]);
    assert(asks.len() == 2 && asks[1].name == of.percent && asks[1].function is Greatest
        && asks[1].of == Of::Field(of.percent));
    assert(super::counted_flow::keyed_so(all, k, row)) by {
        assert forall|t: int| 0 <= t < all.len() implies at(row, column_of(#[trigger] all[t]))
            == Value::Str(k[t]) by {
            assert(at(groups.rows[i], column_of(all[t])) is Str);
            lemma_str_text(at(row, column_of(all[t])));
            assert(place_of(mid, all[t]) == column_of(all[t]));
        }
    }
    let n = members(beside.rows, by_cells(s, to, of), k.take(of.by.len() as int), false).len();
    lemma_group_has(s, before, of, beside, k);
    assert(at(row, column_of(asks[1].name)) == Value::Int(n as int));
}

/// The text of a text is itself.
proof fn lemma_str_text(v: Value)
    requires
        v is Str,
    ensures
        super::meaning::terms::text_of(v) == Some(v->Str_0),
{
}

/// Each row of a group has the number of its `by`.
#[verifier::spinoff_prover]
proof fn lemma_group_has(s: Searched, before: Flow, of: Ranked, beside: Flow, k: Seq<Text>)
    requires
        numbered_so(s, before, of, beside),
        k.len() == flat(of).fields.len(),
    ensures
        every_has(
            s,
            beside.cols,
            members(beside.rows, cells_of(s, beside.cols, flat(of).fields), k, false),
            Of::Field(of.percent),
            members(
                beside.rows,
                by_cells(s, beside.cols, of),
                k.take(of.by.len() as int),
                false,
            ).len() as int,
        ),
{
    hide(super::looked_said::are_there);
    hide(super::meaning::stages::statistics::read_of);
    hide(values_of);
    hide(times_in);
    hide(members);
    let cells = cells_of(s, beside.cols, flat(of).fields);
    let n = of.by.len() as int;
    let front = k.take(n);
    let x = members(beside.rows, by_cells(s, beside.cols, of), front, false).len() as int;
    assert forall|i: int|
        0 <= i < beside.rows.len() && times_in(cells(beside.rows[i]), k, false)
            > 0 implies values_of(
        super::meaning::stages::statistics::read_of(
            s,
            beside.cols,
            #[trigger] beside.rows[i],
            Of::Field(of.percent),
        ),
    ) == seq![Value::Int(x)] by {
        let row = beside.rows[i];
        assert(cells(row).len() == k.len()) by {
            reveal(cells_of);
        }
        super::ranked_share_by::lemma_front(cells(row), k, n);
        assert(by_cells(s, beside.cols, of)(row) == cells(row).take(n));
        assert(has_by(s, beside.cols, of, row, front));
    }
    lemma_members_have(s, beside.cols, beside.rows, cells, k, Of::Field(of.percent), x);
}

/// What the last table is, of one that is allowed: what the command gives.
#[verifier::spinoff_prover]
proof fn lemma_share_ranking(
    whole: Whole,
    cols: Layout,
    mid: Layout,
    of: Ranked,
    rare: bool,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    f: Flow,
    after: Flow,
) -> (before: Flow)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        grouped_cols(
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            flat(of).fields,
            part_asks(of),
            mid,
        ),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> shares_fit(asks_of(g, whole), cols, of, f.rows),
        cut_of(
            whole,
            mid,
            of,
            rare,
            groups_of(
                whole,
                beside_cols(cols, Seq::empty(), all_asks(of), 1),
                flat(of).fields,
                part_asks(of),
                numbered_of(whole, cols, of, may),
            ),
        )(g, f),
        after.cols == mid && after.rows.len() == f.rows.len(),
        forall|i: int|
            0 <= i < f.rows.len() ==> {
                let (was, now) = (f.rows[i], #[trigger] after.rows[i]);
                &&& is_plain_row(was) && is_plain_row(now)
                &&& cell(now, column_of(of.percent)) == share_cells(of, was)[0]
                &&& forall|n: Text|
                    n != column_of(of.percent) ==> #[trigger] cell(now, n) == cell(was, n)
            },
    ensures
        may(g, before) && before.cols == cols,
        super::meaning::stages::statistics::ranking(asks_of(g, whole), before, of, rare, after),
{
    hide(beside_cols);
    hide(numbered_so);
    hide(grouped);
    hide(picks);
    hide(numbered_of);
    hide(grouped_cols);
    hide(shares_cols);
    hide(reads_bare);
    hide(is_plain_row);
    hide(share_cells);
    hide(is_row);
    hide(place_of);
    hide(column_of);
    hide(at);
    hide(cells_of);
    hide(members);
    hide(cut_of);
    hide(first_each);
    hide(by_values);
    hide(shares_fit);
    hide(is_counted);
    hide(has_keys);
    hide(is_share_row);
    hide(is_part);
    let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
    let (s, asks, all) = (asks_of(g, whole), part_asks(of), flat(of).fields);
    let more = groups_of(whole, to, all, asks, numbered_of(whole, cols, of, may));
    let (groups, found, run) = lemma_uncut(whole, mid, of, rare, more, g, f);
    let (before, beside) = lemma_share_groups(whole, cols, mid, of, may, g, groups);
    lemma_mid_cols(cols, of, mid);
    assert forall|i: int| 0 <= i < before.rows.len() implies reads_bare(
        s,
        cols,
        all,
        #[trigger] before.rows[i],
    ) by {
        assert(is_row(g, whole, before.cols, before.rows[i]));
        assert(are_untimed(cols, all)) by {
            reveal(is_part);
        }
        lemma_bare(g, whole, cols, all, before.rows[i]);
    }
    assert(shares_fit(s, cols, of, before.rows));
    assert(are_shared(of, f.rows, after.rows)) by {
        assert forall|i: int| 0 <= i < f.rows.len() implies is_share_row(
            of,
            f.rows[i],
            #[trigger] after.rows[i],
        ) by {
            assert(groups.rows.contains(f.rows[i]));
            let j = choose|j: int| 0 <= j < groups.rows.len() && groups.rows[j] == f.rows[i];
            lemma_has_number(s, cols, mid, of, beside, groups, j);
            lemma_are_shared(of, f.rows[i], after.rows[i]);
        }
    }
    assert(of.fields.len() > 0 && of.has_count && of.has_percent && of.count != of.percent && !flat(
        of,
    ).fields.contains(of.percent)) by {
        reveal(is_part);
    }
    if of.by.len() == 0 {
        lemma_share_whole(s, before, of, rare, beside, groups, found, f.rows, after);
    } else {
        lemma_share_each(s, before, of, rare, beside, groups, found, run, f.rows, after);
    }
    before
}

/// A row of a group has a number.
#[verifier::spinoff_prover]
proof fn lemma_has_number(
    s: Searched,
    cols: Layout,
    mid: Layout,
    of: Ranked,
    beside: Flow,
    groups: Flow,
    j: int,
)
    requires
        shares_cols(cols, beside.cols, mid, flat(of)),
        0 <= j < groups.rows.len(),
        is_counted(mid, of, groups.rows[j]),
        forall|i: int, k: Seq<Text>|
            0 <= i < groups.rows.len() && k.len() == flat(of).fields.len() && #[trigger] has_keys(
                mid,
                flat(of).fields,
                k,
                #[trigger] groups.rows[i],
            ) ==> at(groups.rows[i], column_of(of.percent)) == Value::Int(
                members(
                    beside.rows,
                    by_cells(s, beside.cols, of),
                    k.take(of.by.len() as int),
                    false,
                ).len() as int,
            ),
    ensures
        at(groups.rows[j], column_of(of.percent)) is Int,
{
    hide(at);
    hide(members);
    hide(column_of);
    hide(place_of);
    hide(super::meaning::terms::text_of);
    let all = flat(of).fields;
    let row = groups.rows[j];
    let k = Seq::new(all.len(), |t: int| at(row, place_of(mid, all[t]))->Str_0);
    assert(has_keys(mid, all, k, row)) by {
        assert forall|t: int| 0 <= t < all.len() implies super::meaning::terms::text_of(
            at(row, place_of(mid, #[trigger] all[t])),
        ) == Some(k[t]) by {
            assert(all[t] == (of.by + of.fields)[t]);
            lemma_str_text(at(row, place_of(mid, all[t])));
        }
    }
}

/// Without `by` the share is of all rows.
#[verifier::spinoff_prover]
proof fn lemma_share_whole(
    s: Searched,
    before: Flow,
    of: Ranked,
    rare: bool,
    beside: Flow,
    mid: Flow,
    found: Seq<int>,
    cut: Seq<Record>,
    after: Flow,
)
    requires
        of.by.len() == 0,
        of.fields.len() > 0,
        of.has_count && of.has_percent && of.count != of.percent,
        !flat(of).fields.contains(of.percent),
        shares_cols(before.cols, beside.cols, mid.cols, flat(of)),
        numbered_so(s, before, of, beside),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                flat(of).fields,
                #[trigger] before.rows[i],
            ),
        shares_fit(s, before.cols, of, before.rows),
        grouped(
            s,
            beside.cols,
            beside.rows,
            cells_of(s, beside.cols, flat(of).fields),
            flat(of).fields,
            part_asks(of),
            plainly(),
            mid,
        ),
        forall|i: int| 0 <= i < mid.rows.len() ==> is_counted(mid.cols, of, #[trigger] mid.rows[i]),
        forall|i: int, k: Seq<Text>|
            0 <= i < mid.rows.len() && k.len() == flat(of).fields.len() && #[trigger] has_keys(
                mid.cols,
                flat(of).fields,
                k,
                #[trigger] mid.rows[i],
            ) ==> at(mid.rows[i], column_of(of.percent)) == Value::Int(
                members(
                    beside.rows,
                    by_cells(s, beside.cols, of),
                    k.take(of.by.len() as int),
                    false,
                ).len() as int,
            ),
        picks(mid.cols, of, rare, mid.rows, found, cut),
        after.cols == mid.cols,
        are_shared(of, cut, after.rows),
    ensures
        ranking(s, before, of, rare, after),
{
    hide(super::meaning::stages::statistics::ranking);
    hide(members);
    hide(picks);
    hide(grouped);
    hide(reads_bare);
    hide(is_counted);
    hide(at);
    hide(column_of);
    hide(place_of);
    hide(cells_of);
    hide(are_shared);
    hide(shares_cols);
    hide(super::looked_said::are_there);
    hide(values_of);
    hide(times_in);
    hide(super::meaning::terms::text_of);
    hide(super::meaning::stages::statistics::read_of);
    assert(flat(of).by =~= of.by);
    assert(flat(of).fields =~= of.fields);
    assert(flat(of) == of);
    lemma_number_of_all(s, before, of, beside);
    assert(have_all(s, before, of, beside));
    assert forall|i: int| 0 <= i < mid.rows.len() implies is_counted(
        mid.cols,
        of,
        #[trigger] mid.rows[i],
    ) && at(mid.rows[i], column_of(of.percent)) == Value::Int(beside.rows.len() as int) by {
        lemma_whole_number(s, of, beside, mid, i);
    }
    lemma_shares(s, before, of, rare, beside, mid, found, cut, after);
}

/// The number of a group without `by`.
#[verifier::spinoff_prover]
proof fn lemma_whole_number(s: Searched, of: Ranked, beside: Flow, mid: Flow, j: int)
    requires
        of.by.len() == 0,
        0 <= j < mid.rows.len(),
        is_counted(mid.cols, of, mid.rows[j]),
        forall|i: int, k: Seq<Text>|
            0 <= i < mid.rows.len() && k.len() == flat(of).fields.len() && #[trigger] has_keys(
                mid.cols,
                flat(of).fields,
                k,
                #[trigger] mid.rows[i],
            ) ==> at(mid.rows[i], column_of(of.percent)) == Value::Int(
                members(
                    beside.rows,
                    by_cells(s, beside.cols, of),
                    k.take(of.by.len() as int),
                    false,
                ).len() as int,
            ),
    ensures
        at(mid.rows[j], column_of(of.percent)) == Value::Int(beside.rows.len() as int),
{
    hide(at);
    hide(column_of);
    hide(place_of);
    hide(cells_of);
    hide(super::meaning::terms::text_of);
    let all = flat(of).fields;
    let row = mid.rows[j];
    let k = Seq::new(all.len(), |t: int| at(row, place_of(mid.cols, all[t]))->Str_0);
    assert(has_keys(mid.cols, all, k, row)) by {
        assert forall|t: int| 0 <= t < all.len() implies super::meaning::terms::text_of(
            at(row, place_of(mid.cols, #[trigger] all[t])),
        ) == Some(k[t]) by {
            assert(all[t] == (of.by + of.fields)[t]);
            lemma_str_text(at(row, place_of(mid.cols, all[t])));
        }
    }
    assert(k.take(of.by.len() as int) =~= Seq::<Text>::empty());
    super::counted_rows::lemma_no_key_members(beside.rows, by_cells(s, beside.cols, of));
}

/// With `by` the share is of the rows of each.
#[verifier::spinoff_prover]
proof fn lemma_share_each(
    s: Searched,
    before: Flow,
    of: Ranked,
    rare: bool,
    beside: Flow,
    mid: Flow,
    found: Seq<int>,
    run: Seq<Record>,
    cut: Seq<Record>,
    after: Flow,
)
    requires
        of.by.len() > 0,
        of.fields.len() > 0,
        of.has_count && of.has_percent && of.count != of.percent,
        !flat(of).fields.contains(of.percent),
        shares_cols(before.cols, beside.cols, mid.cols, flat(of)),
        numbered_so(s, before, of, beside),
        forall|i: int|
            0 <= i < before.rows.len() ==> reads_bare(
                s,
                before.cols,
                flat(of).fields,
                #[trigger] before.rows[i],
            ),
        shares_fit(s, before.cols, of, before.rows),
        grouped(
            s,
            beside.cols,
            beside.rows,
            cells_of(s, beside.cols, flat(of).fields),
            flat(of).fields,
            part_asks(of),
            plainly(),
            mid,
        ),
        forall|i: int| 0 <= i < mid.rows.len() ==> is_counted(mid.cols, of, #[trigger] mid.rows[i]),
        forall|i: int, k: Seq<Text>|
            0 <= i < mid.rows.len() && k.len() == flat(of).fields.len() && #[trigger] has_keys(
                mid.cols,
                flat(of).fields,
                k,
                #[trigger] mid.rows[i],
            ) ==> at(mid.rows[i], column_of(of.percent)) == Value::Int(
                members(
                    beside.rows,
                    by_cells(s, beside.cols, of),
                    k.take(of.by.len() as int),
                    false,
                ).len() as int,
            ),
        picks(mid.cols, unlimited(of), rare, mid.rows, found, run),
        cut == if of.most > 0 {
            first_each(run, |row: Record| by_values(mid.cols, of, row), of.most)
        } else {
            run
        },
        after.cols == mid.cols,
        are_shared(of, cut, after.rows),
    ensures
        ranking(s, before, of, rare, after),
{
    hide(super::meaning::stages::statistics::ranking);
    hide(members);
    hide(picks);
    hide(grouped);
    hide(reads_bare);
    hide(is_counted);
    hide(has_keys);
    hide(at);
    hide(column_of);
    hide(place_of);
    hide(cells_of);
    hide(are_shared);
    hide(shares_cols);
    hide(first_each);
    hide(by_values);
    hide(super::looked_said::are_there);
    assert(have_rows(s, before, flat(of), beside));
    lemma_shares_by(s, before, of, rare, beside, mid, found, run, cut, after);
}

// ---- The stages
/// Whether a table is that of the groups with their shares.
pub(in crate::spl) open spec fn is_share_of(from: Table, to: Table, of: Ranked, t: Term) -> bool {
    &&& cols_of(to) == cols_of(from) && to.order == from.order
    &&& super::mapped::maps(
        to.plan.formal(),
        from.plan.formal(),
        share_set(of, t),
        None,
        no_names(),
    )
    &&& forall|w: World, here: Scope| #[trigger] worth(w, t, here, share_cells(of, here.row)[0])
}

/// The rows with their shares are what the command gives.
#[verifier::spinoff_prover]
proof fn lemma_last_flow(
    me: Lowering,
    cols: Layout,
    from: Table,
    to: Table,
    of: Ranked,
    rare: bool,
    t: Term,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        is_part(cols, of),
        cols.elements == Map::<Text, Text>::empty(),
        from.order is Unknown,
        is_share_of(from, to, of, t),
        grouped_cols(
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            flat(of).fields,
            part_asks(of),
            cols_of(from),
        ),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> shares_fit(asks_of(g, me.whole()), cols, of, f.rows),
        flows(
            me,
            from,
            cut_of(
                me.whole(),
                cols_of(from),
                of,
                rare,
                groups_of(
                    me.whole(),
                    beside_cols(cols, Seq::empty(), all_asks(of), 1),
                    flat(of).fields,
                    part_asks(of),
                    numbered_of(me.whole(), cols, of, may),
                ),
            ),
        ),
    ensures
        flows(me, to, ranked_of(me.whole(), cols, of, rare, may)),
{
    hide(is_row);
    hide(cols_of);
    hide(beside_cols);
    hide(groups_of);
    hide(numbered_of);
    hide(grouped_cols);
    hide(super::meaning::stages::statistics::ranking);
    hide(made_row);
    hide(share_cells);
    hide(cut_of);
    hide(shares_fit);
    hide(shares_cols);
    hide(is_plain_row);
    hide(is_part);
    let (whole, mid) = (me.whole(), cols_of(from));
    let some = cut_of(
        whole,
        mid,
        of,
        rare,
        groups_of(
            whole,
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            flat(of).fields,
            part_asks(of),
            numbered_of(whole, cols, of, may),
        ),
    );
    let more = ranked_of(whole, cols, of, rare, may);
    let set = share_set(of, t);
    let values = |g: Ground, row: Record| share_cells(of, row);
    let made = |g: Ground, row: Record| made_row(row, set, None, no_names(), values(g, row));
    assert(share_cells(of, Seq::empty()).len() == 1) by {
        reveal(share_cells);
    }
    lemma_maps_made(me, from, to, some, seq![t], set, None, no_names(), values, made);
    lemma_mid_cols(cols, of, mid);
    assert forall|n: Text| #[trigger] place_of(mid, n) == column_of(n) by {
        reveal(shares_cols);
    }
    assert(known_of(mid, of.percent) == (Column { kind: Kind::Num, list: false, evaluated: false }))
        by {
        reveal(shares_cols);
    }
    assert(is_shared(mid, of.percent)) by {
        reveal(is_part);
    }
    assert forall|g: Ground, row: Record| is_given(me, from, some, g, row) implies is_row(
        g,
        whole,
        cols_of(to),
        #[trigger] made(g, row),
    ) by {
        lemma_share_row(g, whole, mid, of, t, row);
    }
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == mid && super::flows::is_run(me, g) && rows_in(
            g,
            whole,
            f,
        ) implies more(g, made_flow(g, made, cols_of(to), f)) by {
        let after = made_flow(g, made, cols_of(to), f);
        assert forall|i: int| 0 <= i < f.rows.len() implies {
            let (was, now) = (f.rows[i], #[trigger] after.rows[i]);
            &&& is_plain_row(was) && is_plain_row(now)
            &&& cell(now, column_of(of.percent)) == share_cells(of, was)[0]
            &&& forall|n: Text|
                n != column_of(of.percent) ==> #[trigger] cell(now, n) == cell(was, n)
        } by {
            assert(is_row(g, whole, mid, f.rows[i]));
            lemma_share_row(g, whole, mid, of, t, f.rows[i]);
            assert(after.rows[i] == made(g, f.rows[i]));
        }
        let before = lemma_share_ranking(whole, cols, mid, of, rare, may, g, f, after);
        assert(may(g, before));
    }
    lemma_mapped_flow(me, from, to, made, some, more);
}

/// What the command gives of a table that is allowed.
pub(in crate::spl) open spec fn ranked_of(
    whole: Whole,
    cols: Layout,
    of: Ranked,
    rare: bool,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|before: Flow| #[trigger]
            may(g, before) && before.cols == cols && super::meaning::stages::statistics::ranking(
                asks_of(g, whole),
                before,
                of,
                rare,
                after,
            )
}

/// The tables on the way.
#[cfg(verus_keep_ghost)]
pub(in crate::spl) ghost struct Way {
    /// The rows that have every field, in an order.
    pub(in crate::spl) there: Table,
    pub(in crate::spl) test: crate::form::Predicate,
    /// The same in none.
    pub(in crate::spl) open: Table,
    /// With the number beside them, before and after the column is known.
    pub(in crate::spl) window: Table,
    pub(in crate::spl) beside: Table,
    pub(in crate::spl) keys: Seq<Term>,
    pub(in crate::spl) terms: Seq<super::counted_tests::Source>,
    pub(in crate::spl) counts: Counts,
    /// The groups, those that are kept, and the terms of their order.
    pub(in crate::spl) groups: Table,
    pub(in crate::spl) kept: Table,
    pub(in crate::spl) order: Seq<Term>,
    /// The order and the terms of `by`, where the first of each are kept.
    pub(in crate::spl) sorted: Running,
    pub(in crate::spl) per: Seq<Term>,
    /// The share.
    pub(in crate::spl) share: Term,
}

/// Whether a table is that of the rows that have every field, each with how many they are.
pub(in crate::spl) open spec fn is_numbered(
    was: Lowering,
    from: Table,
    to: Table,
    of: Ranked,
    by: Way,
) -> bool {
    let cols = cols_of(from);
    let none = Seq::<Text>::empty();
    &&& asks_there(was, from, by.test, flat(of).fields)
    &&& cols_of(by.there) == cols && by.there.order == from.order
    &&& forall|p: means::Plan| #[trigger]
        says_plan(by.there.plan.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
            && says_plan(from.plan.formal(), *input) && crate::made::says(
            by.test.formal(),
            condition,
        ))
    &&& cols_of(by.open) == cols && by.open.plan == by.there.plan && by.open.order is Unknown
    &&& is_beside_node(
        was,
        by.open,
        by.window,
        of.by,
        all_asks(of),
        ask_columns(all_asks(of)),
        by.keys,
        by.terms,
        Seen::All,
    )
    &&& to.plan == by.window.plan && to.order == by.window.order
    &&& cols_of(to) == beside_cols(cols, none, all_asks(of), 1)
}

/// Whether a table is made of another this way.
#[verifier::opaque]
pub(in crate::spl) open spec fn is_made_so(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Ranked,
    rare: bool,
    by: Way,
) -> bool {
    &&& is_numbered(was, from, by.beside, of, by)
    &&& is_parting(by.counts, of) && all_asked(by.counts.items@) == part_asks(of)
    &&& groups_said(was, by.beside, me, by.groups, by.counts)
    &&& if is_each(of) {
        is_each_of(by.groups, by.kept, of, rare, by.sorted, by.per)
    } else {
        is_cut_of(by.groups, by.kept, of, rare, by.order)
    }
    &&& is_share_of(by.kept, to, of, by.share)
}

/// Such a table has the columns that the search says.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_share_layout(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Ranked,
    rare: bool,
    by: Way,
)
    requires
        is_made_so(was, from, me, to, of, rare, by),
        is_part(cols_of(from), of),
        cut_free(me, was),
        was.elements() == Map::<Text, Text>::empty(),
    ensures
        cols_of(to) == super::laid::share_layout(cols_of(from), of),
{
    hide(cols_of);
    hide(beside_cols);
    hide(grouped_cols);
    hide(part_asks);
    hide(all_asks);
    hide(is_beside_node);
    reveal(is_made_so);
    assert(cols_of(from).elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    lemma_part_no_clock(cols_of(from), of);
    assert(cols_of(by.kept) == cols_of(by.groups));
    super::laid::lemma_grouped_layout(
        cols_of(by.beside),
        flat(of).fields,
        part_asks(of),
        cols_of(to),
    );
}

/// It stops where the rows before it do, if the groups do.
#[verifier::spinoff_prover]
proof fn lemma_share_stops(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Ranked,
    rare: bool,
    by: Way,
)
    requires
        is_made_so(was, from, me, to, of, rare, by),
        super::flows::goes_on(me, was),
        super::stopped::carries(was, by.beside, me, by.groups),
    ensures
        super::stopped::carries(was, from, me, to),
{
    use super::stopped::{lemma_carries_over, lemma_carries_placed};
    reveal(is_made_so);
    super::flows::lemma_goes_on_itself(was);
    super::flows::lemma_goes_on_itself(me);
    lemma_carries_over(was, from, was, by.there);
    lemma_carries_placed(was, by.there, by.open);
    lemma_carries_over(was, by.open, was, by.window);
    lemma_carries_placed(was, by.window, by.beside);
    if is_each(of) {
        assert(super::ranked_each::is_some_each(by.groups, by.kept, of, rare));
        super::ranked::lemma_each_stops(me, by.groups, by.kept, of, rare);
    } else {
        super::ranked::lemma_cut_stops(me, by.groups, by.kept, of, rare, by.order);
    }
    lemma_carries_over(me, by.kept, me, to);
}

/// Whether it is so some way.
pub(in crate::spl) open spec fn is_some_share(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Ranked,
    rare: bool,
) -> bool {
    exists|by: Way| #[trigger] is_made_so(was, from, me, to, of, rare, by)
}

/// The groups of the rows with the number, in their order, of the tables that are allowed.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_kept_flow(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Ranked,
    rare: bool,
    by: Way,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        is_part(cols_of(from), of),
        is_made_so(was, from, me, to, of, rare, by),
        cut_free(me, was),
        flows(was, from, may),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) ==> shares_fit(
                asks_of(g, was.whole()),
                cols_of(from),
                of,
                f.rows,
            ),
    ensures
        me.whole() == was.whole(),
        grouped_cols(
            beside_cols(cols_of(from), Seq::empty(), all_asks(of), 1),
            flat(of).fields,
            part_asks(of),
            cols_of(by.kept),
        ),
        flows(
            me,
            by.kept,
            cut_of(
                was.whole(),
                cols_of(by.kept),
                of,
                rare,
                groups_of(
                    was.whole(),
                    beside_cols(cols_of(from), Seq::empty(), all_asks(of), 1),
                    flat(of).fields,
                    part_asks(of),
                    numbered_of(was.whole(), cols_of(from), of, may),
                ),
            ),
        ),
{
    hide(cols_of);
    hide(beside_cols);
    hide(is_part);
    hide(is_beside_node);
    hide(groups_of);
    hide(all_few);
    hide(grouped_cols);
    hide(beside_of);
    hide(there_of);
    hide(is_parting);
    hide(picked_of);
    hide(each_of);
    hide(super::ranked_flow::is_cut);
    hide(asks_there);
    hide(is_share_of);
    hide(part_asks);
    hide(all_asks);
    hide(place_of);
    hide(shares_fit);
    reveal(is_made_so);
    let (whole, cols) = (was.whole(), cols_of(from));
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    let all = flat(of).fields;
    let there = there_of(whole, cols, all, may);
    lemma_there_flow(was, from, by.there, by.test, all, may);
    lemma_let_go(was, by.there, by.open, there);
    lemma_number_flow(was, by.open, by.window, by.beside, of, by.keys, by.terms, there);
    let less = numbered_of(whole, cols, of, may);
    assert(flows(was, by.beside, less));
    lemma_part_few(whole, cols, of, may);
    assert(texts_of(by.counts.by->0@) == all) by {
        reveal(is_parting);
    }
    let to_cols = cols_of(by.beside);
    assert(all_few(was.whole(), to_cols, all, part_asks(of), less));
    let more = groups_of(whole, to_cols, all, part_asks(of), less);
    assert(super::counted_turns::turns_known(by.beside.order, part_asks(of))) by {
        reveal(part_asks);
    }
    lemma_part_no_clock(cols, of);
    assert(flows(me, by.groups, more) && grouped_cols(
        to_cols,
        all,
        part_asks(of),
        cols_of(by.groups),
    ));
    super::flows::lemma_goes_on_same(me, was);
    assert forall|n: Text| #[trigger] place_of(cols_of(by.groups), n) == column_of(n) by {
        lemma_after_place(to_cols, all, part_asks(of), cols_of(by.groups), n);
    }
    if is_each(of) {
        lemma_each_flow(me, by.groups, by.kept, of, rare, by.sorted, by.per, more);
    } else {
        lemma_picked_flow(me, by.groups, by.kept, of, rare, by.order, more);
    }
}

/// A table that is made so says what the command gives of each table before it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_shared(
    was: Lowering,
    from: Table,
    me: Lowering,
    to: Table,
    of: Ranked,
    rare: bool,
    by: Way,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        is_part(cols_of(from), of),
        is_made_so(was, from, me, to, of, rare, by),
        cut_free(me, was),
        flows(was, from, may),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) ==> shares_fit(
                asks_of(g, was.whole()),
                cols_of(from),
                of,
                f.rows,
            ),
    ensures
        flows(me, to, ranked_of(was.whole(), cols_of(from), of, rare, may)),
{
    hide(cols_of);
    hide(beside_cols);
    hide(is_part);
    hide(groups_of);
    hide(grouped_cols);
    hide(numbered_of);
    hide(cut_of);
    hide(shares_fit);
    hide(is_share_of);
    hide(ranked_of);
    lemma_kept_flow(was, from, me, to, of, rare, by, may);
    assert(cols_of(from).elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    assert(by.kept.order is Unknown && is_share_of(by.kept, to, of, by.share)) by {
        reveal(is_made_so);
    }
    lemma_last_flow(me, cols_of(from), by.kept, to, of, rare, by.share, may);
}

} // verus!

/// Whether the column of the shares and the fields are proved.
#[verus_spec(r =>
    ensures
        r == (is_shared(cols_of(*table), percent@) && are_untimed(cols_of(*table), texts_of(fields@))),
)]
pub(super) fn may_share(percent: &str, fields: &[String], table: &Table) -> bool {
    if !super::counted::is_name(percent)
        || percent == "_time"
        || percent == "_indextime"
        || matches!(table.column(percent).kind, Kind::Time)
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            forall|k: int| 0 <= k < i ==> !(known_of(cols_of(*table), #[trigger] texts_of(fields@)[k]).kind is Time),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        proof! { assert(texts_of(fields@)[i as int] == fields@[i as int]@); }
        if matches!(table.column(fields[i].as_str()).kind, Kind::Time) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether no field of `by` may hold a list.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < by@.len() ==> !(known_of(cols_of(*table), #[trigger] texts_of(by@)[i])).list,
)]
pub(super) fn are_single(by: &[String], table: &Table) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
            forall|k: int| 0 <= k < i ==> !(known_of(cols_of(*table), #[trigger] texts_of(by@)[k])).list,
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        proof! { assert(texts_of(by@)[i as int] == by@[i as int]@); }
        if table.column(by[i].as_str()).list {
            return false;
        }
        i += 1;
    }
    true
}

/// Each field with itself.
#[verus_spec(r => ensures seconds(r@) == texts_of(fields@))]
fn twice(fields: &[String]) -> Vec<(String, String)> {
    let mut r: Vec<(String, String)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k]).1@ == fields@[k]@,
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        r.push((fields[i].clone(), fields[i].clone()));
        i += 1;
    }
    proof! { assert(seconds(r@) =~= texts_of(fields@)); }
    r
}

/// The counts that `stats` would be asked: how many rows each group has, and how many those of
/// its `by` are.
#[verus_spec(r =>
    ensures
        is_parting(r, asks.said()),
)]
fn parting(asks: &Asks, of: &Stage) -> Counts {
    let (count, percent) = (&asks.count.0, &asks.percent.0);
    let many = Item {
        at: of.at.clone(),
        same: Some(("count".to_owned(), "count".to_owned())),
        asks: Some(Aggregation {
            function: "count".to_owned(),
            alias: Some(count.clone()),
            of: None,
        }),
    };
    let all = Item {
        at: of.at.clone(),
        same: Some(("max".to_owned(), percent.clone())),
        asks: Some(Aggregation {
            function: "max".to_owned(),
            alias: Some(percent.clone()),
            of: Some(Reads::Name(of.at.clone(), percent.clone())),
        }),
    };
    let by = joined(&asks.by, &asks.fields);
    proof! { assert(texts_of(by@) =~= flat(asks.said()).fields); }
    Counts {
        items: vec![many, all],
        by: Some(by),
        over: Vec::new(),
        has_where: false,
    }
}

/// The rows that have every field, each with how many of them have its `by`.
#[verus_spec(r =>
    ensures
        exists|by: Way| #[trigger] is_numbered(*me, table, r, asks.said(), by),
)]
fn numbered(me: &Lowering, asks: &Asks, table: Table) -> Table {
    proof_decl! { let ghost from = table; }
    let every = joined(&asks.by, &asks.fields);
    proof! { assert(texts_of(every@) =~= flat(asks.said()).fields); }
    let fields = twice(every.as_slice());
    let test = all_there(me, &table, fields.as_slice());
    proof_decl! { let ghost meets = test; }
    let there = table.filtered(test);
    proof_decl! { let ghost rows = there; }
    let open = Table {
        order: Running::Unknown,
        ..there
    };
    proof_decl! { let ghost loose = open; }
    let all = vec![Ask {
        name: asks.percent.0.clone(),
        word: Function::Count,
        of: What::Rows,
        text: "count",
    }];
    let tests = vec![None];
    let none: Vec<String> = Vec::new();
    let at = places(all.as_slice());
    proof! {
        assert(asked_all(all@) =~= all_asks(asks.said()));
        assert(texts_of(none@) =~= Seq::<Text>::empty());
        assert(all_tested(*me, open, asked_all(all@), tests@));
    }
    let mid = window(
        me,
        asks.by.as_slice(),
        all.as_slice(),
        at.as_slice(),
        tests.as_slice(),
        Rows::All,
        open,
    );
    proof_decl! {
        let ghost under = mid;
        let ghost (keys, terms) = choose|keys: Seq<Term>, terms: Seq<super::counted_tests::Source>|
            #[trigger] is_beside_node(*me, loose, mid, texts_of(asks.by@), asked_all(all@), texts_of(at@), keys, terms, Seen::All);
    }
    let r = with_columns(mid, all.as_slice(), none.as_slice());
    proof! {
        let by = Way {
            there: rows,
            test: meets,
            open: loose,
            window: under,
            keys,
            terms,
            ..arbitrary()
        };
        assert(is_numbered(*me, from, r, asks.said(), by));
    }
    r
}

/// The share of each row: its count times a hundred over how many there are.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope| #[trigger] worth(w, r, here, share_cells(asks.said(), here.row)[0]),
)]
fn share(asks: &Asks) -> Term {
    let count = read_column(&own(asks.count.0.as_str()));
    let total = read_column(&own(asks.percent.0.as_str()));
    let hundred = whole(100);
    proof_decl! { let ghost (a, b, h) = (count, total, hundred); }
    let times = work(Work::Multiply, count, hundred);
    proof_decl! { let ghost part = times; }
    let r = work(Work::Divide, times, total);
    proof! {
        let of = asks.said();
        assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, share_cells(of, here.row)[0]) by {
            let (x, y) = (at(here.row, column_of(of.count)), at(here.row, column_of(of.percent)));
            assert(reads(a, column_of(of.count)) && reads(b, column_of(of.percent)));
            assert(two_worth(w, a, h, here, x, Value::Int(100)));
            assert(two_worth(w, part, b, here, Work::Multiply.gives(x, Value::Int(100)), y));
        }
    }
    r
}

/// The values with their counts and their shares.
#[verus_spec(r =>
    requires
        is_part(cols_of(table), asks.said()),
    ensures
        super::flows::goes_on(*final(me), *old(me)),
        is_some_share(*old(me), table, *final(me), r, asks.said(), !top),
        super::stopped::has_no_element(*old(me)) && cut_free(*final(me), *old(me))
            ==> super::stopped::carries(*old(me), table, *final(me), r),
)]
pub(super) fn shared(me: &mut Lowering, of: &Stage, asks: &Asks, top: bool, table: Table) -> Table {
    proof_decl! { let ghost (was, from, said) = (*me, table, asks.said()); }
    proof! { assert(texts_of(asks.by@).len() == asks.by@.len()); }
    let beside = numbered(me, asks, table);
    proof_decl! { let ghost way = choose|by: Way| #[trigger] is_numbered(was, from, beside, said, by); }
    let counts = parting(asks, of);
    let stats = Stage {
        at: of.at.clone(),
        name: "stats".to_owned(),
        given: Vec::new(),
        options: Vec::new(),
        does: super::plain::Does::Top(Vec::new()),
    };
    proof_decl! { let ghost numbers = beside; }
    proof! {
        assert(cols_of(from).elements == Map::<Text, Text>::empty());
        lemma_part_told(cols_of(from), said, stats, counts);
    }
    let groups = match counted(me, &stats, &counts, beside) {
        Ok(groups) => groups,
        // Nothing comes here: what is asked is proved.
        Err(beside) => {
            proof! { assert(false); }
            return beside;
        }
    };
    proof_decl! { let ghost all = groups; }
    let kept = if asks.most.0 > 0 && !asks.by.is_empty() {
        cut_each(me, asks, top, groups)
    } else {
        cut(asks, top, groups)
    };
    proof_decl! {
        let ghost some = kept;
        let ghost rare = !top;
        let ghost order = choose|order: Seq<Term>| #[trigger] is_cut_of(all, kept, said, rare, order);
        let ghost (sorted, per) = choose|sorted: Running, per: Seq<Term>| #[trigger] is_each_of(all, kept, said, rare, sorted, per);
    }
    let part = share(asks);
    proof_decl! { let ghost term = part; }
    let set = vec![(own(asks.percent.0.as_str()), part)];
    proof_decl! { let ghost given = set@; }
    let plan = kept.plan.map(set);
    proof! {
        lemma_maps(plan.formal(), some.plan.formal(), given);
        assert(sets(given) =~= share_set(said, term));
    }
    let to = Table { plan, ..kept };
    proof! {
        let by = Way {
            beside: numbers,
            counts,
            groups: all,
            kept: some,
            order,
            sorted,
            per,
            share: term,
            ..way
        };
        super::ranked::lemma_groups_go_on(was, *me, numbers, all, counts);
        reveal(is_made_so);
        assert(is_made_so(was, from, *me, to, said, !top, by));
        if super::stopped::has_no_element(was) && cut_free(*me, was) {
            lemma_share_stops(was, from, *me, to, said, !top, by);
        }
    }
    to
}
