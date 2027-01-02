//! `top` and `rare` with the share of each value, where there is no `by`.
//!
//! The rows that have every field are counted beside each, and the groups of them keep the
//! greatest of that number, which is one in all rows: the share is the count times a hundred
//! over it. So a row whose field has several values is one row of the number, as Splunk has it.
//!
//! What is proved: [`shared`] gives what the meaning's `ranking` asks for ([`lemma_shared`]).
//!
//! Left out of what is said, by name ([`is_shared`]): a `by`, a `percentfield`
//! with a `*`, and one that is `_time` or `_indextime` or that holds a time. The table is in reach
//! where the count of each group times a hundred has 64 bits (`staged::table_in_reach`).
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
use super::counted_said::{grouped_cols, is_told, lemma_after_place, texts_found, told_groups};
#[cfg(verus_keep_ghost)]
use super::expression::cut_free;
#[cfg(verus_keep_ghost)]
use super::extracted_said::lemma_field_cell;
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
    Asked, Of, Ranked, all_asked, asked, cells_of, grouped, held_in, keys_said, members, names_of,
    said_again, times_in, values_of,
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
#[cfg(verus_keep_ghost)]
use super::ranked_flow::{lemma_picked_flow, picked_of};
#[cfg(verus_keep_ghost)]
use super::ranked_said::{is_counted, picks, plainly};
#[cfg(verus_keep_ghost)]
use super::ranked_share_said::{
    all_asks, are_shared, has_name, have_all, is_share_row, lemma_shares, part_asks, reads_bare,
    share_value, shares_cols, shares_fit,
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

/// What is asked, where it is proved.
pub(in crate::spl) open spec fn is_part(cols: Layout, of: Ranked) -> bool {
    &&& of.by.len() == 0 && of.fields.len() > 0
    &&& of.has_count && of.has_percent && of.count != of.percent
    &&& keys_said(of.fields) && are_untimed(cols, of.fields)
    &&& !of.fields.contains(of.count) && !of.fields.contains(of.percent)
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
            Seq::empty(),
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
                Seq::empty(),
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
    let (cols, asks, by) = (cols_of(from), all_asks(of), Seq::<Text>::empty());
    let at = ask_columns(asks);
    assert(asks.len() == 1 && at.len() == 1);
    assert(names_of(asks) =~= seq![of.percent]);
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    assert(told_beside(cols, by, asks));
    assert(is_plain_write(cols, by, asks[0]));
    lemma_direct_fit(me.whole(), cols, by, asks);
    assert forall|g: Ground, f: Flow| #[trigger] may(g, f) && f.cols == cols implies beside_ready(
        asks_of(g, me.whole()),
        cols,
        by,
        asks,
        Seen::All,
        f.rows,
    ) by {
        lemma_reads_none(asks_of(g, me.whole()), cols, f.rows);
    }
    assert(asks.len() == 1nat);
    lemma_beside_flow(me, from, to, by, asks, at, keys, terms, Seen::All, may);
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

/// The one number beside a row, where there is no key.
#[verifier::spinoff_prover]
proof fn lemma_one_number(
    s: Searched,
    cols: Layout,
    ask: Asked,
    rows: Seq<Record>,
    row: Record,
    v: Value,
)
    requires
        ask.function is Count && ask.of is Rows,
        is_one_beside(s, cols, Seq::empty(), ask, rows, row, v),
    ensures
        v == Value::Int(rows.len() as int),
{
    hide(texts_found);
    hide(held_in);
    hide(super::meaning::stages::statistics::numbers_in);
    hide(super::meaning::stages::statistics::texts_in);
    hide(super::meaning::stages::rows::row_key);
    hide(super::meaning::stages::statistics::of_key);
    lemma_every_key(s, cols, rows, row);
    assert(v is Int);
    assert(one(v) == v);
    let of = super::meaning::stages::statistics::of_key(s, cols, Seq::empty(), rows, row);
    assert(of == rows);
    assert(super::meaning::stages::statistics::gives(s, cols, rows, false, ask, v));
    assert(super::meaning::stages::statistics::counts_rows(s, cols, rows, ask.of, v));
    lemma_that_many(v, rows.len() as int);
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
        sits(s, cols, Seq::empty(), all_asks(of), ask_columns(all_asks(of)), rows, row, now),
    ensures
        cell(now, column_of(of.percent)) == Value::Int(rows.len() as int),
        forall|n: Text| n != column_of(of.percent) ==> #[trigger] cell(now, n) == cell(row, n),
        is_plain_row(now),
{
    hide(is_plain_row);
    hide(said_row);
    hide(is_one_beside);
    hide(cell);
    hide(column_of);
    let (asks, by, p) = (all_asks(of), Seq::<Text>::empty(), column_of(of.percent));
    let at = ask_columns(asks);
    assert(asks.len() == 1 && asks[0].name == of.percent);
    assert(at =~= seq![p]);
    let said = choose|said: Seq<Value>| #[trigger]
        is_given_beside(s, cols, by, asks, rows, row, said) && now == said_row(row, at, said);
    assert(is_one_beside(s, cols, by, asks[0], rows, row, said[0]));
    lemma_one_number(s, cols, asks[0], rows, row, said[0]);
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
            &&& cells_of(s, cols, of.fields)(row) == cells_of(s, to, of.fields)(now)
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
    assert(!of.fields.contains(of.percent)) by {
        reveal(is_part);
    }
    lemma_number_keys(s, cols, to, of, row, now);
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

/// What stands in each row of such a table.
#[verifier::spinoff_prover]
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
        was.rows == before.rows.filter(|row: Record| are_there(cols, row, of.fields)),
        rows_in(g, whole, was),
        beside.cols == beside_cols(cols, Seq::empty(), all_asks(of), 1),
        sits_beside(
            asks_of(g, whole),
            cols,
            Seq::empty(),
            all_asks(of),
            ask_columns(all_asks(of)),
            Seen::All,
            was.rows,
            beside.rows,
        ),
    ensures
        have_all(asks_of(g, whole), before, of, beside),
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
    hide(ask_columns);
    hide(all_asks);
    let (s, asks, by) = (asks_of(g, whole), all_asks(of), Seq::<Text>::empty());
    let at = ask_columns(asks);
    let n = was.rows.len();
    assert forall|i: int| 0 <= i < n implies cells_of(s, cols, of.fields)(#[trigger] was.rows[i])
        == cells_of(s, beside.cols, of.fields)(beside.rows[i]) && values_of(
        super::meaning::stages::statistics::read_of(
            s,
            beside.cols,
            beside.rows[i],
            Of::Field(of.percent),
        ),
    ) == seq![Value::Int(n as int)] by {
        let (row, now) = (was.rows[i], beside.rows[i]);
        assert(is_row(g, whole, cols, row));
        assert(is_plain_row(row)) by {
            reveal(is_row);
        }
        assert(sits(s, cols, by, asks, at, was.rows, row, now));
        lemma_number_row(s, cols, of, was.rows, row, now);
        lemma_number_cells(s, cols, of, row, now, n as int);
    }
    super::cells::lemma_same_filter(
        before.rows,
        |row: Record| are_there(cols, row, of.fields),
        |row: Record| are_there(before.cols, row, of.fields),
    );
}

/// Without a key every row has the one of each.
proof fn lemma_every_key(s: Searched, cols: Layout, rows: Seq<Record>, row: Record)
    ensures
        super::meaning::stages::rows::row_key(s, cols, Seq::empty(), row) is Some,
        super::meaning::stages::statistics::of_key(s, cols, Seq::empty(), rows, row) == rows,
{
    use super::meaning::stages::rows::row_key;
    let none = Seq::<Text>::empty();
    assert forall|r: Record| #[trigger]
        row_key(s, cols, none, r) == row_key(s, cols, none, row) by {
        assert(row_key(s, cols, none, r)->0 =~= row_key(s, cols, none, row)->0);
    }
    super::counted_flow::lemma_all_kept(
        rows,
        |r: Record| row_key(s, cols, none, r) == row_key(s, cols, none, row),
    );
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
            of.fields,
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
    assert forall|i: int| 0 <= i < of.fields.len() implies !(known_of(
        to,
        #[trigger] of.fields[i],
    ).kind is Time) by {
        assert(of.fields.contains(of.fields[i]));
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
    assert forall|i: int| 0 <= i < of.fields.len() implies !(known_of(
        to,
        #[trigger] of.fields[i],
    ).kind is Time) by {
        assert(of.fields.contains(of.fields[i]));
    }
    lemma_part_asked(of, counts);
    lemma_part_groups(to, of);
}

/// Whether some counts are those.
pub(in crate::spl) open spec fn is_parting(counts: Counts, of: Ranked) -> bool {
    &&& !counts.has_where && counts.over@.len() == 0
    &&& counts.by matches Some(by) && texts_of(by@) == of.fields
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
proof fn lemma_part_ready(s: Searched, to: Layout, of: Ranked, rows: Seq<Record>, n: int)
    requires
        every_has(s, to, rows, Of::Field(of.percent), n),
    ensures
        super::counted_table::few_texts(s, to, part_asks(of), rows),
        super::counted_table::all_ready(s, to, of.fields, part_asks(of), rows),
        super::counted_tests::rows_reached(s, to, part_asks(of), rows),
{
    hide(texts_found);
    hide(held_in);
    hide(every_has);
    hide(members);
    hide(cells_of);
    hide(super::counted_sums::sum_fits);
    hide(super::meaning::stages::statistics::numbers_in);
    let asks = part_asks(of);
    assert(asks.len() == 2 && asks[0].of is Rows && asks[1].of == Of::Field(of.percent));
    assert(asks[0].function is Count && asks[1].function is Greatest);
    lemma_reads_none(s, to, rows);
    lemma_one_text(s, to, rows, Of::Field(of.percent), n);
    assert(super::counted_table::few_texts(s, to, asks, rows));
    assert(super::counted_table::all_ready(s, to, of.fields, asks, rows));
    assert(super::counted_tests::rows_reached(s, to, asks, rows));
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
    ensures
        all_few(
            whole,
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            of.fields,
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
    ) && super::counted_table::all_ready(asks_of(g, whole), to, of.fields, asks, f.rows)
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
    ensures
        super::counted_table::few_texts(asks_of(g, whole), f.cols, part_asks(of), f.rows),
        super::counted_table::all_ready(
            asks_of(g, whole),
            f.cols,
            of.fields,
            part_asks(of),
            f.rows,
        ),
        super::counted_tests::rows_reached(asks_of(g, whole), f.cols, part_asks(of), f.rows),
{
    hide(have_all);
    hide(super::counted_table::few_texts);
    hide(super::counted_table::all_ready);
    hide(super::counted_tests::rows_reached);
    hide(numbered_of);
    hide(part_asks);
    hide(is_part);
    hide(asks_of);
    let before = lemma_numbered(whole, cols, of, may, g, f);
    let n = lemma_every_number(asks_of(g, whole), before, of, f);
    lemma_part_ready(asks_of(g, whole), f.cols, of, f.rows, n);
}

/// Each row of it has the number.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
proof fn lemma_every_number(s: Searched, before: Flow, of: Ranked, f: Flow) -> (n: int)
    requires
        have_all(s, before, of, f),
    ensures
        every_has(s, f.cols, f.rows, Of::Field(of.percent), n),
{
    hide(every_has);
    hide(cells_of);
    hide(are_there);
    before.rows.filter(|row: Record| are_there(before.cols, row, of.fields)).len() as int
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
        Seq::empty(),
        all_asks(of),
        ask_columns(all_asks(of)),
        Seen::All,
        beside_cols(cols, Seq::empty(), all_asks(of), 1),
        there_of(whole, cols, of.fields, may),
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
        have_all(asks_of(g, whole), before, of, f),
        f.cols == beside_cols(cols, Seq::empty(), all_asks(of), 1),
{
    hide(beside_cols);
    hide(have_all);
    hide(rows_in);
    hide(sits_beside);
    hide(is_part);
    let less = there_of(whole, cols, of.fields, may);
    let was = choose|was: Flow| #[trigger]
        less(g, was) && was.cols == cols && rows_in(g, whole, was) && sits_beside(
            asks_of(g, whole),
            cols,
            Seq::empty(),
            all_asks(of),
            ask_columns(all_asks(of)),
            Seen::All,
            was.rows,
            f.rows,
        );
    let before = choose|before: Flow| #[trigger]
        may(g, before) && before.cols == cols && rows_in(g, whole, before) && was == (Flow {
            rows: before.rows.filter(|row: Record| are_there(cols, row, of.fields)),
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
            of.fields,
            part_asks(of),
            mid,
        ),
    ensures
        shares_cols(cols, beside_cols(cols, Seq::empty(), all_asks(of), 1), mid, of),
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
        lemma_after_place(to, of.fields, asks, mid, n);
    }
    assert forall|j: int| 0 <= j < of.fields.len() implies known_of(to, #[trigger] of.fields[j])
        == known_of(cols, of.fields[j]) by {
        assert(of.fields.contains(of.fields[j]));
    }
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
            of.fields,
            part_asks(of),
            mid,
        ),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> shares_fit(asks_of(g, whole), cols, of, f.rows),
        picked_of(
            whole,
            mid,
            of,
            rare,
            groups_of(
                whole,
                beside_cols(cols, Seq::empty(), all_asks(of), 1),
                of.fields,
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
    hide(have_all);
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
    let to = beside_cols(cols, Seq::empty(), all_asks(of), 1);
    let (s, asks) = (asks_of(g, whole), part_asks(of));
    let less = numbered_of(whole, cols, of, may);
    let more = groups_of(whole, to, of.fields, asks, less);
    let (groups, found) = choose|groups: Flow, found: Seq<int>| #[trigger]
        more(g, groups) && groups.cols == mid && #[trigger] picks(
            mid,
            of,
            rare,
            groups.rows,
            found,
            f.rows,
        );
    let beside = choose|beside: Flow| #[trigger]
        less(g, beside) && beside.cols == to && grouped(
            s,
            to,
            beside.rows,
            cells_of(s, to, of.fields),
            of.fields,
            asks,
            plainly(),
            groups,
        ) && super::counted_flow::are_shaped(of.fields, asks, groups.rows)
            && super::counted_flow::are_steady(s, to, of.fields, asks, beside.rows, groups.rows);
    let before = lemma_numbered(whole, cols, of, may, g, beside);
    lemma_mid_cols(cols, of, mid);
    let n = beside.rows.len() as int;
    assert(every_has(s, to, beside.rows, asks[1].of, n)) by {
        reveal(have_all);
    }
    assert(asks[0].name == of.count && asks[1].name == of.percent);
    assert(of.by + of.fields =~= of.fields);
    assert forall|n: Text| #[trigger] place_of(mid, n) == column_of(n) by {
        reveal(shares_cols);
    }
    assert forall|i: int| 0 <= i < groups.rows.len() implies is_counted(
        mid,
        of,
        #[trigger] groups.rows[i],
    ) && at(groups.rows[i], column_of(of.percent)) == Value::Int(n) by {
        let row = groups.rows[i];
        assert(at(row, column_of(asks[0].name)) is Int);
        let k = Seq::new(of.fields.len(), |t: int| at(row, column_of(of.fields[t]))->Str_0);
        assert(super::counted_flow::keyed_so(of.fields, k, row)) by {
            assert forall|t: int| 0 <= t < of.fields.len() implies at(
                row,
                column_of(#[trigger] of.fields[t]),
            ) == Value::Str(k[t]) by {
                assert(at(groups.rows[i], column_of(of.fields[t])) is Str);
            }
        }
        lemma_members_have(s, to, beside.rows, cells_of(s, to, of.fields), k, asks[1].of, n);
        assert(at(row, column_of(asks[1].name)) == Value::Int(n));
    }
    assert(are_shared(of, f.rows, after.rows)) by {
        assert forall|i: int| 0 <= i < f.rows.len() implies is_share_row(
            of,
            f.rows[i],
            #[trigger] after.rows[i],
        ) by {
            assert(f.rows[i] == groups.rows[found[i]]) by {
                reveal(picks);
            }
            assert(0 <= found[i] < groups.rows.len()) by {
                reveal(picks);
            }
            lemma_are_shared(of, f.rows[i], after.rows[i]);
        }
    }
    assert forall|i: int| 0 <= i < before.rows.len() implies reads_bare(
        s,
        cols,
        of.fields,
        #[trigger] before.rows[i],
    ) by {
        assert(is_row(g, whole, before.cols, before.rows[i]));
        lemma_bare(g, whole, cols, of.fields, before.rows[i]);
    }
    assert(shares_fit(s, cols, of, before.rows));
    lemma_shares(s, before, of, rare, beside, groups, found, f.rows, after);
    before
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
            of.fields,
            part_asks(of),
            cols_of(from),
        ),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> shares_fit(asks_of(g, me.whole()), cols, of, f.rows),
        flows(
            me,
            from,
            picked_of(
                me.whole(),
                cols_of(from),
                of,
                rare,
                groups_of(
                    me.whole(),
                    beside_cols(cols, Seq::empty(), all_asks(of), 1),
                    of.fields,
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
    hide(picked_of);
    hide(shares_fit);
    hide(shares_cols);
    hide(is_plain_row);
    let (whole, mid) = (me.whole(), cols_of(from));
    let some = picked_of(
        whole,
        mid,
        of,
        rare,
        groups_of(
            whole,
            beside_cols(cols, Seq::empty(), all_asks(of), 1),
            of.fields,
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
    assert(is_shared(mid, of.percent));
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
    &&& asks_there(was, from, by.test, of.fields)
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
        none,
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
    &&& is_cut_of(by.groups, by.kept, of, rare, by.order)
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
    super::laid::lemma_grouped_layout(cols_of(by.beside), of.fields, part_asks(of), cols_of(to));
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
    super::ranked::lemma_cut_stops(me, by.groups, by.kept, of, rare, by.order);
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
    ensures
        me.whole() == was.whole(),
        grouped_cols(
            beside_cols(cols_of(from), Seq::empty(), all_asks(of), 1),
            of.fields,
            part_asks(of),
            cols_of(by.kept),
        ),
        flows(
            me,
            by.kept,
            picked_of(
                was.whole(),
                cols_of(by.kept),
                of,
                rare,
                groups_of(
                    was.whole(),
                    beside_cols(cols_of(from), Seq::empty(), all_asks(of), 1),
                    of.fields,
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
    hide(super::ranked_flow::is_cut);
    hide(asks_there);
    hide(is_share_of);
    hide(part_asks);
    hide(all_asks);
    hide(place_of);
    reveal(is_made_so);
    let (whole, cols) = (was.whole(), cols_of(from));
    assert(cols.elements == Map::<Text, Text>::empty()) by {
        reveal(cols_of);
    }
    let there = there_of(whole, cols, of.fields, may);
    lemma_there_flow(was, from, by.there, by.test, of.fields, may);
    lemma_let_go(was, by.there, by.open, there);
    lemma_number_flow(was, by.open, by.window, by.beside, of, by.keys, by.terms, there);
    let less = numbered_of(whole, cols, of, may);
    assert(flows(was, by.beside, less));
    lemma_part_few(whole, cols, of, may);
    assert(texts_of(by.counts.by->0@) == of.fields) by {
        reveal(is_parting);
    }
    let to_cols = cols_of(by.beside);
    assert(all_few(was.whole(), to_cols, of.fields, part_asks(of), less));
    let more = groups_of(whole, to_cols, of.fields, part_asks(of), less);
    assert(super::counted_turns::turns_known(by.beside.order, part_asks(of))) by {
        reveal(part_asks);
    }
    lemma_part_no_clock(cols, of);
    assert(flows(me, by.groups, more) && grouped_cols(
        to_cols,
        of.fields,
        part_asks(of),
        cols_of(by.groups),
    ));
    super::flows::lemma_goes_on_same(me, was);
    assert forall|n: Text| #[trigger] place_of(cols_of(by.groups), n) == column_of(n) by {
        lemma_after_place(to_cols, of.fields, part_asks(of), cols_of(by.groups), n);
    }
    assert(of.by.len() == 0) by {
        reveal(is_part);
    }
    lemma_picked_flow(me, by.groups, by.kept, of, rare, by.order, more);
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
    hide(picked_of);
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

/// The counts that `stats` would be asked: how many rows each group has, and how many all are.
#[verus_spec(r =>
    requires
        asks.by@.len() == 0,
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
    proof! { assert(texts_of(by@) =~= texts_of(asks.fields@)); }
    Counts {
        items: vec![many, all],
        by: Some(by),
        over: Vec::new(),
        has_where: false,
    }
}

/// The rows that have every field, each with how many they are.
#[verus_spec(r =>
    requires
        asks.by@.len() == 0,
    ensures
        exists|by: Way| #[trigger] is_numbered(*me, table, r, asks.said(), by),
)]
fn numbered(me: &Lowering, asks: &Asks, table: Table) -> Table {
    proof_decl! { let ghost from = table; }
    let fields = twice(asks.fields.as_slice());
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
        none.as_slice(),
        all.as_slice(),
        at.as_slice(),
        tests.as_slice(),
        Rows::All,
        open,
    );
    proof_decl! {
        let ghost under = mid;
        let ghost (keys, terms) = choose|keys: Seq<Term>, terms: Seq<super::counted_tests::Source>|
            #[trigger] is_beside_node(*me, loose, mid, texts_of(none@), asked_all(all@), texts_of(at@), keys, terms, Seen::All);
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

/// The values with their counts and their shares, where nothing is after `by`.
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
    let kept = cut(asks, top, groups);
    proof_decl! {
        let ghost some = kept;
        let ghost rare = !top;
        let ghost order = choose|order: Seq<Term>| #[trigger] is_cut_of(all, kept, said, rare, order);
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
