//! What a table grouped by a time says of the table before it.
//!
//! What is proved: where a node reads a key that is a time as it is and every other as its texts,
//! its rows in the order of their keys are what Splunk gives of every table that is allowed
//! before it ([`lemma_hours_flow`]), for tables whose times stand as their texts do
//! ([`times_stand`]): whole seconds of as many digits, as all since September 2001 are.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table as Tuples, as_map, is_order};
use opentide_semantics::keys::{as_keys, choices, lacks, product};
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Record, Text, Value, listed, numbers, one, texts};
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

use super::Lowering;
use super::cells::{cell, lemma_column_of, lemma_reads_itself, lemma_shown};
use super::counted_clock::{
    are_steady, are_twin_tables, are_twins, is_clocked, lemma_spelled_table, lemma_stands_spelled,
    spelled, spelled_all, spells, table_spelled,
};
use super::counted_flow::{
    all_few, asks_read, core, core_at, groups_of, is_groups, keys_read, lemma_a_turn,
    lemma_by_known, lemma_field_held, lemma_groups_flowing, lemma_key_gives, lemma_keyed_node,
    lemma_lists, lemma_texts_read, mains, reads_field, reads_texts, run_keys, runs_by, texts_read,
};
use super::counted_rows::{lemma_arranged_bag, lemma_filtered_in};
use super::counted_said::{
    asks_told, clock_column, clocked_cols, columns_of, grouped_cols, has_clock, key_column,
    keyed_groups, lemma_well_flat, rows_at, texts_found, well,
};
use super::counted_table::{key_values, lemma_there, turned_told, upwards};
use super::counted_tests::{Source, lemma_reached_bag, row_reached};
use super::counted_turns::turns_known;
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_row, lemma_asked, may_run, names,
    order_known, ways as ways_run,
};
use super::held::{Whole, is_flat};
use super::meaning::stages::rows::{at as at_name, field_of, shown};
use super::meaning::stages::statistics::{
    Asked, How, asks_honest, cells_of, grouped, groups_layout, has_all, has_keys, honest, members,
    names_of, only_has,
};
use super::meaning::stages::{Flow, Searched, on_row};
use super::meaning::terms::text_of;
use super::meaning::{self, Layout, can_hold, column_of, known_of, place_of};
use super::table::{Kind, Running, Table};
use crate::form::Term;
use crate::form::Value as _;
use crate::made::{says_plan, says_term};
use crate::told::arranged::lemma_order_has;
use crate::told::gives;
use crate::told::plans::{Ground, ground, has_plans, lemma_table_of, table_of};
use crate::told::repeated::{all_single, group_turn, is_group_table, ways};
use crate::told::rows::{is_sorted, stands, within};
use crate::told::unordered::lemma_product_has;

verus! {

// ---- The keys
/// What a key reads of a field: a time as it is, and of any other its texts.
pub(in crate::spl) open spec fn clock_read(kind: Kind, v: Value) -> Value {
    if kind is Time {
        v
    } else {
        texts_read(kind, v)
    }
}

/// What the keys read of a row.
pub(in crate::spl) open spec fn clocks_read(s: Searched, cols: Layout, by: Seq<Text>) -> spec_fn(
    Record,
) -> Seq<Value> {
    |row: Record|
        Seq::new(
            by.len(),
            |k: int| clock_read(known_of(cols, by[k]).kind, field_of(s, cols, row, by[k])),
        )
}

/// Whether a term reads a key so.
pub(in crate::spl) open spec fn reads_key(me: Lowering, from: Table, name: Text, t: Term) -> bool {
    if known_of(cols_of(from), name).kind is Time {
        reads_field(me, from, name, t)
    } else {
        reads_texts(me, from, name, t)
    }
}

/// What a row has of a key.
pub(in crate::spl) open spec fn key_at(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    rows: Seq<Record>,
    a: int,
    i: int,
) -> Value {
    field_of(s, cols, rows[a], by[i])
}

/// Whether the texts of the times of each key stand as the times do. Whole seconds of as many
/// digits do.
pub(in crate::spl) open spec fn times_stand(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    rows: Seq<Record>,
) -> bool {
    forall|a: int, b: int, i: int|
        0 <= a < rows.len() && 0 <= b < rows.len() && 0 <= i < by.len() && known_of(
            cols,
            by[i],
        ).kind is Time ==> stands_as_text(
            #[trigger] key_at(s, cols, by, rows, a, i),
            #[trigger] key_at(s, cols, by, rows, b, i),
        )
}

/// Whether two times stand as their texts do.
pub(in crate::spl) open spec fn stands_as_text(x: Value, y: Value) -> bool {
    x is Time && y is Time ==> numbers(x->Time_0, y->Time_0) == texts(text_of(x)->0, text_of(y)->0)
}

/// Whether a key is a time.
spec fn timed(cols: Layout, by: Seq<Text>) -> spec_fn(int) -> bool {
    |i: int| known_of(cols, by[i]).kind is Time
}

/// Whether a value is a time that a row has of a key.
spec fn of_rows(s: Searched, cols: Layout, by: Seq<Text>, rows: Seq<Record>) -> spec_fn(
    int,
    Value,
) -> bool {
    |i: int, v: Value|
        0 <= i < by.len() && known_of(cols, by[i]).kind is Time && meaning::is_time(v) && exists|
            a: int,
        |
            0 <= a < rows.len() && #[trigger] key_at(s, cols, by, rows, a, i) == v
}

/// These stand as their texts do.
proof fn lemma_steady(s: Searched, cols: Layout, by: Seq<Text>, rows: Seq<Record>)
    requires
        times_stand(s, cols, by, rows),
    ensures
        are_steady(of_rows(s, cols, by, rows)),
{
    hide(field_of);
    let of = of_rows(s, cols, by, rows);
    assert forall|i: int, x: Value, y: Value| #[trigger]
        of(i, x) && #[trigger] of(i, y) && x is Time && y is Time implies numbers(
        x->Time_0,
        y->Time_0,
    ) == texts(text_of(x)->0, text_of(y)->0) by {
        let a = choose|a: int|
            0 <= a < rows.len() && #[trigger] key_at(s, cols, by, rows, a, i) == x;
        let b = choose|b: int|
            0 <= b < rows.len() && #[trigger] key_at(s, cols, by, rows, b, i) == y;
        assert(stands_as_text(key_at(s, cols, by, rows, a, i), key_at(s, cols, by, rows, b, i)));
    }
}

/// One key and its texts.
#[verifier::spinoff_prover]
proof fn lemma_one_key(of: super::table::Column, v: Value)
    requires
        super::pins::is_held(of, v),
    ensures
        ({
            let (a, b) = (clock_read(of.kind, v), texts_read(of.kind, v));
            let all = choices(a, ListKey::Every);
            &&& choices(b, ListKey::Every) == spelled_all(all)
            &&& of.kind is Time ==> a is Missing || meaning::is_time(a) && a == v
            &&& of.kind is Time ==> all == seq![a]
            &&& !(of.kind is Time) ==> forall|j: int|
                0 <= j < all.len() ==> (#[trigger] all[j]) is Missing || all[j] is Str
            &&& !of.list ==> !(one(a) is List)
        }),
{
    hide(text_of);
    lemma_texts_read(of, v);
    let (a, b) = (clock_read(of.kind, v), texts_read(of.kind, v));
    let all = choices(a, ListKey::Every);
    if v is Missing {
        assert(spelled_all(all) =~= choices(b, ListKey::Every));
    } else if of.kind is Time {
        assert(listed(v) =~= seq![v]) by {
            if v is List {
                assert(!(of.kind is Time));
            }
        }
        assert(meaning::is_of(of.kind, listed(v)[0]));
        assert(listed(b)[0] == Value::Str(text_of(listed(v)[0])->0));
        assert(!(b is List));
        assert(spelled_all(all) =~= choices(b, ListKey::Every));
    } else {
        let items = listed(v);
        assert(b is Str || b is List);
        assert forall|j: int| 0 <= j < listed(b).len() implies (#[trigger] listed(b)[j]) is Str by {
            assert(text_of(items[j]) is Some);
        }
        if b is List {
            assert(one(b) == b);
            assert forall|j: int| 0 <= j < all.len() implies (#[trigger] all[j]) is Str by {
                assert(listed(b)[j] is Str);
            }
        }
        assert(spelled_all(all) =~= all) by {
            assert forall|j: int| 0 <= j < all.len() implies #[trigger] spelled(all[j])
                == all[j] by {
                assert(all[j] is Str);
            }
        }
    }
}

/// The keys of a row of the table.
#[verifier::spinoff_prover]
proof fn lemma_clocks_read(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    rows: Seq<Record>,
    a: int,
)
    requires
        0 <= a < rows.len(),
        is_row(g, of, cols, rows[a]),
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        ({
            let s = asks_of(g, of);
            let u = clocks_read(s, cols, by)(rows[a]);
            &&& spells(u, keys_read(s, cols, by)(rows[a]))
            &&& forall|k: int|
                0 <= k < ways(u).len() ==> is_clocked(
                    by.len(),
                    timed(cols, by),
                    of_rows(s, cols, by, rows),
                )(#[trigger] ways(u)[k])
            &&& (forall|k: int| 0 <= k < by.len() ==> !known_of(cols, #[trigger] by[k]).list)
                ==> all_single(u)
        }),
{
    hide(is_row);
    hide(texts_read);
    hide(field_of);
    hide(known_of);
    hide(super::pins::is_held);
    let s = asks_of(g, of);
    let row = rows[a];
    let u = clocks_read(s, cols, by)(row);
    let t = keys_read(s, cols, by)(row);
    assert forall|i: int| 0 <= i < by.len() implies {
        let known = known_of(cols, by[i]);
        let all = choices(#[trigger] u[i], ListKey::Every);
        &&& choices(t[i], ListKey::Every) == spelled_all(all)
        &&& known.kind is Time ==> all == seq![u[i]] && (u[i] is Missing || of_rows(
            s,
            cols,
            by,
            rows,
        )(i, u[i]))
        &&& !(known.kind is Time) ==> forall|j: int|
            0 <= j < all.len() ==> (#[trigger] all[j]) is Missing || all[j] is Str
        &&& !known.list ==> !(one(u[i]) is List)
    } by {
        lemma_field_held(g, of, cols, row, by[i]);
        lemma_one_key(known_of(cols, by[i]), field_of(s, cols, row, by[i]));
        assert(key_at(s, cols, by, rows, a, i) == field_of(s, cols, row, by[i]));
    }
    let columns = u.map_values(|v: Value| choices(v, ListKey::Every));
    let all = product(columns);
    assert forall|k: int| 0 <= k < ways(u).len() implies is_clocked(
        by.len(),
        timed(cols, by),
        of_rows(s, cols, by, rows),
    )(#[trigger] ways(u)[k]) by {
        let w = ways(u)[k];
        lemma_filtered_in(all, |k: Seq<Value>| !lacks(k), k);
        lemma_product_has(columns, w);
        assert forall|i: int| 0 <= i < w.len() implies if timed(cols, by)(i) {
            (#[trigger] w[i]) is Time && of_rows(s, cols, by, rows)(i, w[i])
        } else {
            w[i] is Str
        } by {
            assert(columns[i].contains(w[i]));
            assert(columns[i] == choices(u[i], ListKey::Every));
            assert(!(w[i] is Missing));
        }
    }
    if forall|k: int| 0 <= k < by.len() ==> !known_of(cols, #[trigger] by[k]).list {
        assert forall|k: int| 0 <= k < u.len() implies !(one(#[trigger] u[k]) is List) by {
            assert(!known_of(cols, by[k]).list);
        }
    }
}

/// The keys of the node on a row.
#[verifier::spinoff_prover]
proof fn lemma_clock_gives(
    me: Lowering,
    from: Table,
    w: World,
    here: Scope,
    by: Seq<Text>,
    k: int,
    t: Term,
    x: means::Term,
)
    requires
        has_plans(w, names(me)),
        is_row(ground(w), me.whole(), cols_of(from), here.row),
        me.elements() == Map::<Text, Text>::empty(),
        0 <= k < by.len(),
        reads_key(me, from, by[k], t),
        says_term(t.formal(), x),
    ensures
        gives(
            w,
            x,
            here,
            clocks_read(asks_of(ground(w), me.whole()), cols_of(from), by)(here.row)[k],
        ),
{
    hide(is_row);
    hide(texts_read);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    if known_of(cols, by[k]).kind is Time {
        let on = on_row(asks_of(g, of), cols, here.row);
        lemma_asked(me, from, w, here);
        assert(me.fits(from, on, w, here));
        assert(crate::told::worth(w, t, here, meaning::field(on, by[k])));
    } else {
        lemma_key_gives(me, from, w, here, by, k, t, x);
    }
}

// ---- The table after
/// What is known of the columns where the key is its text.
spec fn text_layout(cols: Layout, by: Seq<Text>, after: Layout) -> Layout {
    Layout {
        known: Map::new(
            after.known.dom(),
            |n: Text|
                if by.contains(n) {
                    key_column(known_of(cols, n))
                } else {
                    after.known[n]
                },
        ),
        ..after
    }
}

/// It is that of groups by texts.
proof fn lemma_text_layout(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, after: Layout)
    requires
        keyed_groups(cols, by, asks),
        clocked_cols(cols, by, asks, after),
    ensures
        grouped_cols(cols, by, asks, text_layout(cols, by, after)),
{
    let to = text_layout(cols, by, after);
    assert(to.known.dom() =~= after.known.dom());
    assert forall|i: int| 0 <= i < by.len() implies to.known[#[trigger] by[i]] == key_column(
        known_of(cols, by[i]),
    ) by {
        assert(by.to_set().contains(by[i]));
    }
    assert forall|j: int| 0 <= j < asks.len() implies to.known[(#[trigger] asks[j]).name]
        == super::counted_said::ask_column(cols, asks[j]) by {
        assert(names_of(asks)[j] == asks[j].name);
        assert(names_of(asks).to_set().contains(asks[j].name));
    }
}

/// What a field of two twins is.
proof fn lemma_twin_cells(by: Seq<Text>, row: Record, other: Record, n: Text)
    requires
        are_twins(columns_of(by), row, other),
    ensures
        by.contains(n) ==> at_name(other, column_of(n)) == spelled(at_name(row, column_of(n))) && (
        at_name(row, column_of(n)) is Str || at_name(row, column_of(n)) is Time) && at_name(
            row,
            column_of(n),
        ) == cell(row, column_of(n)),
        !by.contains(n) ==> at_name(other, column_of(n)) == at_name(row, column_of(n)),
{
    let c = column_of(n);
    lemma_reads_itself(row, c);
    lemma_reads_itself(other, c);
    if by.contains(n) {
        let i = choose|i: int| 0 <= i < by.len() && by[i] == n;
        assert(columns_of(by)[i] == c);
    } else {
        assert(!columns_of(by).contains(c)) by {
            if columns_of(by).contains(c) {
                let i = choose|i: int| 0 <= i < by.len() && columns_of(by)[i] == c;
                lemma_column_of(by[i], n);
            }
        }
    }
}

/// A name of the map is one of the record.
proof fn lemma_in_record(r: Record, n: Text) -> (i: int)
    requires
        as_map(r).contains_key(n),
    ensures
        0 <= i < r.len(),
        r[i].0 == n,
    decreases r.len(),
{
    if r.last().0 == n {
        r.len() - 1
    } else {
        let i = lemma_in_record(r.drop_last(), n);
        assert(r.drop_last()[i] == r[i]);
        i
    }
}

/// A time has a text.
proof fn lemma_time_text(v: Value)
    requires
        meaning::is_time(v),
    ensures
        text_of(v) is Some,
        text_of(spelled(v)) == text_of(v),
{
    super::compared::lemma_has_seconds(v);
    let u = meaning::plain(v);
    assert(u is Real);
    assert(one(u) == u);
}

/// Whether the keys of a row are texts, and times where the key is one.
spec fn keyed_row(cols: Layout, by: Seq<Text>, row: Record) -> bool {
    forall|i: int|
        0 <= i < by.len() ==> if known_of(cols, #[trigger] by[i]).kind is Time {
            meaning::is_time(cell(row, column_of(by[i])))
        } else {
            cell(row, column_of(by[i])) is Str
        }
}

/// A row with the times is one that an expression may be asked of.
#[verifier::spinoff_prover]
proof fn lemma_clock_row(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    row: Record,
    other: Record,
)
    requires
        keyed_groups(cols, by, asks),
        cols.elements == Map::<Text, Text>::empty(),
        clocked_cols(cols, by, asks, after),
        are_twins(columns_of(by), row, other),
        keyed_row(cols, by, row),
        is_row(g, of, text_layout(cols, by, after), other),
    ensures
        is_row(g, of, after, row),
{
    let to = text_layout(cols, by, after);
    let (on, was) = (on_row(asks_of(g, of), after, row), on_row(asks_of(g, of), to, other));
    let text = super::table::Column { kind: Kind::Text, list: true, evaluated: false };
    assert forall|name: Text| true implies ({
        let v = #[trigger] meaning::read(on, column_of(name));
        let u = meaning::read(was, column_of(name));
        &&& after.known.contains_key(name) ==> can_hold(after.known[name], v)
        &&& !after.known.contains_key(name) ==> v == u
        &&& v is Missing <==> u is Missing
        &&& super::expression::as_splunk_holds(v)
    }) by {
        let c = column_of(name);
        lemma_twin_cells(by, row, other, name);
        lemma_reads_itself(row, c);
        lemma_reads_itself(other, c);
        assert(super::expression::as_splunk_holds(meaning::field(was, name)));
        assert(meaning::field(was, name) == meaning::read(was, c));
        if by.contains(name) {
            let i = choose|i: int| 0 <= i < by.len() && by[i] == name;
            assert(after.known[by[i]] == clock_column(known_of(cols, by[i])));
            assert(by.to_set().contains(name));
            let v = cell(row, c);
            assert(listed(v) =~= seq![v]);
        } else if after.known.contains_key(name) {
            assert(to.known.contains_key(name));
            assert(to.known[name] == after.known[name]);
        } else {
            assert(!to.known.contains_key(name));
        }
    }
    assert forall|at: Text| is_flat(#[trigger] meaning::read(on, at)) by {
        lemma_reads_itself(row, at);
    }
    assert(super::held::laid_out(on)) by {
        assert forall|name: Text| !after.known.contains_key(name) implies can_hold(
            text,
            #[trigger] meaning::read(on, column_of(name)),
        ) by {
            assert(!to.known.contains_key(name));
            assert(can_hold(text, meaning::read(was, column_of(name))));
        }
        assert forall|name: Text| !#[trigger] meaning::may_have(after, name) implies meaning::read(
            on,
            column_of(name),
        ) is Missing by {
            assert(!meaning::may_have(to, name));
        }
    }
    assert(super::expression::fields_as_splunk(on)) by {
        assert forall|name: Seq<char>|
            super::expression::as_splunk_holds(#[trigger] meaning::field(on, name)) by {
            assert(meaning::field(on, name) == meaning::read(on, column_of(name)));
        }
    }
}

/// A row has no other field than its twin.
#[verifier::spinoff_prover]
proof fn lemma_twin_only(
    by: Seq<Text>,
    a: Layout,
    b: Layout,
    row: Record,
    other: Record,
    all: Seq<Text>,
)
    requires
        are_twins(columns_of(by), row, other),
        only_has(a, other, all),
        forall|n: Text| #[trigger] place_of(a, n) == column_of(n) && place_of(b, n) == column_of(n),
    ensures
        only_has(b, row, all),
{
    lemma_shown(row);
    lemma_shown(other);
    let (x, y) = (shown(row), shown(other));
    assert forall|i: int| 0 <= i < x.len() implies exists|j: int|
        0 <= j < all.len() && (#[trigger] x[i]).0 == place_of(b, #[trigger] all[j]) by {
        let n = x[i].0;
        lemma_there(x, i);
        assert(as_map(x).contains_key(n));
        assert(!(cell(other, n) is Missing)) by {
            if columns_of(by).contains(n) {
                let k = choose|k: int| 0 <= k < columns_of(by).len() && columns_of(by)[k] == n;
                assert(cell(other, columns_of(by)[k]) == spelled(cell(row, columns_of(by)[k])));
            }
        }
        assert(as_map(y).contains_key(n));
        let k = lemma_in_record(y, n);
        let j = choose|j: int|
            0 <= j < all.len() && (#[trigger] y[k]).0 == place_of(a, #[trigger] all[j]);
        assert(place_of(a, all[j]) == column_of(all[j]));
        assert(x[i].0 == place_of(b, all[j]));
    }
}

/// Whether some rows are each the twin of another's.
spec fn twins_all(cols: Layout, by: Seq<Text>, rows: Seq<Record>, others: Seq<Record>) -> bool {
    &&& rows.len() == others.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> are_twins(columns_of(by), #[trigger] rows[i], others[i])
            && keyed_row(cols, by, rows[i])
}

/// What is known of the columns is so of the rows with the times.
#[verifier::spinoff_prover]
proof fn lemma_clock_layout(cols: Layout, by: Seq<Text>, asks: Seq<Asked>, after: Flow, was: Flow)
    requires
        keyed_groups(cols, by, asks),
        cols.elements == Map::<Text, Text>::empty(),
        clocked_cols(cols, by, asks, after.cols),
        was.cols == text_layout(cols, by, after.cols),
        twins_all(cols, by, after.rows, was.rows),
        groups_layout(cols, by, names_of(asks), was),
        asks_honest(cols, asks, was),
    ensures
        groups_layout(cols, by, names_of(asks), after),
        asks_honest(cols, asks, after),
{
    hide(are_twins);
    let (to, from) = (after.cols, was.cols);
    assert(from.known.dom() =~= to.known.dom());
    assert forall|i: int| 0 <= i < by.len() implies honest(
        known_of(to, #[trigger] by[i]),
        known_of(cols, by[i]).kind is Str,
        known_of(cols, by[i]).evaluated,
        after.rows,
        place_of(to, by[i]),
    ) && !known_of(to, by[i]).list by {
        let n = by[i];
        assert(by.to_set().contains(n));
        assert(to.known.contains_key(n));
        assert(known_of(to, n) == clock_column(known_of(cols, n)));
        assert(place_of(to, n) == column_of(n));
        assert forall|k: int| 0 <= k < after.rows.len() implies can_hold(
            known_of(to, n),
            at_name(#[trigger] after.rows[k], column_of(n)),
        ) by {
            lemma_twin_cells(by, after.rows[k], was.rows[k], n);
            let v = cell(after.rows[k], column_of(by[i]));
            assert(listed(v) =~= seq![v]);
        }
    }
    assert forall|j: int| 0 <= j < asks.len() implies honest(
        known_of(to, (#[trigger] asks[j]).name),
        super::meaning::stages::statistics::copies_made_text(cols, asks[j]),
        false,
        after.rows,
        place_of(to, asks[j].name),
    ) by {
        let n = asks[j].name;
        assert(names_of(asks)[j] == n);
        assert(names_of(asks).to_set().contains(n));
        assert(to.known.contains_key(n) && from.known.contains_key(n));
        assert(!by.contains(n));
        assert(known_of(to, n) == known_of(from, n));
        assert(place_of(to, n) == column_of(n) && place_of(from, n) == column_of(n));
        assert forall|k: int| 0 <= k < after.rows.len() implies can_hold(
            known_of(to, n),
            at_name(#[trigger] after.rows[k], column_of(n)),
        ) by {
            lemma_twin_cells(by, after.rows[k], was.rows[k], n);
            assert(can_hold(known_of(from, n), at_name(was.rows[k], place_of(from, n))));
        }
    }
}

/// Splunk's groups, each key as its text, are its groups with the times.
#[verifier::spinoff_prover]
proof fn lemma_clock_grouped(
    s: Searched,
    cols: Layout,
    before: Seq<Record>,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Flow,
    was: Flow,
)
    requires
        by.len() > 0,
        keyed_groups(cols, by, asks),
        cols.elements == Map::<Text, Text>::empty(),
        clocked_cols(cols, by, asks, after.cols),
        was.cols == text_layout(cols, by, after.cols),
        twins_all(cols, by, after.rows, was.rows),
        grouped(
            s,
            cols,
            before,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            was,
        ),
    ensures
        grouped(
            s,
            cols,
            before,
            cells_of(s, cols, by),
            by,
            asks,
            How { all: false, once: false, chart: false },
            after,
        ),
{
    hide(are_twins);
    hide(members);
    hide(only_has);
    hide(groups_layout);
    hide(asks_honest);
    hide(super::meaning::stages::statistics::gives);
    hide(super::meaning::stages::statistics::all_groups);
    hide(text_of);
    lemma_clock_layout(cols, by, asks, after, was);
    let cells = cells_of(s, cols, by);
    let all = by + names_of(asks);
    let n = by.len();
    assert forall|n: Text| #[trigger]
        place_of(was.cols, n) == column_of(n) && place_of(after.cols, n) == column_of(n) by {}
    assert forall|i: int| 0 <= i < after.rows.len() implies only_has(
        after.cols,
        #[trigger] after.rows[i],
        all,
    ) by {
        assert(only_has(was.cols, was.rows[i], all));
        lemma_twin_only(by, was.cols, after.cols, after.rows[i], was.rows[i], all);
    }
    let ks = choose|ks: Seq<Seq<Text>>| #[trigger]
        super::meaning::stages::statistics::all_groups(before, cells, n, false, ks) && ks.len()
            == was.rows.len() && (forall|i: int, j: int|
            0 <= i < j < ks.len() ==> !(super::meaning::stages::statistics::groups_order(
                #[trigger] ks[i],
                #[trigger] ks[j],
                false,
            ) is After)) && forall|i: int|
            0 <= i < ks.len() ==> {
                &&& has_keys(was.cols, by, #[trigger] ks[i], was.rows[i])
                &&& has_all(
                    s,
                    cols,
                    members(before, cells, ks[i], false),
                    false,
                    asks,
                    was.cols,
                    was.rows[i],
                )
            };
    assert forall|i: int| 0 <= i < ks.len() implies {
        &&& has_keys(after.cols, by, #[trigger] ks[i], after.rows[i])
        &&& has_all(
            s,
            cols,
            members(before, cells, ks[i], false),
            false,
            asks,
            after.cols,
            after.rows[i],
        )
    } by {
        let (row, other) = (after.rows[i], was.rows[i]);
        assert(has_keys(was.cols, by, ks[i], other));
        assert(keyed_row(cols, by, row));
        assert forall|k: int| 0 <= k < by.len() implies text_of(
            at_name(row, place_of(after.cols, #[trigger] by[k])),
        ) == Some(ks[i][k]) by {
            lemma_twin_cells(by, row, other, by[k]);
            assert(text_of(at_name(other, place_of(was.cols, by[k]))) == Some(ks[i][k]));
            if known_of(cols, by[k]).kind is Time {
                lemma_time_text(cell(row, column_of(by[k])));
            }
        }
        assert forall|j: int| 0 <= j < asks.len() implies super::meaning::stages::statistics::gives(
            s,
            cols,
            members(before, cells, ks[i], false),
            false,
            #[trigger] asks[j],
            at_name(row, place_of(after.cols, asks[j].name)),
        ) by {
            lemma_twin_cells(by, row, other, asks[j].name);
            assert(at_name(other, place_of(was.cols, asks[j].name)) == at_name(
                row,
                place_of(after.cols, asks[j].name),
            ));
        }
    }
}

// ---- The flow
/// What the table after is: for one that is allowed before it, Splunk's groups of it.
pub(in crate::spl) open spec fn hours_of(
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, after: Flow|
        exists|before: Flow| #[trigger]
            may(g, before) && before.cols == cols && grouped(
                asks_of(g, of),
                cols,
                before.rows,
                cells_of(asks_of(g, of), cols, by),
                by,
                asks,
                How { all: false, once: false, chart: false },
                after,
            )
}

/// Whether the times of each table that is allowed stand as their texts do.
pub(in crate::spl) open spec fn all_stand(
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == cols ==> times_stand(asks_of(g, of), cols, by, f.rows)
}

/// Whether some rows are those of two tables, the same in number.
#[verifier::spinoff_prover]
proof fn lemma_twins_all(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    rows: Seq<Record>,
    out: Tuples,
    other: Tuples,
)
    requires
        are_twin_tables(
            columns_of(by),
            is_clocked(by.len(), timed(cols, by), of_rows(s, cols, by, rows)),
            out,
            other,
        ),
    ensures
        forall|i: int|
            0 <= i < out.len() ==> {
                let k = key_values(by)((#[trigger] out[i]).row);
                &&& keyed_row(cols, by, out[i].row)
                &&& key_values(by)(other[i].row) == spelled_all(k)
                &&& is_clocked(by.len(), timed(cols, by), of_rows(s, cols, by, rows))(k)
            },
{
    hide(field_of);
    hide(known_of);
    let names = columns_of(by);
    let fine = is_clocked(by.len(), timed(cols, by), of_rows(s, cols, by, rows));
    assert forall|i: int| 0 <= i < out.len() implies {
        let k = key_values(by)((#[trigger] out[i]).row);
        &&& keyed_row(cols, by, out[i].row)
        &&& key_values(by)(other[i].row) == spelled_all(k)
        &&& fine(k)
    } by {
        let (row, twin) = (out[i].row, other[i].row);
        let held = Seq::new(names.len(), |k: int| cell(row, names[k]));
        let k = key_values(by)(row);
        assert(fine(held));
        assert(are_twins(names, row, twin));
        assert forall|c: int| 0 <= c < by.len() implies #[trigger] k[c] == held[c] && key_values(
            by,
        )(twin)[c] == spelled(held[c]) && (if known_of(cols, by[c]).kind is Time {
            meaning::is_time(held[c])
        } else {
            held[c] is Str
        }) by {
            assert(by.contains(by[c]));
            lemma_twin_cells(by, row, twin, by[c]);
            assert(names[c] == column_of(by[c]));
            assert(timed(cols, by)(c) == known_of(cols, by[c]).kind is Time);
            assert(held[c] == held[c]);
        }
        assert(k =~= held);
        assert(key_values(by)(twin) =~= spelled_all(k));
        assert forall|c: int| 0 <= c < by.len() implies if known_of(
            cols,
            #[trigger] by[c],
        ).kind is Time {
            meaning::is_time(cell(row, column_of(by[c])))
        } else {
            cell(row, column_of(by[c])) is Str
        } by {
            assert(k[c] == held[c]);
            assert(names[c] == column_of(by[c]));
        }
    }
}

/// The rows with the times are such a table's in every order that its keys allow.
#[verifier::spinoff_prover]
proof fn lemma_hours_flowing(
    g: Ground,
    of: Whole,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    after: Layout,
    order: Running,
    new: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Seq<Record>,
    out: Tuples,
    other: Tuples,
)
    requires
        by.len() > 0,
        keyed_groups(cols, by, asks),
        cols.elements == Map::<Text, Text>::empty(),
        clocked_cols(cols, by, asks, after),
        runs_by(order, by),
        forall|g: Ground, row: Record| #[trigger] new(g, row) == key_values(by)(row),
        are_steady(of_rows(asks_of(g, of), cols, by, rows)),
        are_twin_tables(
            columns_of(by),
            is_clocked(by.len(), timed(cols, by), of_rows(asks_of(g, of), cols, by, rows)),
            out,
            other,
        ),
        flowing(
            g,
            of,
            text_layout(cols, by, after),
            order,
            new,
            groups_of(of, cols, by, asks, may),
            other,
        ),
    ensures
        flowing(g, of, after, order, new, hours_of(of, cols, by, asks, may), out),
{
    hide(is_row);
    hide(keyed_groups);
    hide(clocked_cols);
    hide(grouped);
    hide(are_twins);
    hide(keyed_row);
    hide(is_clocked);
    hide(are_steady);
    hide(text_layout);
    hide(key_values);
    hide(super::counted_flow::are_shaped);
    let s = asks_of(g, of);
    let (time, seen) = (timed(cols, by), of_rows(s, cols, by, rows));
    let to = text_layout(cols, by, after);
    lemma_twins_all(s, cols, by, rows, out, other);
    assert forall|i: int| 0 <= i < out.len() implies is_row(
        g,
        of,
        after,
        (#[trigger] out[i]).row,
    ) by {
        assert(is_row(g, of, to, other[i].row));
        lemma_clock_row(g, of, cols, by, asks, after, out[i].row, other[i].row);
    }
    let keys = run_keys(order);
    assert(ways_run(keys) =~= upwards(by.len()));
    let read = |row: Record| new(g, row);
    assert forall|found: Seq<int>| #[trigger] may_run(g, order, new, out, found) implies hours_of(
        of,
        cols,
        by,
        asks,
        may,
    )(g, flow_in(after, out, found)) by {
        let ups = upwards(by.len());
        assert(is_sorted(out, found, ups, read));
        assert(is_sorted(other, found, ups, read)) by {
            assert forall|i: int, j: int|
                #![trigger found[i], found[j]]
                0 <= i < j < found.len() implies !(stands(
                ups,
                as_keys(read(other[found[i]].row)),
                as_keys(read(other[found[j]].row)),
                ups.len(),
            ) is After) by {
                let (a, b) = (out[found[i]], out[found[j]]);
                lemma_stands_spelled(
                    by.len(),
                    time,
                    seen,
                    key_values(by)(a.row),
                    key_values(by)(b.row),
                    by.len(),
                );
                assert(!(stands(
                    ups,
                    as_keys(read(a.row)),
                    as_keys(read(b.row)),
                    ups.len(),
                ) is After));
            }
        }
        assert(may_run(g, order, new, other, found));
        let (f, was) = (flow_in(after, out, found), flow_in(to, other, found));
        assert(groups_of(of, cols, by, asks, may)(g, was));
        let before = choose|before: Flow| #[trigger]
            may(g, before) && before.cols == cols && grouped(
                s,
                cols,
                before.rows,
                cells_of(s, cols, by),
                by,
                asks,
                How { all: false, once: false, chart: false },
                was,
            );
        assert(twins_all(cols, by, f.rows, was.rows)) by {
            assert forall|i: int| 0 <= i < f.rows.len() implies are_twins(
                columns_of(by),
                #[trigger] f.rows[i],
                was.rows[i],
            ) && keyed_row(cols, by, f.rows[i]) by {
                assert(f.rows[i] == out[found[i]].row);
                assert(was.rows[i] == other[found[i]].row);
            }
        }
        lemma_clock_grouped(s, cols, before.rows, by, asks, f, was);
    }
}

/// What the aggregates say is no list in a list, and their names are their own.
#[verifier::spinoff_prover]
proof fn lemma_said_flat(
    s: Searched,
    cols: Layout,
    by: Seq<Text>,
    asks: Seq<Asked>,
    aggs: Seq<means::Aggregate>,
    found: Seq<int>,
)
    requires
        keyed_groups(cols, by, asks),
        aggs.len() == asks.len(),
        forall|j: int| 0 <= j < asks.len() ==> (#[trigger] aggs[j]).name == column_of(asks[j].name),
    ensures
        columns_of(by).no_duplicates(),
        forall|i: int, j: int|
            0 <= i < j < aggs.len() ==> (#[trigger] aggs[i]).name != (#[trigger] aggs[j]).name,
        forall|j: int| 0 <= j < aggs.len() ==> !columns_of(by).contains((#[trigger] aggs[j]).name),
        forall|j: int, table: Tuples, members: Seq<int>, v: Value|
            0 <= j < aggs.len() && #[trigger] turned_told(s, cols, asks, found)(
                j,
                table,
                members,
                v,
            ) ==> is_flat(one(v)),
{
    hide(well);
    let names = columns_of(by);
    assert forall|i: int, j: int|
        0 <= i < names.len() && 0 <= j < names.len() && i != j implies names[i] != names[j] by {
        lemma_column_of(by[i], by[j]);
    }
    assert forall|i: int, j: int| 0 <= i < j < aggs.len() implies (#[trigger] aggs[i]).name != (
    #[trigger] aggs[j]).name by {
        lemma_column_of(asks[i].name, asks[j].name);
        assert(names_of(asks)[i] == asks[i].name && names_of(asks)[j] == asks[j].name);
    }
    assert forall|j: int| 0 <= j < aggs.len() implies !names.contains(
        (#[trigger] aggs[j]).name,
    ) by {
        if names.contains(aggs[j].name) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == aggs[j].name;
            lemma_column_of(by[i], asks[j].name);
            assert(by.contains(asks[j].name));
        }
    }
    assert forall|j: int, table: Tuples, members: Seq<int>, v: Value|
        0 <= j < aggs.len() && #[trigger] turned_told(s, cols, asks, found)(
            j,
            table,
            members,
            v,
        ) implies is_flat(one(v)) by {
        assert(asks_told(s, cols, asks)(j, table, members, v));
        let most = texts_found(s, cols, rows_at(table, members), asks[j].of).len();
        assert(well(cols, asks[j], v, most));
        lemma_well_flat(cols, asks[j], v, most);
    }
}

/// The times of a table stand so in whatever order its rows are.
proof fn lemma_stand_bag(s: Searched, cols: Layout, by: Seq<Text>, rows: Tuples, found: Seq<int>)
    requires
        is_order(found, rows.len()),
        times_stand(s, cols, by, flow_in(cols, rows, found).rows),
    ensures
        times_stand(s, cols, by, super::counted_rows::rows_in_turn(rows)),
{
    hide(field_of);
    hide(known_of);
    hide(stands_as_text);
    let (a, b) = (flow_in(cols, rows, found).rows, super::counted_rows::rows_in_turn(rows));
    assert forall|x: int, y: int, i: int|
        0 <= x < b.len() && 0 <= y < b.len() && 0 <= i < by.len() && known_of(
            cols,
            by[i],
        ).kind is Time implies stands_as_text(
        #[trigger] key_at(s, cols, by, b, x, i),
        #[trigger] key_at(s, cols, by, b, y, i),
    ) by {
        lemma_order_has(found, rows.len(), x);
        lemma_order_has(found, rows.len(), y);
        let p = choose|p: int| 0 <= p < found.len() && found[p] == x;
        let q = choose|q: int| 0 <= q < found.len() && found[q] == y;
        assert(a[p] == b[x] && a[q] == b[y]);
        assert(key_at(s, cols, by, a, p, i) == key_at(s, cols, by, b, x, i));
        assert(key_at(s, cols, by, a, q, i) == key_at(s, cols, by, b, y, i));
    }
}

/// What the node gives in one run: its groups by the times.
#[verifier::spinoff_prover]
proof fn lemma_hours_node(
    me: Lowering,
    from: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Tuples,
    order: spec_fn(Ground, Record) -> Seq<Value>,
    found: Seq<int>,
)
    requires
        by.len() > 0,
        turns_known(from.order, asks),
        order_known(names(me), from.order, order),
        from.order matches Running::By(keys) ==> super::counted_turns::in_turn(
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            opentide_semantics::env::picked(w.env, group_turn(core_at(p, at)), rows.len()),
            found,
        ) && super::counted_lists::lists_so(
            asks_of(ground(w), me.whole()),
            cols_of(from),
            asks,
            rows,
            ways_run(keys@),
            |row: Record| order(ground(w), row),
            found,
        ),
        has_plans(w, names(me)),
        me.elements() == Map::<Text, Text>::empty(),
        cols_of(from).elements == Map::<Text, Text>::empty(),
        keyed_groups(cols_of(from), by, asks),
        keys.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> reads_key(me, from, #[trigger] by[k], keys[k]),
        asks_read(me, from, asks, terms),
        is_groups(from, by, asks, keys, terms, p),
        gives_table(w, *core(p)->Group_input, core_at(p, at).part(0)) == Ok::<
            Tuples,
            opentide_semantics::env::Stop,
        >(rows),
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
            let all = super::counted_rows::rows_in_turn(rows);
            gives_table(w, p, at) matches Ok(out) && is_group_table(
                rows,
                core(p)->Group_names,
                mains(p, asks),
                clocks_read(s, cols_of(from), by),
                turned_told(s, cols_of(from), asks, found),
                by.len() == 0,
                is_clocked(by.len(), timed(cols_of(from), by), of_rows(s, cols_of(from), by, all)),
                out,
            )
        }),
{
    hide(is_row);
    hide(keyed_groups);
    hide(asks_read);
    hide(turned_told);
    hide(is_groups);
    hide(row_reached);
    hide(is_group_table);
    hide(ways);
    hide(all_single);
    hide(is_clocked);
    hide(turns_known);
    hide(reads_key);
    hide(cols_of);
    let (g, of, cols) = (ground(w), me.whole(), cols_of(from));
    let s = asks_of(g, of);
    let all = super::counted_rows::rows_in_turn(rows);
    let good = |row: Record|
        is_row(g, of, cols, row) && row_reached(s, cols, asks, row) && all.contains(row);
    let values = clocks_read(s, cols, by);
    let fine = is_clocked(by.len(), timed(cols, by), of_rows(s, cols, by, all));
    assert forall|here: Scope, k: int, x: means::Term|
        within(here, at) && good(here.row) && 0 <= k < by.len() && #[trigger] says_term(
            keys[k].formal(),
            x,
        ) implies #[trigger] gives(w, x, here, values(here.row)[k]) by {
        assert(reads_key(me, from, by[k], keys[k]));
        lemma_clock_gives(me, from, w, here, by, k, keys[k], x);
    }
    assert forall|row: Record| #[trigger] good(row) implies (forall|k: int|
        0 <= k < ways(values(row)).len() ==> fine(#[trigger] ways(values(row))[k])) && ((forall|
        k: int,
    |
        0 <= k < by.len() ==> !known_of(cols, #[trigger] by[k]).list) ==> all_single(
        values(row),
    )) by {
        let a = choose|a: int| 0 <= a < all.len() && all[a] == row;
        lemma_clocks_read(g, of, cols, by, all, a);
    }
    assert forall|k: Seq<Value>| #[trigger] fine(k) implies k.len() == by.len() && (forall|i: int|
        0 <= i < k.len() ==> is_flat(one(#[trigger] k[i]))) by {
        reveal(is_clocked);
    }
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        assert(all[i] == rows[i].row);
    }
    lemma_keyed_node(
        me,
        from,
        by,
        asks,
        keys,
        terms,
        w,
        p,
        at,
        rows,
        order,
        found,
        values,
        good,
        fine,
    );
}

/// A table that is grouped so says what Splunk gives of each table before it.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(in crate::spl) proof fn lemma_hours_flow(
    me: Lowering,
    from: Table,
    to: Table,
    by: Seq<Text>,
    asks: Seq<Asked>,
    keys: Seq<Term>,
    terms: Seq<Source>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        by.len() > 0,
        flows(me, from, may),
        turns_known(from.order, asks),
        keyed_groups(cols_of(from), by, asks),
        clocked_cols(cols_of(from), by, asks, cols_of(to)),
        all_few(me.whole(), cols_of(from), by, asks, may),
        all_stand(me.whole(), cols_of(from), by, may),
        runs_by(to.order, by),
        keys.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> reads_key(me, from, #[trigger] by[k], keys[k]),
        asks_read(me, from, asks, terms),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_groups(from, by, asks, keys, terms, p),
    ensures
        flows(me, to, hours_of(me.whole(), cols_of(from), by, asks, may)),
{
    hide(is_row);
    hide(keyed_groups);
    hide(clocked_cols);
    hide(grouped_cols);
    hide(grouped);
    hide(asks_read);
    hide(super::counted_flow::is_ask);
    hide(order_known);
    hide(cols_of);
    hide(turned_told);
    hide(turns_known);
    hide(reads_key);
    hide(text_layout);
    hide(is_clocked);
    hide(are_steady);
    hide(times_stand);
    hide(is_group_table);
    hide(groups_of);
    hide(hours_of);
    hide(spells);
    hide(ways);
    hide(super::counted_table::few_texts);
    hide(super::counted_table::all_ready);
    reveal(flows);
    let (of, cols, all, after) = (me.whole(), cols_of(from), names(me), cols_of(to));
    let more = hours_of(of, cols, by, asks, may);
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
    let new = |g: Ground, row: Record| key_values(by)(row);
    lemma_by_known(all, to.order, by, new);
    lemma_text_layout(cols, by, asks, after);
    let next = as_told(of, after, to.order, new, more);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            let s = asks_of(g, of);
            assert(is_groups(from, by, asks, keys, terms, p));
            let input = *core(p)->Group_input;
            let there = core_at(p, at);
            lemma_table_of(w, from.plan.formal(), input, there.part(0), all, told);
            let rows = gives_table(w, input, there.part(0))->Ok_0;
            assert(flowing(g, of, cols, from.order, values, may, rows));
            let found = lemma_a_turn(w, group_turn(there), of, cols, from.order, values, may, rows);
            lemma_arranged_bag(rows, found);
            lemma_reached_bag(s, cols, asks, flow_in(cols, rows, found).rows, rows);
            lemma_lists(g, of, cols, from.order, by, asks, values, may, rows, found);
            lemma_stand_bag(s, cols, by, rows, found);
            let held = super::counted_rows::rows_in_turn(rows);
            lemma_steady(s, cols, by, held);
            lemma_hours_node(me, from, by, asks, keys, terms, w, p, at, rows, values, found);
            let out = gives_table(w, p, at)->Ok_0;
            assert forall|j: int| 0 <= j < asks.len() implies (#[trigger] mains(p, asks)[j]).name
                == column_of(asks[j].name) by {
                assert(mains(p, asks)[j] == core(p)->Group_aggs[j]);
                assert(super::counted_flow::is_ask(
                    cols,
                    asks[j],
                    column_of(asks[j].name),
                    terms[j],
                    core(p)->Group_aggs[j],
                ));
                reveal(super::counted_flow::is_ask);
            }
            lemma_said_flat(s, cols, by, asks, mains(p, asks), found);
            let (time, seen) = (timed(cols, by), of_rows(s, cols, by, held));
            let (mine, theirs) = (clocks_read(s, cols, by), keys_read(s, cols, by));
            assert(table_spelled(by.len(), time, seen, rows, mine, theirs)) by {
                assert forall|i: int| 0 <= i < rows.len() implies spells(
                    mine((#[trigger] rows[i]).row),
                    theirs(rows[i].row),
                ) && forall|j: int|
                    0 <= j < ways(mine(rows[i].row)).len() ==> is_clocked(by.len(), time, seen)(
                        #[trigger] ways(mine(rows[i].row))[j],
                    ) by {
                    assert(held[i] == rows[i].row);
                    lemma_clocks_read(g, of, cols, by, held, i);
                }
            }
            let other = lemma_spelled_table(
                columns_of(by),
                time,
                seen,
                rows,
                mains(p, asks),
                mine,
                theirs,
                turned_told(s, cols, asks, found),
                by.len() == 0,
                out,
            );
            lemma_groups_flowing(
                g,
                of,
                cols,
                by,
                asks,
                mains(p, asks),
                text_layout(cols, by, after),
                from.order,
                values,
                to.order,
                new,
                may,
                rows,
                other,
                found,
            );
            lemma_hours_flowing(g, of, cols, by, asks, after, to.order, new, may, held, out, other);
        }
    }
}

} // verus!
