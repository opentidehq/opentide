//! `fillnull` without names: a text in each column that some row has a value in.
//!
//! The rows that have each column are counted beside every row, and a row that lacks one gets the
//! text where that count is more than none. The counts are [`lemma_counted_flow`]'s.
//!
//! What is proved: [`every`] gives what `fillnull_command` says, where
//! [`told_fill`](super::filled::told_fill) holds of no names.
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::as_map;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table as Tuples, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::staying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, column as column_at, listed, one, over, own as is_own, with,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_put, lemma_reads_itself,
    lemma_same_row, lemma_written,
};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;

#[cfg(verus_keep_ghost)]
use super::filled::{
    columns_of, is_every, is_filled, lemma_filled_cells, lemma_first_column, lemma_still_filled,
    next_layout, or_text, told_fill,
};
use super::filled::{known, own_all};
#[cfg(verus_keep_ghost)]
use super::firsts::lemma_reads_order;
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, is_among, is_given, is_row, is_run,
    lemma_a_flow, lemma_goes_on_itself, lemma_mapped_flow, lemma_wider_flow, made_flow, may_run,
    names as plans_of, names_field, order_known, rows_in, ways,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_all_stay, lemma_made_row, lemma_maps, lemma_maps_made, made_row, maps, no_names, sets,
    stays,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::at as at_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    self, at, columns_filled, fill_value, filled_all, known_names, options_in, same_row, same_rows,
    some_has, starred, stays_name, texts_written, with_text, writable,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, command};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, can_hold, column_of, known_of, place_of};
use super::pins::pinned;
#[cfg(verus_keep_ghost)]
use super::pins::{
    field_json, flow_alike, is_held, is_read, lemma_alike_row, lemma_decimal_once,
    lemma_field_json, lemma_pinned_flow, lemma_pinned_keys, lemma_set_row, loosely, order_name,
    pins, row_alike, runs_by_none, set_layout,
};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::Stage;
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_known_held;
use super::search::any_order;
#[cfg(verus_keep_ghost)]
use super::spread_read::{
    flow_rows, is_bare, lemma_order_has, lemma_reads_count, lemma_some_counted,
};
#[cfg(verus_keep_ghost)]
use super::spread_told::lemma_counted_test;
#[cfg(verus_keep_ghost)]
use super::staged::{given, in_reach, reached, stage_said, told_stage};
use super::stays::text_of_a_column;
#[cfg(verus_keep_ghost)]
use super::stays::text_where;
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
#[cfg(verus_keep_ghost)]
use super::table::runs_by;
use super::table::{Kind, Table, own, read_column};
#[cfg(verus_keep_ghost)]
use super::table::{Running, all_named, arrived_set, keys_of, reads};
#[cfg(verus_keep_ghost)]
use crate::form::Chosen;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Frame, Keys, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{aggregate_json, is_node, lemma_frame, lemma_window_says};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::made::{each, says};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_absent, lemma_there};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans, lemma_table_less, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{directions, is_sorted, within};
#[cfg(verus_keep_ghost)]
use crate::told::windows::frame_rows;
#[cfg(verus_keep_ghost)]
use crate::told::windows::{frames_by, is_over, is_said_at, lemma_window_whole, reads_over};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, second, tells, worth};
use crate::worked::first_there;
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
use opentide_core::duration::decimal_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};

verus! {

/// The column that counts the rows that have the column at a place of the list.
pub(in crate::spl) open spec fn have_at(i: int) -> Text {
    "$have"@ + decimal_text(i as nat)
}

/// Such a name is the module's own, none that a search reads, and each place has its own.
proof fn lemma_have_at(a: int, b: int)
    requires
        0 <= a,
        0 <= b,
    ensures
        is_own(have_at(a)),
        !is_read(have_at(a)),
        have_at(a) == have_at(b) ==> a == b,
{
    reveal_strlit("$have");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    let (x, y) = (have_at(a), have_at(b));
    assert(x[0] == '$' && x[1] == 'h');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a');
    if x == y {
        assert(decimal_text(a as nat) =~= x.skip(5));
        assert(decimal_text(b as nat) =~= y.skip(5));
        lemma_decimal_once(a as nat, b as nat);
    }
}

} // verus!
/// The name of that column.
#[verus_spec(r => ensures r@ == have_at(at as int))]
fn have_name(at: usize) -> String {
    let mut name = "$have".to_owned();
    name.push_str(&decimal_of(at as u64));
    name
}

verus! {

// ---- What is said
/// Whether a row is one that a `fillnull` without names is proved for: a column of it that reads as
/// nothing is not there.
pub(in crate::spl) open spec fn every_in_reach(cols: Layout, row: Record) -> bool {
    forall|name: Text| #[trigger]
        cols.known.contains_key(name) ==> (cell(row, column_of(name)) is Missing <==> at(
            row,
            column_of(name),
        ) is Missing)
}

// ---- What is written
/// Whether a kind is a time's.
pub(in crate::spl) open spec fn meaning_time(cols: Layout, name: Text) -> bool {
    known_of(cols, name).kind is Time
}

/// Whether a row says of a column how many rows have it.
pub(in crate::spl) open spec fn is_counted(row: Record, k: int) -> bool {
    is_plain_row(row) && (at(row, have_at(k)) matches Value::Int(n) && n >= 0)
}

/// Whether the run says that a field stays a column with no value in it.
pub(in crate::spl) open spec fn stays_open(e: Env, starts: u64) -> spec_fn(Text) -> bool {
    |name: Text| second(e, stays_name("fillnull"@, starts, name))
}

/// What stands in a column after the stage, which `stays` one with no value in it or does not.
pub(in crate::spl) open spec fn written(
    row: Record,
    k: int,
    c: Text,
    v: Text,
    stays: bool,
) -> Value {
    if at(row, have_at(k))->Int_0 > 0 || stays {
        or_text(at(row, c), v)
    } else {
        at(row, c)
    }
}

/// Whether this counts the rows that have a column.
pub(in crate::spl) open spec fn is_count(a: Aggregate, k: int, c: Text) -> bool {
    exists|field: Term| #[trigger]
        reads(field, c) && a.formal() == aggregate_json(have_at(k), Agg::Count(field))
}

/// Whether this writes a column of `name` that is no time.
pub(in crate::spl) open spec fn is_write(
    one: (String, Term),
    k: int,
    c: Text,
    v: Text,
    cols: Layout,
    name: Text,
    starts: u64,
) -> bool {
    &&& one.0@ == c
    &&& !meaning_time(cols, name) ==> forall|w: World, here: Scope|
        is_counted(here.row, k) ==> #[trigger] worth(
            w,
            one.1,
            here,
            written(here.row, k, c, v, stays_open(w.env, starts)(name)),
        )
}

/// The members of the node that counts.
pub(in crate::spl) open spec fn window_fields(
    input: formal::Json,
    order: formal::Json,
    aggs: Seq<Aggregate>,
) -> Seq<(Text, formal::Json)> {
    seq![
        ("input"@, input),
        ("partition"@, each(Seq::<Term>::empty())),
        ("order"@, order),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, each(aggs)),
    ]
}

} // verus!
// ---- The code
/// Whether one of some names is of no character.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < names@.len() && (#[trigger] names@[i])@.len() == 0,
)]
fn has_unnamed(names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@.len() > 0,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if super::time::characters(names[i].as_str()).is_empty() {
            return true;
        }
        i += 1;
    }
    false
}

/// Some names once more.
#[verus_spec(r => ensures texts_of(r@) == texts_of(names@))]
fn copied(names: &[String]) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k])@ == names@[k]@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        r.push(names[i].as_str().to_owned());
        i += 1;
    }
    proof! { assert(texts_of(r@) =~= texts_of(names@)); }
    r
}

/// `fillnull` without names: every column, where the search says which there are.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => (forall|m: Lowering| #[trigger] carries(m, table, m, to))
                && (me.speaks_spl() && (options_in(*of, seq!["value"@]) ==> with@ == fill_value(*of)) ==> forall|m: Lowering, first: bool|
                    #![trigger stage_said(m, table, m, to, *of, first)]
                    (of.does matches Does::Fill(Some(all)) && all@.len() == 0)
                        ==> stage_said(m, table, m, to, *of, first)),
            Err(from) => from == table && !told_fill(cols_of(table), *of, Seq::empty()),
        },
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "most of them are its proof")
)]
pub(super) fn every(
    me: &Lowering<'_>,
    of: &Stage,
    with: &str,
    table: Table,
) -> Result<Table, Table> {
    let listed: &[String] = match &table.listed {
        Some(listed) => super::flattened::as_slice(listed),
        None => &[],
    };
    let columns = table.columns.names();
    let bare = columns.is_empty() && listed.is_empty();
    let unnamed = has_unnamed(columns) || !table.closed && has_unnamed(listed);
    proof_decl! { let ghost found = columns@; }
    if !table.closed && table.listed.is_none() || bare || unnamed {
        proof! {
            reveal(told_fill);
            let cols = cols_of(table);
            if told_fill(cols, *of, Seq::empty()) {
                assert(is_every(cols));
                assert(table.closed);
                let n = choose|n: Text| #[trigger] cols.known.contains_key(n);
                assert(texts_of(found).contains(n));
                assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i])@.len() > 0 by {
                    assert(texts_of(found)[i] == found[i]@);
                    assert(texts_of(found).contains(found[i]@));
                    assert(is_filled(cols, found[i]@));
                }
            }
        }
        return Err(table);
    }
    proof_decl! { let ghost from = table; }
    let table = table.all_known();
    proof_decl! { let ghost named = table; }
    let copy = copied(table.columns.names());
    let names = copy.as_slice();
    let mut lost = own_all(names);
    let mut have: Vec<Aggregate> = Vec::new();
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost all = texts_of(names@); }
    proof! {
        assert(columns_of(all).len() == all.len());
        assert(texts_of(lost@).len() == lost@.len() && lost@.len() == names@.len());
        assert forall|k: int| 0 <= k < names@.len() implies (#[trigger] lost@[k])@ == column_of(all[k]) by {
            assert(texts_of(lost@)[k] == lost@[k]@);
            assert(columns_of(all)[k] == column_of(all[k]));
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == texts_of(names@),
            table == named,
            all.no_duplicates(),
            lost@.len() == names@.len() + i,
            forall|k: int| 0 <= k < names@.len() ==> (#[trigger] lost@[k])@ == column_of(all[k]),
            forall|k: int| 0 <= k < i ==> (#[trigger] lost@[names@.len() + k])@ == have_at(k),
            have@.len() == i,
            forall|k: int| 0 <= k < i ==> is_count(#[trigger] have@[k], k, column_of(all[k])),
            set@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == column_of(all[k]),
            me.speaks_spl() ==> forall|k: int| 0 <= k < i ==> is_write(#[trigger] set@[k], k, column_of(all[k]), with@, cols_of(named), all[k], of.starts),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! {
            assert(all[i as int] == name@);
            lemma_column_of(name@, name@);
        }
        let column = own(name);
        let value = if matches!(table.column(name).kind, Kind::Time) {
            me.field(name, &table).plain()
        } else {
            read_column(&column)
        };
        let count = have_name(i);
        let counted = read_column(&column);
        proof_decl! { let ghost counted_of = counted; }
        have.push(Aggregate::new(&count, Agg::Count(counted)));
        let filled = text_of_a_column(me, "fillnull", of.starts, name, &count, with);
        proof_decl! { let ghost (value_of, filled_of) = (value, filled); }
        let term = first_there(value, filled);
        proof! {
            if me.speaks_spl() && !(meaning_time(cols_of(named), name@)) {
                assert forall|w: World, here: Scope| is_counted(here.row, i as int) implies #[trigger]
                    worth(w, term, here, written(here.row, i as int, column@, with@, stays_open(w.env, of.starts)(name@))) by {
                    let c = column@;
                    let stays = stays_open(w.env, of.starts)(name@);
                    lemma_reads_itself(here.row, c);
                    assert(worth(w, value_of, here, at(here.row, c)));
                    let other = text_where(here.row, have_at(i as int), stays, with@);
                    assert(worth(w, filled_of, here, other));
                    assert(two_worth(w, value_of, filled_of, here, at(here.row, c), other));
                }
            }
        }
        set.push((column, term));
        lost.push(count);
        i += 1;
    }
    let pin = pinned(table, lost.as_slice());
    proof_decl! { let ghost pinned_table = pin; }
    let order = any_order();
    proof_decl! { let ghost (input, by, aggs, made) = (pin.plan.formal(), Chosen::<crate::form::Order>::chosen(order), have@, set@); }
    let counted = Table {
        plan: pin.plan.window(Keys::None, order, Frame::All, have),
        columns: pin.columns,
        closed: pin.closed,
        clock: pin.clock,
        arrival: pin.arrival,
        order: pin.order,
        listed: pin.listed,
    };
    proof_decl! { let ghost window = counted; }
    let to = known(counted, names);
    let r = Table {
        plan: to.plan.map(set),
        columns: to.columns,
        closed: to.closed,
        clock: to.clock,
        arrival: to.arrival,
        order: to.order,
        listed: to.listed,
    };
    proof! {
        lemma_maps(r.plan.formal(), window.plan.formal(), made);
        assert(is_node(window.plan.formal(), "window"@, window_fields(input, by, aggs))) by {
            let keys = Keys::<Term>::None;
            assert(keys.of() =~= Seq::<Term>::empty());
            assert(seq![("input"@, input), ("partition"@, each(keys.of()))] + keys.options() + seq![("order"@, by)]
                + seq![("frame"@, Frame::All.formal())] + seq![("aggs"@, each(aggs))] =~= window_fields(input, by, aggs));
        }
        let places = columns_of(all);
        assert forall|k: int| 0 <= k < places.len() implies is_read(#[trigger] places[k]) by {
            lemma_column_of(all[k], all[k]);
        }
        assert forall|p: means::Plan| #[trigger] says_plan(window.plan.formal(), p) implies is_counting(p, input, places) by {
            assert forall|k: int| 0 <= k < aggs.len() implies is_count(#[trigger] aggs[k], k, places[k]) by {}
            lemma_counting(window.plan.formal(), input, places, aggs, p);
        }
        assert forall|m: Lowering| #[trigger] carries(m, from, m, r) by {
            lemma_goes_on_itself(m);
            reveal_strlit("node"); reveal_strlit("input"); reveal_strlit("partition"); reveal_strlit("order"); reveal_strlit("frame"); reveal_strlit("aggs");
            if named.plan != from.plan {
                assert(arrived_set().len() == 1);
                super::stopped::lemma_rests_over(named.plan.formal(), from.plan.formal());
            }
            assert(super::stopped::rests(named.plan.formal(), from.plan.formal()));
            if pins(named, pinned_table) {
                super::stopped::lemma_rests_over(pinned_table.plan.formal(), named.plan.formal());
            }
            assert(super::stopped::rests(pinned_table.plan.formal(), named.plan.formal()));
            super::stopped::lemma_node_rests(window.plan.formal(), "window"@, input, window_fields(input, by, aggs));
            super::stopped::lemma_rests_over(r.plan.formal(), window.plan.formal());
            super::stopped::lemma_rests_through(r.plan.formal(), window.plan.formal(), pinned_table.plan.formal());
            super::stopped::lemma_rests_through(r.plan.formal(), pinned_table.plan.formal(), named.plan.formal());
            super::stopped::lemma_rests_through(r.plan.formal(), named.plan.formal(), from.plan.formal());
            super::stopped::lemma_carries_rests(m, from, m, r);
        }
        let cols = cols_of(from);
        assert forall|m: Lowering, first: bool| #![trigger stage_said(m, from, m, r, *of, first)]
            me.speaks_spl() && (options_in(*of, seq!["value"@]) ==> with@ == fill_value(*of))
                && (of.does matches Does::Fill(Some(a)) && a@.len() == 0)
            implies stage_said(m, from, m, r, *of, first) by {
            lemma_goes_on_itself(m);
            if told_stage(cols, *of) {
                assert(told_fill(cols, *of, Seq::empty())) by {
                    match of.does {
                        Does::Fill(Some(a)) => {
                            assert(texts_of(a@) =~= Seq::<Text>::empty());
                        },
                        _ => {},
                    }
                }
                reveal(told_fill);
                assert(named == from);
                assert forall|k: int| 0 <= k < all.len() implies is_filled(cols, #[trigger] all[k]) by {
                    assert(all.contains(all[k]));
                }
                assert(cols_of(window) == cols);
                lemma_every(m, from, pinned_table, window, r, *of, first, all, with@, made, texts_of(lost@));
            }
        }
    }
    Ok(r)
}

verus! {

// ---- How the node is read
/// What the node that counts is read as.
pub(in crate::spl) open spec fn is_counting(
    p: means::Plan,
    input: formal::Json,
    places: Seq<Text>,
) -> bool {
    p matches means::Plan::Window { input: q, partition, order, frame, before, after, aggs } && {
        &&& says_plan(input, *q)
        &&& partition.terms.len() == 0
        &&& partition.missing is None
        &&& partition.list == means::Choice::Set(ListKey::Whole)
        &&& frame is All
        &&& before is None && after is None
        &&& order matches means::Choice::Set(keys) && keys.len() == 0
        &&& aggs.len() == places.len()
        &&& forall|k: int|
            0 <= k < aggs.len() ==> is_bare(#[trigger] aggs[k]) && aggs[k].agg is Count
                && aggs[k].name == have_at(k) && reads_as(aggs[k], places[k])
    }
}

/// Whether an aggregate reads a column.
pub(in crate::spl) open spec fn reads_as(a: means::Aggregate, c: Text) -> bool {
    a.of matches Some(x) && exists|field: Term| #[trigger]
        reads(field, c) && says_term(field.formal(), x)
}

#[verifier::spinoff_prover]
proof fn lemma_counting(
    j: formal::Json,
    input: formal::Json,
    places: Seq<Text>,
    aggs: Seq<Aggregate>,
    p: means::Plan,
)
    requires
        runs_by(formal::Json::List(Seq::empty()), Seq::empty()),
        is_node(j, "window"@, window_fields(input, formal::Json::List(Seq::empty()), aggs)),
        aggs.len() == places.len(),
        forall|k: int| 0 <= k < aggs.len() ==> is_count(#[trigger] aggs[k], k, places[k]),
        says_plan(j, p),
    ensures
        is_counting(p, input, places),
{
    letters!["node" "input" "partition" "order" "frame" "aggs" "reset" "window" "name" "agg"];
    letters!["before" "after" "missing_key" "list_key"];
    let order = formal::Json::List(Seq::empty());
    let all = seq![("node"@, formal::Json::Str("window"@))] + window_fields(input, order, aggs);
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
    let none = Seq::<(Term, bool)>::empty();
    assert(runs_by(order, none));
    lemma_reads_order(order, none, p->Window_order);
    let made = p->Window_aggs;
    assert forall|k: int| 0 <= k < made.len() implies is_bare(#[trigger] made[k])
        && made[k].agg is Count && made[k].name == have_at(k) && reads_as(made[k], places[k]) by {
        assert(is_count(aggs[k], k, places[k]));
        let field = choose|field: Term| #[trigger]
            reads(field, places[k]) && aggs[k].formal() == aggregate_json(
                have_at(k),
                Agg::Count(field),
            );
        assert(each(aggs)->List_0[k] == aggs[k].formal());
        lemma_reads_count(aggs[k].formal(), have_at(k), field, made[k]);
        assert(reads(field, places[k]) && says_term(field.formal(), made[k].of->0));
    }
}

// ---- The counts
/// Whether a row is another one with, beside it, how many of `all` have each column.
pub(in crate::spl) open spec fn counted_row(
    all: Seq<Record>,
    places: Seq<Text>,
    was: Record,
    r: Record,
) -> bool {
    &&& row_alike(r, was)
    &&& forall|k: int|
        0 <= k < places.len() ==> #[trigger] has_count(r, k, some_has(all, places[k]))
}

pub(in crate::spl) open spec fn has_count(r: Record, k: int, some: bool) -> bool {
    at(r, have_at(k)) matches Value::Int(n) && n >= 0 && (n > 0) == some
}

/// The tables that are allowed, with the counts beside their rows.
pub(in crate::spl) open spec fn counted_may(
    cols: Layout,
    places: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && f.cols == cols && f.rows.len() == was.rows.len()
                && forall|i: int|
                0 <= i < f.rows.len() ==> counted_row(
                    was.rows,
                    places,
                    was.rows[i],
                    #[trigger] f.rows[i],
                )
}

/// Whether some row has a value does not go by the order of the rows.
proof fn lemma_some_arranged(rows: Tuples, turn: Seq<int>, place: Text)
    requires
        is_order(turn, rows.len()),
    ensures
        some_has(flow_rows(rows, turn), place) == some_has(
            rows.map_values(|t: Tuple| t.row),
            place,
        ),
{
    let (a, b) = (flow_rows(rows, turn), rows.map_values(|t: Tuple| t.row));
    if some_has(a, place) {
        let i = choose|i: int| 0 <= i < a.len() && !(at(#[trigger] a[i], place) is Missing);
        assert(0 <= turn[i] < rows.len());
        assert(b[turn[i]] == a[i]);
    }
    if some_has(b, place) {
        let i = choose|i: int| 0 <= i < b.len() && !(at(#[trigger] b[i], place) is Missing);
        lemma_order_has(turn, rows.len(), i);
        let k = choose|k: int| 0 <= k < turn.len() && turn[k] == i;
        assert(a[k] == b[i]);
    }
}

/// A row that has nothing taken from it stays as it is.
proof fn lemma_all_stay_in(row: Record)
    ensures
        staying(row, None, no_names()) == row,
    decreases row.len(),
{
    lemma_all_stay();
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_all_stay_in(row.drop_last());
        assert(row.drop_last().push(row.last()) =~= row);
    } else {
        assert(staying(row, None, no_names()) =~= row);
    }
}

/// One row that the node makes.
#[verifier::spinoff_prover]
proof fn lemma_counted_out(
    e: opentide_semantics::env::Env,
    rows: Tuples,
    aggs: Seq<means::Aggregate>,
    frame: means::Frame,
    span: spec_fn(Record) -> Value,
    places: Seq<Text>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    meets: Seq<Option<spec_fn(Record) -> bool>>,
    turn: Seq<int>,
    i: int,
    t: Tuple,
)
    requires
        frame is All,
        aggs.len() == places.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> (#[trigger] aggs[k]).agg is Count && aggs[k].name == have_at(k),
        read.len() == aggs.len() && meets.len() == aggs.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> #[trigger] read[k] == Some(|row: Record| at(row, places[k]))
                && meets[k] is None,
        is_order(turn, rows.len()),
        0 <= i < rows.len(),
        is_plain_row(rows[turn[i]].row),
        is_over(e, rows, aggs, frame, span, read, meets, turn, i, t),
    ensures
        row_alike(t.row, rows[turn[i]].row),
        forall|k: int|
            0 <= k < places.len() ==> #[trigger] has_count(
                t.row,
                k,
                some_has(flow_rows(rows, turn), places[k]),
            ),
        forall|name: Text|
            (forall|k: int| 0 <= k < places.len() ==> name != #[trigger] have_at(k))
                ==> #[trigger] cell(t.row, name) == cell(rows[turn[i]].row, name),
{
    let was = rows[turn[i]].row;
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
    assert forall|k: int| 0 <= k < aggs.len() implies (#[trigger] said[k] matches Value::Int(n) && n
        >= 0 && (n > 0) == some_has(flow_rows(rows, turn), places[k])) by {
        assert(is_said_at(e, aggs[k], rows, turn, i, framed, read[k], meets[k], said[k]));
        assert(aggs[k].agg is Count);
        assert(read[k] == Some(|row: Record| at(row, places[k])));
        lemma_some_counted(e, aggs[k], rows, turn, places[k], said[k]);
    }
    let set = Seq::new(places.len(), |k: int| (have_at(k), formal::Json::Null));
    assert forall|a: int, b: int| 0 <= a < b < set.len() implies (#[trigger] set[a]).0 != (
    #[trigger] set[b]).0 by {
        lemma_have_at(a, b);
    }
    assert forall|k: int| 0 <= k < set.len() implies is_flat(one(#[trigger] said[k])) by {
        assert(said[k] is Int);
        assert(listed(said[k]) =~= seq![said[k]]);
    }
    lemma_made_row(was, set, None, no_names(), said);
    lemma_all_stay_in(was);
    lemma_all_stay();
    assert(Seq::new(set.len(), |k: int| (set[k].0, said[k])) =~= Seq::new(
        aggs.len(),
        |k: int| (aggs[k].name, said[k]),
    ));
    assert(t.row == made_row(was, set, None, no_names(), said));
    assert forall|name: Text| #[trigger] is_read(name) implies cell(t.row, name) == cell(
        was,
        name,
    ) by {
        assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != name by {
            lemma_have_at(k, k);
        }
        assert(stays(None, no_names(), name));
    }
    assert forall|name: Text|
        (forall|k: int|
            0 <= k < places.len() ==> name != #[trigger] have_at(k)) implies #[trigger] cell(
        t.row,
        name,
    ) == cell(was, name) by {
        assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != name by {
            assert(name != have_at(k));
        }
        assert(stays(None, no_names(), name));
    }
    assert forall|k: int| 0 <= k < places.len() implies #[trigger] has_count(
        t.row,
        k,
        some_has(flow_rows(rows, turn), places[k]),
    ) by {
        assert(cell(t.row, set[k].0) == said[k]);
        lemma_reads_itself(t.row, have_at(k));
        assert(said[k] is Int);
        assert(one(said[k]) == said[k]);
    }
}

/// The rows of the node are those of a table of which the counts are said.
#[verifier::spinoff_prover]
proof fn lemma_counted_rows_flow(
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    all: crate::told::plans::Names,
    places: Seq<Text>,
    g: Ground,
    rows: Tuples,
    turn: Seq<int>,
    out: Tuples,
)
    requires
        order_known(all, order, values),
        order matches Running::By(keys) ==> forall|k: int, i: int|
            0 <= k < keys@.len() && 0 <= i < places.len() ==> !names_field(
                (#[trigger] keys@[k]).0.formal(),
                #[trigger] have_at(i),
            ),
        flowing(g, of, cols, order, values, may, rows),
        is_order(turn, rows.len()),
        out.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> row_alike((#[trigger] out[i]).row, rows[turn[i]].row),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < places.len() ==> #[trigger] has_count(
                out[i].row,
                k,
                some_has(flow_rows(rows, turn), places[k]),
            ),
        forall|i: int, name: Text|
            0 <= i < rows.len() && (forall|k: int|
                0 <= k < places.len() ==> name != #[trigger] have_at(k)) ==> #[trigger] cell(
                out[i].row,
                name,
            ) == cell(rows[turn[i]].row, name),
        forall|i: int| 0 <= i < places.len() ==> is_read(#[trigger] places[i]),
    ensures
        flowing(g, of, cols, order, values, counted_may(cols, places, may), out),
{
    hide(is_row);
    hide(have_at);
    let more = counted_may(cols, places, may);
    assert forall|i: int| 0 <= i < out.len() implies is_row(
        g,
        of,
        cols,
        (#[trigger] out[i]).row,
    ) by {
        assert(0 <= turn[i] < rows.len());
        assert(is_row(g, of, cols, rows[turn[i]].row));
        assert(row_alike(out[i].row, rows[turn[i]].row));
        lemma_alike_row(g, of, cols, rows[turn[i]].row, out[i].row);
    }
    // A table of the rows that the node reads, in the order of one of what it gives.
    assert forall|found: Seq<int>, back: Seq<int>|
        #![trigger flow_in(cols, out, found), flow_in(cols, rows, back)]
        is_order(found, out.len()) && is_order(back, rows.len()) && (forall|i: int|
            0 <= i < rows.len() ==> #[trigger] turn[found[i]] == back[i]) && may(
            g,
            flow_in(cols, rows, back),
        ) implies more(g, flow_in(cols, out, found)) by {
        let was = flow_in(cols, rows, back);
        let f = flow_in(cols, out, found);
        assert forall|i: int| 0 <= i < f.rows.len() implies counted_row(
            was.rows,
            places,
            was.rows[i],
            #[trigger] f.rows[i],
        ) by {
            let j = found[i];
            assert(0 <= j < out.len());
            assert(f.rows[i] == out[j].row);
            assert(turn[j] == back[i]);
            assert(was.rows[i] == rows[back[i]].row);
            assert forall|k: int| 0 <= k < places.len() implies #[trigger] has_count(
                f.rows[i],
                k,
                some_has(was.rows, places[k]),
            ) by {
                lemma_some_arranged(rows, turn, places[k]);
                lemma_some_arranged(rows, back, places[k]);
                assert(was.rows =~= flow_rows(rows, back));
                assert(has_count(out[j].row, k, some_has(flow_rows(rows, turn), places[k])));
            }
        }
        assert(may(g, was) && was.cols == cols);
    }
    if let Running::By(keys) = order {
        assert forall|found: Seq<int>| #[trigger]
            may_run(g, order, values, out, found) implies more(g, flow_in(cols, out, found)) by {
            let back = Seq::new(rows.len(), |i: int| turn[found[i]]);
            lemma_composed(turn, found, rows.len());
            let value = |row: Record| values(g, row);
            assert forall|j: int| 0 <= j < out.len() implies value((#[trigger] out[j]).row)
                == value(rows[turn[j]].row) by {
                let (a, b) = (out[j].row, rows[turn[j]].row);
                assert(row_alike(a, b));
                assert forall|k: int| 0 <= k < keys@.len() implies #[trigger] values(g, a)[k]
                    == values(g, b)[k] by {
                    assert forall|name: Text|
                        names_field(keys@[k].0.formal(), name) implies #[trigger] column_at(
                        Value::Map(a),
                        name,
                    ) == column_at(Value::Map(b), name) by {
                        assert forall|i: int| 0 <= i < places.len() implies name
                            != #[trigger] have_at(i) by {}
                        assert(cell(a, name) == cell(b, name));
                        lemma_reads_itself(a, name);
                        lemma_reads_itself(b, name);
                    }
                }
                assert(values(g, a).len() == keys@.len() && values(g, b).len() == keys@.len());
                assert(values(g, a) =~= values(g, b));
            }
            assert(is_sorted(rows, back, ways(keys@), value)) by {
                assert forall|i: int, j: int|
                    #![trigger back[i], back[j]]
                    0 <= i < j < back.len() implies !(crate::told::rows::stands(
                    ways(keys@),
                    opentide_semantics::keys::as_keys(value(rows[back[i]].row)),
                    opentide_semantics::keys::as_keys(value(rows[back[j]].row)),
                    ways(keys@).len(),
                ) is After) by {
                    assert(0 <= found[i] < out.len() && 0 <= found[j] < out.len());
                    assert(value(out[found[i]].row) == value(rows[back[i]].row));
                    assert(value(out[found[j]].row) == value(rows[back[j]].row));
                }
            }
            assert(may_run(g, order, values, rows, back));
            assert(may(g, flow_in(cols, rows, back)));
        }
    } else {
        let back = lemma_a_flow(g, of, cols, order, values, may, rows);
        let found = Seq::new(
            rows.len(),
            |i: int| choose|j: int| 0 <= j < turn.len() && turn[j] == back[i],
        );
        assert forall|i: int| 0 <= i < rows.len() implies 0 <= #[trigger] found[i] < rows.len()
            && turn[found[i]] == back[i] by {
            lemma_order_has(turn, rows.len(), back[i]);
        }
        assert forall|i: int, j: int| 0 <= i < j < rows.len() implies #[trigger] found[i]
            != #[trigger] found[j] by {
            assert(turn[found[i]] == back[i] && turn[found[j]] == back[j]);
            assert(back[i] != back[j]);
        }
        assert(may_run(g, order, values, out, found));
        assert(more(g, flow_in(cols, out, found)));
    }
}

/// One order read through another is one.
proof fn lemma_composed(turn: Seq<int>, found: Seq<int>, n: nat)
    requires
        is_order(turn, n),
        is_order(found, n),
    ensures
        is_order(Seq::new(n, |i: int| turn[found[i]]), n),
{
    let back = Seq::new(n, |i: int| turn[found[i]]);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] back[i] < n by {
        assert(0 <= found[i] < n);
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies #[trigger] back[i]
        != #[trigger] back[j] by {
        let (a, b) = (found[i], found[j]);
        assert(a != b);
        assert(0 <= a < n && 0 <= b < n);
        if a < b {
            assert(turn[a] != turn[b]);
        } else {
            assert(turn[b] != turn[a]);
        }
    }
}

/// A node that counts beside every row says so of each table that the one before it gives.
#[verifier::spinoff_prover]
proof fn lemma_counted_flow(
    me: Lowering,
    from: Table,
    to: Table,
    places: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        to.order == from.order,
        cols_of(to) == cols_of(from),
        from.order matches Running::By(keys) ==> forall|k: int, i: int|
            0 <= k < keys@.len() && 0 <= i < places.len() ==> !names_field(
                (#[trigger] keys@[k]).0.formal(),
                #[trigger] have_at(i),
            ),
        forall|i: int| 0 <= i < places.len() ==> is_read(#[trigger] places[i]),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_counting(p, from.plan.formal(), places),
    ensures
        flows(me, to, counted_may(cols_of(from), places, may)),
{
    hide(is_row);
    hide(have_at);
    hide(order_known);
    hide(cols_of);
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), plans_of(me));
    let more = counted_may(cols, places, may);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    let told = as_told(of, cols, from.order, values, may);
    let next = as_told(of, cols, to.order, values, more);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            assert(is_counting(p, from.plan.formal(), places));
            let input = *p->Window_input;
            lemma_table_of(w, from.plan.formal(), input, at.part(0), all, told);
            let rows = gives_table(w, input, at.part(0))->Ok_0;
            assert(flowing(g, of, cols, from.order, values, may, rows));
            let (turn, out) = lemma_node_counts(
                w,
                p,
                at,
                from.plan.formal(),
                places,
                of,
                cols,
                rows,
            );
            lemma_counted_rows_flow(
                of,
                cols,
                from.order,
                values,
                may,
                all,
                places,
                g,
                rows,
                turn,
                out,
            );
        }
    }
}

/// What the node gives of some rows.
#[verifier::spinoff_prover]
proof fn lemma_node_counts(
    w: World,
    p: means::Plan,
    at: Scope,
    input: formal::Json,
    places: Seq<Text>,
    of: Whole,
    cols: Layout,
    rows: Tuples,
) -> (r: (Seq<int>, Tuples))
    requires
        is_counting(p, input, places),
        gives_table(w, *p->Window_input, at.part(0)) == Ok::<Tuples, opentide_semantics::env::Stop>(
            rows,
        ),
        forall|i: int|
            0 <= i < rows.len() ==> is_row(ground(w), of, cols, (#[trigger] rows[i]).row),
    ensures
        gives_table(w, p, at) == Ok::<Tuples, opentide_semantics::env::Stop>(r.1),
        is_order(r.0, rows.len()),
        r.1.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> row_alike((#[trigger] r.1[i]).row, rows[r.0[i]].row),
        forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < places.len() ==> #[trigger] has_count(
                r.1[i].row,
                k,
                some_has(flow_rows(rows, r.0), places[k]),
            ),
        forall|i: int, name: Text|
            0 <= i < rows.len() && (forall|k: int|
                0 <= k < places.len() ==> name != #[trigger] have_at(k)) ==> #[trigger] cell(
                r.1[i].row,
                name,
            ) == cell(rows[r.0[i]].row, name),
{
    hide(have_at);
    let (aggs, frame) = (p->Window_aggs, p->Window_frame);
    let good = |row: Record| is_plain_row(row);
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        assert(is_row(ground(w), of, cols, rows[i].row));
    }
    let values = |row: Record| Seq::<Value>::empty();
    let read: Seq<Option<spec_fn(Record) -> Value>> = Seq::new(
        places.len(),
        |k: int| Some(|row: Record| at_of(row, places[k])),
    );
    let meets: Seq<Option<spec_fn(Record) -> bool>> = Seq::new(places.len(), |k: int| None);
    let span = |row: Record| Value::Missing;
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
            assert(is_bare(aggs[k]) && reads_as(aggs[k], places[k]));
            let x = aggs[k].of->0;
            let field = choose|field: Term| #[trigger]
                reads(field, places[k]) && says_term(field.formal(), x);
            lemma_reads_itself(here.row, places[k]);
            assert(worth(w, field, here, one(column_at(Value::Map(here.row), places[k]))));
        }
        assert forall|k: int| 0 <= k < aggs.len() implies {
            let a = #[trigger] aggs[k];
            &&& !a.each && a.order is None && a.estimate is None && !(a.agg is Rank)
            &&& a.of is None <==> read[k] is None
            &&& a.condition is None <==> meets[k] is None
            &&& a.of is None ==> a.agg is Count || a.agg is RowNumber
        } by {
            assert(is_bare(aggs[k]) && aggs[k].agg is Count && reads_as(aggs[k], places[k]));
        }
    }
    assert(frames_by(w, frame, at, span, good));
    lemma_window_whole(w, p, at, values, read, meets, span, good);
    let out = gives_table(w, p, at)->Ok_0;
    let of_row = p->Window_order->Set_0;
    let turn = choose|turn: Seq<int>|
        #![trigger is_order(turn, rows.len())]
        {
            &&& is_order(turn, rows.len())
            &&& is_sorted(rows, turn, directions(w.env, of_row), values)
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
    assert forall|i: int| 0 <= i < rows.len() implies row_alike(
        (#[trigger] out[i]).row,
        rows[turn[i]].row,
    ) && (forall|k: int|
        0 <= k < places.len() ==> #[trigger] has_count(
            out[i].row,
            k,
            some_has(flow_rows(rows, turn), places[k]),
        )) && (forall|name: Text|
        (forall|k: int| 0 <= k < places.len() ==> name != #[trigger] have_at(k))
            ==> #[trigger] cell(out[i].row, name) == cell(rows[turn[i]].row, name)) by {
        assert(0 <= turn[i] < rows.len());
        assert(good(rows[turn[i]].row));
        assert(is_over(w.env, rows, aggs, frame, span, read, meets, turn, i, out[i]));
        assert forall|k: int| 0 <= k < aggs.len() implies (#[trigger] aggs[k]).agg is Count
            && aggs[k].name == have_at(k) by {}
        lemma_counted_out(w.env, rows, aggs, frame, span, places, read, meets, turn, i, out[i]);
    }
    (turn, out)
}

} // verus!

verus! {

// ---- The columns
/// What is known of the columns once the fields of some names are filled.
pub(in crate::spl) open spec fn all_texted(cols: Layout, names: Seq<Text>) -> Layout {
    Layout {
        known: Map::new(
            cols.known.dom(),
            |n: Text|
                if names.contains(n) {
                    with_text(cols.known[n], false)
                } else {
                    cols.known[n]
                },
        ),
        ..cols
    }
}

/// It does not go by the order of the names.
#[verifier::spinoff_prover]
proof fn lemma_texts_written(cols: Layout, names: Seq<Text>)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int|
            0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i])
                && cols.known.contains_key(names[i]),
    ensures
        texts_written(cols, names, false) == all_texted(cols, names),
    decreases names.len(),
{
    if names.len() == 0 {
        assert(all_texted(cols, names).known =~= cols.known);
    } else {
        let (name, rest) = (names[0], names.skip(1));
        assert(is_filled(cols, names[0]) && cols.known.contains_key(names[0]));
        assert(known_of(cols, name) == cols.known[name]);
        let next = next_layout(cols, name);
        assert forall|i: int| 0 <= i < rest.len() implies is_filled(next, #[trigger] rest[i])
            && next.known.contains_key(rest[i]) by {
            assert(rest[i] == names[i + 1]);
            lemma_still_filled(cols, name, names[i + 1]);
        }
        lemma_texts_written(next, rest);
        assert forall|n: Text| #[trigger] names.contains(n) <==> n == name || rest.contains(n) by {
            if names.contains(n) {
                let i = choose|i: int| 0 <= i < names.len() && names[i] == n;
                if i > 0 {
                    assert(rest[i - 1] == n);
                }
            }
            if rest.contains(n) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == n;
                assert(names[i + 1] == n);
            }
        }
        assert(all_texted(next, rest).known =~= all_texted(cols, names).known);
    }
}

// ---- One row
/// A row with each of some columns written: its value, or the text where it lacks one and some
/// row has it.
spec fn each_some(row: Record, names: Seq<Text>, v: Text, gets: Seq<bool>) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        let c = column_of(names[0]);
        let was = one(cell(row, c));
        each_some(
            with(
                row,
                c,
                if gets[0] {
                    or_text(was, v)
                } else {
                    was
                },
            ),
            names.skip(1),
            v,
            gets.skip(1),
        )
    }
}

/// It is one that an expression may be asked of, and what stands in it.
#[verifier::spinoff_prover]
proof fn lemma_each_some(
    g: Ground,
    of: Whole,
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    v: Text,
    gets: Seq<bool>,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        gets.len() == names.len(),
        names.no_duplicates(),
        forall|i: int| 0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i]),
    ensures
        is_row(g, of, texts_written(cols, names, false), each_some(row, names, v, gets)),
        forall|i: int|
            0 <= i < names.len() ==> cell(
                each_some(row, names, v, gets),
                column_of(#[trigger] names[i]),
            ) == if gets[i] {
                or_text(one(cell(row, column_of(names[i]))), v)
            } else {
                one(cell(row, column_of(names[i])))
            },
        forall|c: Text|
            !columns_of(names).contains(c) ==> #[trigger] cell(each_some(row, names, v, gets), c)
                == cell(row, c),
    decreases names.len(),
{
    if names.len() > 0 {
        let (name, rest) = (names[0], names.skip(1));
        let c = column_of(name);
        let was = one(cell(row, c));
        let value = if gets[0] {
            or_text(was, v)
        } else {
            was
        };
        let column = with_text(known_of(cols, name), false);
        let next = next_layout(cols, name);
        assert(is_filled(cols, names[0]));
        assert(place_of(cols, name) == c);
        lemma_known_held(g, of, cols, row, name);
        assert(is_held(column, value)) by {
            assert(can_hold(known_of(cols, name), was));
            if was is Missing {
                assert(listed(value) =~= seq![value]);
            }
        }
        lemma_set_row(g, of, cols, row, name, column, value);
        assert(set_layout(cols, name, column) == next);
        lemma_written(row, c, value);
        let one_more = with(row, c, value);
        assert forall|i: int| 0 <= i < rest.len() implies is_filled(next, #[trigger] rest[i]) by {
            assert(rest[i] == names[i + 1]);
            lemma_still_filled(cols, name, names[i + 1]);
        }
        assert(rest.no_duplicates()) by {
            assert forall|i: int, j: int|
                0 <= i < rest.len() && 0 <= j < rest.len() && i != j implies rest[i] != rest[j] by {
                assert(rest[i] == names[i + 1] && rest[j] == names[j + 1]);
            }
        }
        lemma_each_some(g, of, next, one_more, rest, v, gets.skip(1));
        let out = each_some(row, names, v, gets);
        assert(out == each_some(one_more, rest, v, gets.skip(1)));
        assert(!columns_of(rest).contains(c)) by {
            if columns_of(rest).contains(c) {
                let k = choose|k: int| 0 <= k < columns_of(rest).len() && columns_of(rest)[k] == c;
                assert(rest[k] == names[k + 1]);
                lemma_column_of(rest[k], name);
                assert(names[k + 1] != names[0]);
            }
        }
        assert forall|i: int| 0 <= i < names.len() implies cell(out, column_of(#[trigger] names[i]))
            == if gets[i] {
            or_text(one(cell(row, column_of(names[i]))), v)
        } else {
            one(cell(row, column_of(names[i])))
        } by {
            if i == 0 {
                assert(cell(out, c) == cell(one_more, c));
            } else {
                assert(rest[i - 1] == names[i]);
                assert(gets.skip(1)[i - 1] == gets[i]);
                lemma_column_of(names[i], name);
                assert(names[i] != names[0]);
                assert(cell(one_more, column_of(names[i])) == cell(row, column_of(names[i])));
                assert(cell(out, column_of(rest[i - 1])) == if gets.skip(1)[i - 1] {
                    or_text(one(cell(one_more, column_of(rest[i - 1]))), v)
                } else {
                    one(cell(one_more, column_of(rest[i - 1])))
                });
            }
        }
        assert forall|n: Text| !columns_of(names).contains(n) implies #[trigger] cell(out, n)
            == cell(row, n) by {
            lemma_first_column(names, n);
        }
    }
}

// ---- The table
/// The row that the module makes of one with its counts.
spec fn made_of(
    row: Record,
    set: Seq<(Text, formal::Json)>,
    names: Seq<Text>,
    v: Text,
    stay: spec_fn(Text) -> bool,
) -> Record {
    made_row(
        row,
        set,
        None,
        no_names(),
        Seq::new(names.len(), |k: int| written(row, k, column_of(names[k]), v, stay(names[k]))),
    )
}

/// What stands in such a row.
#[verifier::spinoff_prover]
proof fn lemma_made_of(
    row: Record,
    set: Seq<(Text, formal::Json)>,
    names: Seq<Text>,
    v: Text,
    stay: spec_fn(Text) -> bool,
)
    requires
        is_plain_row(row),
        names.no_duplicates(),
        set.len() == names.len(),
        forall|k: int| 0 <= k < set.len() ==> (#[trigger] set[k]).0 == column_of(names[k]),
    ensures
        is_plain_row(made_of(row, set, names, v, stay)),
        forall|k: int|
            0 <= k < names.len() ==> cell(
                made_of(row, set, names, v, stay),
                column_of(#[trigger] names[k]),
            ) == written(row, k, column_of(names[k]), v, stay(names[k])),
        forall|c: Text|
            !columns_of(names).contains(c) ==> #[trigger] cell(made_of(row, set, names, v, stay), c)
                == cell(row, c),
{
    let values = Seq::new(
        names.len(),
        |k: int| written(row, k, column_of(names[k]), v, stay(names[k])),
    );
    assert forall|a: int, b: int| 0 <= a < b < set.len() implies (#[trigger] set[a]).0 != (
    #[trigger] set[b]).0 by {
        lemma_column_of(names[a], names[b]);
        assert(names[a] != names[b]);
    }
    assert forall|k: int| 0 <= k < set.len() implies is_flat(one(#[trigger] values[k])) by {
        lemma_reads_itself(row, column_of(names[k]));
        let x = cell(row, column_of(names[k]));
        lemma_one_twice(x);
        assert(values[k] == written(row, k, column_of(names[k]), v, stay(names[k])));
        if one(x) is Missing {
            assert(listed(Value::Str(v)) =~= seq![Value::Str(v)]);
        }
    }
    lemma_made_row(row, set, None, no_names(), values);
    lemma_all_stay();
    let r = made_of(row, set, names, v, stay);
    assert forall|k: int| 0 <= k < names.len() implies cell(r, column_of(#[trigger] names[k]))
        == written(row, k, column_of(names[k]), v, stay(names[k])) by {
        assert(cell(r, set[k].0) == values[k]);
    }
    assert forall|c: Text| !columns_of(names).contains(c) implies #[trigger] cell(r, c) == cell(
        row,
        c,
    ) by {
        assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != c by {
            assert(columns_of(names)[k] == column_of(names[k]));
        }
        assert(stays(None, no_names(), c));
    }
}

/// The row that the module makes is the one of the meaning, and one that may be asked of.
#[verifier::spinoff_prover]
proof fn lemma_one_made(
    g: Ground,
    of: Whole,
    cols: Layout,
    after: Layout,
    names: Seq<Text>,
    v: Text,
    set: Seq<(Text, formal::Json)>,
    row: Record,
    was: Record,
    all: Seq<Record>,
    stay: spec_fn(Text) -> bool,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        names.no_duplicates(),
        set.len() == names.len(),
        forall|k: int| 0 <= k < set.len() ==> (#[trigger] set[k]).0 == column_of(names[k]),
        forall|k: int| 0 <= k < names.len() ==> is_filled(cols, #[trigger] names[k]),
        after == texts_written(cols, names, false),
        is_plain_row(row),
        row_alike(row, was),
        forall|k: int|
            0 <= k < names.len() ==> #[trigger] has_count(
                row,
                k,
                some_has(all, column_of(names[k])),
            ),
    ensures
        is_row(g, of, after, made_of(row, set, names, v, stay)),
{
    hide(is_row);
    let gets = Seq::new(names.len(), |k: int| at(row, have_at(k))->Int_0 > 0 || stay(names[k]));
    lemma_each_some(g, of, cols, row, names, v, gets);
    let full = each_some(row, names, v, gets);
    lemma_made_of(row, set, names, v, stay);
    let made = made_of(row, set, names, v, stay);
    assert(is_plain_row(full)) by {
        assert(is_row(g, of, after, full));
        reveal(is_row);
    }
    assert(row_alike(made, full)) by {
        assert forall|c: Text| #[trigger] is_read(c) implies cell(made, c) == cell(full, c) by {
            if columns_of(names).contains(c) {
                let k = choose|k: int|
                    0 <= k < columns_of(names).len() && columns_of(names)[k] == c;
                assert(c == column_of(names[k]));
                lemma_reads_itself(row, c);
                assert(gets[k] == (at(row, have_at(k))->Int_0 > 0 || stay(names[k])));
            }
        }
    }
    lemma_alike_row(g, of, after, full, made);
}

/// It is what `filled_all` gives of the row as the meaning has it.
#[verifier::spinoff_prover]
proof fn lemma_one_same(
    cols: Layout,
    after: Layout,
    names: Seq<Text>,
    v: Text,
    set: Seq<(Text, formal::Json)>,
    row: Record,
    was: Record,
    all: Seq<Record>,
    filled: Seq<Text>,
    stay: spec_fn(Text) -> bool,
)
    requires
        names.no_duplicates(),
        set.len() == names.len(),
        forall|k: int| 0 <= k < set.len() ==> (#[trigger] set[k]).0 == column_of(names[k]),
        forall|k: int| 0 <= k < names.len() ==> is_filled(cols, #[trigger] names[k]),
        row_alike(row, was),
        forall|k: int|
            0 <= k < names.len() ==> #[trigger] has_count(
                row,
                k,
                some_has(all, column_of(names[k])),
            ),
        all.contains(was),
        forall|k: int|
            0 <= k < names.len() ==> (cell(was, column_of(#[trigger] names[k])) is Missing <==> at(
                was,
                column_of(names[k]),
            ) is Missing),
        forall|n: Text| #[trigger]
            filled.contains(n) <==> names.contains(n) && (some_has(all, column_of(n)) || stay(n)),
    ensures
        same_row(after, made_of(row, set, names, v, stay), filled_all(cols, was, filled, v)),
{
    assert forall|i: int| 0 <= i < filled.len() implies is_filled(cols, #[trigger] filled[i]) by {
        assert(filled.contains(filled[i]));
        let k = choose|k: int| 0 <= k < names.len() && names[k] == filled[i];
        assert(is_filled(cols, names[k]));
    }
    lemma_filled_cells(cols, was, filled, v);
    lemma_made_of(row, set, names, v, stay);
    let (r, out) = (made_of(row, set, names, v, stay), filled_all(cols, was, filled, v));
    assert(is_read("$time"@) && is_read("$arrived"@));
    assert forall|c: Text| #[trigger] is_read(c) implies (cell(r, c) is Missing <==> cell(
        out,
        c,
    ) is Missing) && one(cell(r, c)) == one(cell(out, c)) by {
        assert(cell(row, c) == cell(was, c));
        lemma_one_twice(cell(was, c));
        if columns_of(names).contains(c) {
            let k = choose|k: int| 0 <= k < columns_of(names).len() && columns_of(names)[k] == c;
            let name = names[k];
            assert(c == column_of(name));
            lemma_reads_itself(row, c);
            lemma_reads_itself(was, c);
            assert(has_count(row, k, some_has(all, column_of(name))));
            let some = some_has(all, column_of(name)) || stay(name);
            assert(columns_of(filled).contains(c) <==> some) by {
                if some {
                    assert(names.contains(name));
                    assert(filled.contains(name));
                    let j = choose|j: int| 0 <= j < filled.len() && filled[j] == name;
                    assert(columns_of(filled)[j] == c);
                }
                if columns_of(filled).contains(c) {
                    let j = choose|j: int|
                        0 <= j < columns_of(filled).len() && columns_of(filled)[j] == c;
                    assert(filled.contains(filled[j]));
                    lemma_column_of(filled[j], name);
                }
            }
            if !some {
                let i = choose|i: int| 0 <= i < all.len() && all[i] == was;
                assert(at(all[i], column_of(name)) is Missing);
                assert(cell(was, column_of(names[k])) is Missing);
            }
        } else {
            assert(!columns_of(filled).contains(c)) by {
                if columns_of(filled).contains(c) {
                    let j = choose|j: int|
                        0 <= j < columns_of(filled).len() && columns_of(filled)[j] == c;
                    assert(filled.contains(filled[j]));
                    let k = choose|k: int| 0 <= k < names.len() && names[k] == filled[j];
                    assert(columns_of(names)[k] == c);
                }
            }
        }
    }
    assert forall|n: Text| !is_own(n) implies (#[trigger] cell(r, n) is Missing <==> cell(
        out,
        n,
    ) is Missing) && one(cell(r, n)) == one(cell(out, n)) by {
        assert(is_read(n));
    }
    lemma_same_row(after, r, out);
}

/// The stage has done what it promises.
#[verifier::spinoff_prover]
proof fn lemma_every(
    me: Lowering,
    from: Table,
    pin: Table,
    window: Table,
    to: Table,
    of: Stage,
    first: bool,
    names: Seq<Text>,
    v: Text,
    made: Seq<(String, Term)>,
    lost: Seq<Text>,
)
    requires
        of.does matches Does::Fill(Some(a)) && a@.len() == 0,
        v == fill_value(of),
        told_fill(cols_of(from), of, Seq::empty()),
        names.no_duplicates(),
        forall|n: Text| #[trigger] names.contains(n) <==> cols_of(from).known.contains_key(n),
        forall|k: int| 0 <= k < names.len() ==> is_filled(cols_of(from), #[trigger] names[k]),
        made.len() == names.len(),
        forall|k: int|
            0 <= k < made.len() ==> is_write(
                #[trigger] made[k],
                k,
                column_of(names[k]),
                v,
                cols_of(from),
                names[k],
                of.starts,
            ),
        pins(from, pin) || pin == from && runs_by_none(from.order, lost),
        lost.len() == 2 * names.len(),
        forall|k: int| 0 <= k < names.len() ==> #[trigger] lost[k] == column_of(names[k]),
        forall|k: int| 0 <= k < names.len() ==> #[trigger] lost[names.len() + k] == have_at(k),
        cols_of(window) == cols_of(pin),
        window.order == pin.order,
        forall|p: means::Plan| #[trigger]
            says_plan(window.plan.formal(), p) ==> is_counting(
                p,
                pin.plan.formal(),
                columns_of(names),
            ),
        cols_of(to) == texts_written(cols_of(from), names, false),
        to.order == window.order,
        maps(to.plan.formal(), window.plan.formal(), sets(made), None, no_names()),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    let cols = cols_of(from);
    if told_stage(cols, of) {
        assert(texts_written(cols, names, false) == texts_written(cols, known_names(cols), false))
            by {
            reveal(told_fill);
            lemma_all_known(cols, names);
        }
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, from, may) && reached(me.whole(), cols, of, may) implies flows(
            me,
            to,
            given(me.whole(), of, first, may),
        ) by {
            lemma_every_flow(me, from, pin, window, to, of, first, names, v, made, lost, may);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_every_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    window: Table,
    to: Table,
    of: Stage,
    first: bool,
    names: Seq<Text>,
    v: Text,
    made: Seq<(String, Term)>,
    lost: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        reached(me.whole(), cols_of(from), of, may),
        of.does matches Does::Fill(Some(a)) && a@.len() == 0,
        v == fill_value(of),
        told_fill(cols_of(from), of, Seq::empty()),
        names.no_duplicates(),
        forall|n: Text| #[trigger] names.contains(n) <==> cols_of(from).known.contains_key(n),
        forall|k: int| 0 <= k < names.len() ==> is_filled(cols_of(from), #[trigger] names[k]),
        made.len() == names.len(),
        forall|k: int|
            0 <= k < made.len() ==> is_write(
                #[trigger] made[k],
                k,
                column_of(names[k]),
                v,
                cols_of(from),
                names[k],
                of.starts,
            ),
        pins(from, pin) || pin == from && runs_by_none(from.order, lost),
        lost.len() == 2 * names.len(),
        forall|k: int| 0 <= k < names.len() ==> #[trigger] lost[k] == column_of(names[k]),
        forall|k: int| 0 <= k < names.len() ==> #[trigger] lost[names.len() + k] == have_at(k),
        cols_of(window) == cols_of(pin),
        window.order == pin.order,
        forall|p: means::Plan| #[trigger]
            says_plan(window.plan.formal(), p) ==> is_counting(
                p,
                pin.plan.formal(),
                columns_of(names),
            ),
        cols_of(to) == texts_written(cols_of(from), names, false),
        to.order == window.order,
        maps(to.plan.formal(), window.plan.formal(), sets(made), None, no_names()),
    ensures
        flows(me, to, given(me.whole(), of, first, may)),
{
    hide(command);
    hide(is_row);
    hide(texts_written);
    let (whole, cols, after) = (me.whole(), cols_of(from), cols_of(to));
    assert(cols.elements == Map::<Text, Text>::empty());
    let some = loosely(may);
    assert(flows(me, pin, some)) by {
        if pins(from, pin) {
            lemma_pinned_flow(me, from, pin, may);
        } else {
            assert forall|g: Ground, f: Flow| #[trigger]
                may(g, f) && rows_in(g, whole, f) implies some(g, f) by {
                assert(flow_alike(f, f)) by {
                    assert forall|i: int| 0 <= i < f.rows.len() implies row_alike(
                        #[trigger] f.rows[i],
                        f.rows[i],
                    ) by {
                        reveal(is_row);
                    }
                }
            }
            lemma_wider_flow(me, pin, may, some);
        }
    }
    assert(cols_of(pin) == cols);
    let places = columns_of(names);
    assert forall|i: int| 0 <= i < places.len() implies is_read(#[trigger] places[i]) by {
        lemma_column_of(names[i], names[i]);
    }
    lemma_keys_apart(from, pin, names, lost);
    lemma_counted_flow(me, pin, window, places, some);
    let counted = counted_may(cols, places, some);
    let set = sets(made);
    assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 == column_of(
        names[k],
    ) by {
        assert(is_write(made[k], k, column_of(names[k]), v, cols, names[k], of.starts));
    }
    let terms = made.map_values(|one: (String, Term)| one.1);
    let values = |g: Ground, row: Record|
        Seq::new(
            names.len(),
            |k: int|
                written(row, k, column_of(names[k]), v, stays_open(g.env, of.starts)(names[k])),
        );
    let row_of = |g: Ground, row: Record| made_of(row, set, names, v, stays_open(g.env, of.starts));
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, plans_of(me)) && is_row(ground(w), whole, cols, here.row) && is_among(
            counted,
            ground(w),
            cols,
            here.row,
        ) && 0 <= i < terms.len() implies #[trigger] worth(
        w,
        terms[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        let g = ground(w);
        let stay = stays_open(g.env, of.starts);
        let f = choose|f: Flow| #[trigger]
            counted(g, f) && f.cols == cols && f.rows.contains(here.row);
        let j = choose|j: int| 0 <= j < f.rows.len() && f.rows[j] == here.row;
        let was = choose|was: Flow| #[trigger]
            some(g, was) && was.cols == cols && f.cols == cols && f.rows.len() == was.rows.len()
                && forall|i: int|
                0 <= i < f.rows.len() ==> counted_row(
                    was.rows,
                    places,
                    was.rows[i],
                    #[trigger] f.rows[i],
                );
        assert(counted_row(was.rows, places, was.rows[j], f.rows[j]));
        assert(has_count(here.row, i, some_has(was.rows, places[i])));
        assert(is_counted(here.row, i));
        assert(is_write(made[i], i, column_of(names[i]), v, cols, names[i], of.starts));
        assert(is_filled(cols, names[i]));
        assert(!meaning_time(cols, names[i]));
        assert(worth(
            w,
            made[i].1,
            here,
            written(here.row, i, column_of(names[i]), v, stay(names[i])),
        ));
    }
    assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).1
        == terms[i].formal() by {}
    assert forall|g: Ground, row: Record| #[trigger]
        row_of(g, row) == made_row(row, set, None, no_names(), values(g, row)) by {}
    lemma_maps_made(me, window, to, counted, terms, set, None, no_names(), values, row_of);
    assert forall|g: Ground, row: Record| is_given(me, window, counted, g, row) implies is_row(
        g,
        whole,
        after,
        #[trigger] row_of(g, row),
    ) by {
        assert(is_row(g, whole, cols, row) && is_among(counted, g, cols, row));
        let f = choose|f: Flow| #[trigger] counted(g, f) && f.cols == cols && f.rows.contains(row);
        let j = choose|j: int| 0 <= j < f.rows.len() && f.rows[j] == row;
        let was = choose|was: Flow| #[trigger]
            some(g, was) && was.cols == cols && f.cols == cols && f.rows.len() == was.rows.len()
                && forall|i: int|
                0 <= i < f.rows.len() ==> counted_row(
                    was.rows,
                    places,
                    was.rows[i],
                    #[trigger] f.rows[i],
                );
        assert(counted_row(was.rows, places, was.rows[j], f.rows[j]));
        assert forall|k: int| 0 <= k < names.len() implies #[trigger] has_count(
            row,
            k,
            some_has(was.rows, column_of(names[k])),
        ) by {
            assert(has_count(row, k, some_has(was.rows, places[k])));
        }
        assert(is_plain_row(row));
        lemma_one_made(
            g,
            whole,
            cols,
            after,
            names,
            v,
            set,
            row,
            was.rows[j],
            was.rows,
            stays_open(g.env, of.starts),
        );
    }
    let more = given(whole, of, first, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        counted(g, f) && f.cols == cols && is_run(me, g) && rows_in(g, whole, f) implies more(
        g,
        made_flow(g, row_of, after, f),
    ) by {
        let loose = choose|was: Flow| #[trigger]
            some(g, was) && was.cols == cols && f.cols == cols && f.rows.len() == was.rows.len()
                && forall|i: int|
                0 <= i < f.rows.len() ==> counted_row(
                    was.rows,
                    places,
                    was.rows[i],
                    #[trigger] f.rows[i],
                );
        let was = choose|was: Flow| #[trigger] may(g, was) && flow_alike(loose, was);
        let r = made_flow(g, row_of, after, f);
        assert forall|i: int| 0 <= i < r.rows.len() implies every_in_reach(
            cols,
            #[trigger] was.rows[i],
        ) by {
            assert(may(g, was));
            assert(in_reach(asks_of(g, whole), cols, of, was.rows[i]));
        }
        assert forall|filled: Seq<Text>, i: int|
            0 <= i < r.rows.len() && (forall|n: Text| #[trigger]
                filled.contains(n) <==> names.contains(n) && (some_has(was.rows, column_of(n))
                    || stays_open(g.env, of.starts)(n))) implies same_row(
            after,
            r.rows[i],
            #[trigger] filled_all(cols, was.rows[i], filled, v),
        ) by {
            assert(counted_row(loose.rows, places, loose.rows[i], f.rows[i]));
            assert(row_alike(loose.rows[i], was.rows[i]));
            assert(row_alike(f.rows[i], was.rows[i]));
            assert forall|k: int| 0 <= k < names.len() implies #[trigger] has_count(
                f.rows[i],
                k,
                some_has(was.rows, column_of(names[k])),
            ) by {
                assert(has_count(f.rows[i], k, some_has(loose.rows, places[k])));
                lemma_column_of(names[k], names[k]);
                lemma_some_alike(loose.rows, was.rows, column_of(names[k]));
            }
            assert(was.rows.contains(was.rows[i]));
            assert(every_in_reach(cols, was.rows[i]));
            assert forall|k: int| 0 <= k < names.len() implies (cell(
                was.rows[i],
                column_of(#[trigger] names[k]),
            ) is Missing <==> at(was.rows[i], column_of(names[k])) is Missing) by {
                assert(names.contains(names[k]));
                assert(cols.known.contains_key(names[k]));
            }
            lemma_one_same(
                cols,
                after,
                names,
                v,
                set,
                f.rows[i],
                was.rows[i],
                was.rows,
                filled,
                stays_open(g.env, of.starts),
            );
        }
        lemma_every_command(asks_of(g, whole), of, first, names, v, was, r);
        assert(may(g, was));
    }
    lemma_mapped_keys(from, pin, names, lost, v, set);
    match window.order {
        Running::By(keys) => {
            assert forall|g: Ground, row: Record, k: int, n: Text|
                is_given(me, window, counted, g, row) && 0 <= k < keys@.len() && names_field(
                    (#[trigger] keys@[k]).0.formal(),
                    n,
                ) implies column_at(Value::Map(#[trigger] row_of(g, row)), n)
                == #[trigger] column_at(Value::Map(row), n) by {
                assert(!columns_of(names).contains(n));
                assert(is_row(g, whole, cols, row) && is_among(counted, g, cols, row));
                assert(is_plain_row(row)) by {
                    reveal(is_row);
                }
                lemma_made_of(row, set, names, v, stays_open(g.env, of.starts));
                lemma_reads_itself(row, n);
                lemma_reads_itself(row_of(g, row), n);
            }
        },
        _ => {},
    }
    lemma_mapped_flow(me, window, to, row_of, counted, more);
}

/// Rows that are alike have the same columns that have a value.
proof fn lemma_some_alike(a: Seq<Record>, b: Seq<Record>, place: Text)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> row_alike(#[trigger] a[i], b[i]),
        is_read(place),
    ensures
        some_has(a, place) == some_has(b, place),
{
    assert forall|i: int| 0 <= i < a.len() implies at(#[trigger] a[i], place) == at(
        b[i],
        place,
    ) by {
        assert(row_alike(a[i], b[i]));
        assert(cell(a[i], place) == cell(b[i], place));
        lemma_reads_itself(a[i], place);
        lemma_reads_itself(b[i], place);
    }
    if some_has(a, place) {
        let i = choose|i: int| 0 <= i < a.len() && !(at(#[trigger] a[i], place) is Missing);
        assert(at(b[i], place) == at(a[i], place));
    }
    if some_has(b, place) {
        let i = choose|i: int| 0 <= i < b.len() && !(at(#[trigger] b[i], place) is Missing);
        assert(at(a[i], place) == at(b[i], place));
    }
}

/// No key of the order of the pinned table names a count.
proof fn lemma_keys_apart(from: Table, pin: Table, names: Seq<Text>, lost: Seq<Text>)
    requires
        pins(from, pin) || pin == from && runs_by_none(from.order, lost),
        lost.len() == 2 * names.len(),
        forall|k: int| 0 <= k < names.len() ==> #[trigger] lost[names.len() + k] == have_at(k),
    ensures
        pin.order matches Running::By(keys) ==> forall|k: int, i: int|
            0 <= k < keys@.len() && 0 <= i < columns_of(names).len() ==> !names_field(
                (#[trigger] keys@[k]).0.formal(),
                #[trigger] have_at(i),
            ),
{
    if let Running::By(keys) = pin.order {
        assert forall|k: int, i: int|
            0 <= k < keys@.len() && 0 <= i < columns_of(names).len() implies !names_field(
            (#[trigger] keys@[k]).0.formal(),
            #[trigger] have_at(i),
        ) by {
            if pins(from, pin) {
                assert(keys@[k].0.formal() == field_json(order_name(k)));
                lemma_field_json(order_name(k));
                reveal_strlit("$order");
                reveal_strlit("$have");
                assert(order_name(k)[1] == 'o');
                assert(have_at(i)[1] == 'h');
            } else {
                assert(lost[names.len() + i] == have_at(i));
            }
        }
    }
}

/// Nor a column that is written.
proof fn lemma_mapped_keys(
    from: Table,
    pin: Table,
    names: Seq<Text>,
    lost: Seq<Text>,
    v: Text,
    set: Seq<(Text, formal::Json)>,
)
    requires
        pins(from, pin) || pin == from && runs_by_none(from.order, lost),
        lost.len() == 2 * names.len(),
        forall|k: int| 0 <= k < names.len() ==> #[trigger] lost[k] == column_of(names[k]),
    ensures
        pin.order matches Running::By(keys) ==> forall|k: int, n: Text|
            0 <= k < keys@.len() && names_field((#[trigger] keys@[k]).0.formal(), n) ==> !(
            #[trigger] columns_of(names).contains(n)),
{
    if let Running::By(keys) = pin.order {
        assert forall|k: int, n: Text|
            0 <= k < keys@.len() && names_field((#[trigger] keys@[k]).0.formal(), n) implies !(
        #[trigger] columns_of(names).contains(n)) by {
            if columns_of(names).contains(n) {
                let i = choose|i: int|
                    0 <= i < columns_of(names).len() && columns_of(names)[i] == n;
                lemma_column_of(names[i], names[i]);
                if pins(from, pin) {
                    lemma_pinned_keys(from, pin);
                } else {
                    assert(lost[i] == n);
                }
            }
        }
    }
}

/// The names of every known column, in whatever order, are written as the command says.
#[verifier::spinoff_prover]
proof fn lemma_all_known(cols: Layout, names: Seq<Text>)
    requires
        is_every(cols),
        cols.elements == Map::<Text, Text>::empty(),
        forall|n: Text| #[trigger] names.contains(n) <==> cols.known.contains_key(n),
        forall|k: int| 0 <= k < names.len() ==> is_filled(cols, #[trigger] names[k]),
    ensures
        texts_written(cols, names, false) == texts_written(cols, known_names(cols), false),
{
    hide(texts_written);
    let all = known_names(cols);
    assert forall|n: Text| #[trigger] all.contains(n) <==> names.contains(n) by {
        cols.known.dom().lemma_to_seq_to_set_id();
        assert(all.to_set().contains(n) <==> cols.known.dom().contains(n));
    }
    assert forall|k: int| 0 <= k < all.len() implies is_filled(cols, #[trigger] all[k])
        && cols.known.contains_key(all[k]) by {
        assert(all.contains(all[k]));
        let j = choose|j: int| 0 <= j < names.len() && names[j] == all[k];
        assert(is_filled(cols, names[j]));
    }
    assert forall|k: int| 0 <= k < names.len() implies cols.known.contains_key(
        #[trigger] names[k],
    ) by {
        assert(names.contains(names[k]));
    }
    lemma_texts_written(cols, names);
    lemma_texts_written(cols, all);
    assert(all_texted(cols, names).known =~= all_texted(cols, all).known);
}

#[verifier::spinoff_prover]
proof fn lemma_every_command(
    s: super::meaning::stages::Searched,
    of: Stage,
    first: bool,
    names: Seq<Text>,
    v: Text,
    before: Flow,
    after: Flow,
)
    requires
        of.does matches Does::Fill(Some(a)) && a@.len() == 0,
        v == fill_value(of),
        told_fill(before.cols, of, Seq::empty()),
        before.cols.elements == Map::<Text, Text>::empty(),
        names.no_duplicates(),
        forall|n: Text| #[trigger] names.contains(n) <==> before.cols.known.contains_key(n),
        forall|k: int| 0 <= k < names.len() ==> is_filled(before.cols, #[trigger] names[k]),
        after.cols == texts_written(before.cols, names, false),
        after.rows.len() == before.rows.len(),
        forall|filled: Seq<Text>, i: int|
            0 <= i < after.rows.len() && (forall|n: Text| #[trigger]
                filled.contains(n) <==> names.contains(n) && (some_has(before.rows, column_of(n))
                    || stays_open(s.env, of.starts)(n))) ==> same_row(
                after.cols,
                after.rows[i],
                #[trigger] filled_all(before.cols, before.rows[i], filled, v),
            ),
    ensures
        command(s, of, first, before, after),
{
    hide(filled_all);
    hide(same_row);
    hide(texts_written);
    reveal(told_fill);
    let cols = before.cols;
    assert(is_every(cols));
    let all = known_names(cols);
    lemma_all_known(cols, names);
    assert forall|n: Text| #[trigger] all.contains(n) <==> names.contains(n) by {
        cols.known.dom().lemma_to_seq_to_set_id();
        assert(all.to_set().contains(n) <==> cols.known.dom().contains(n));
    }
    if let Does::Fill(a) = of.does {
        let listed = a->0;
        let filled = columns_filled(s, of, cols, all, listed@.len() > 0, before.rows);
        assert forall|n: Text| #[trigger]
            filled.contains(n) <==> names.contains(n) && (some_has(before.rows, column_of(n))
                || stays_open(s.env, of.starts)(n)) by {
            broadcast use vstd::seq_lib::group_filter_ensures;

            let there = |name: Text|
                listed@.len() > 0 || rows::has_column(
                    s,
                    of,
                    "fillnull"@,
                    before.rows,
                    place_of(cols, name),
                    name,
                );
            assert(filled =~= all.filter(there));
            if all.contains(n) {
                assert(is_every(cols));
                let k = choose|k: int| 0 <= k < all.len() && all[k] == n;
                assert(is_filled(cols, all[k]));
                assert(place_of(cols, n) == column_of(n));
                if there(n) {
                    assert(there(all[k]));
                    assert(all.filter(there).contains(all[k]));
                }
            }
            if filled.contains(n) {
                all.lemma_filter_contains_rev(there, n);
                let j = choose|j: int| 0 <= j < filled.len() && filled[j] == n;
                assert(there(all.filter(there)[j]));
            }
        }
        let each = |row: Record| filled_all(cols, row, filled, v);
        assert(same_rows(after.cols, after.rows, before.rows.map_values(each))) by {
            assert forall|i: int| 0 <= i < after.rows.len() implies same_row(
                after.cols,
                #[trigger] after.rows[i],
                before.rows.map_values(each)[i],
            ) by {
                assert(same_row(
                    after.cols,
                    after.rows[i],
                    filled_all(cols, before.rows[i], filled, v),
                ));
            }
        }
        assert forall|i: int| 0 <= i < all.len() implies !starred(#[trigger] all[i]) && all[i]
            != "_time"@ && writable(cols, all[i]) by {
            assert(all.contains(all[i]));
            let j = choose|j: int| 0 <= j < names.len() && names[j] == all[i];
            assert(is_filled(cols, names[j]));
        }
        assert(rows::fillnull_command(s, of, a, first, before, after));
    }
}

} // verus!
