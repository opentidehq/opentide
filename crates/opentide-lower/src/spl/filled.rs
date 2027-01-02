//! `fillnull` of the fields that it names: a text in each that a row lacks.
//!
//! What is proved: the table has the rows that `filled_all` gives, and the columns that
//! `texts_written` does.
//!
//! Left out of what is said, by name ([`told_fill`]):
//! - `fillnull` without names where the table may have a column that is not known, or one of its
//!   columns is one of those below (`filled_all` proves the rest);
//! - a pattern, `_time`, and a column of times, of which the meaning says nothing;
//! - `_indextime` after a stage that left the rows without the event's own.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, column as column_at, one, own as is_own, with,
};
use vstd::prelude::*;

use super::Lowering;
use super::assigned::has_char;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_put, lemma_reads_itself,
    lemma_same_row, lemma_written,
};
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
use super::expression::choose::or_else;
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, is_among, is_given, is_row, is_run, lemma_goes_on_itself,
    lemma_mapped_flow, lemma_wider_flow, made_flow, names, names_field, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_all_stay, lemma_made_row, lemma_maps, lemma_maps_made, made_row, maps, no_names, sets,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{
    self, at, fill_value, filled as filled_one, filled_all, option, options_in, same_row,
    same_rows, starred, texts_written, with_text, writable,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, command};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, can_hold, column_of, is_arrival, known_of, place_of};
#[cfg(verus_keep_ghost)]
use super::names::lemma_one_text;
use super::pins::pinned;
#[cfg(verus_keep_ghost)]
use super::pins::{
    flow_alike, is_held, is_read, lemma_alike_row, lemma_pinned_flow, lemma_pinned_keys,
    lemma_set_row, loosely, pins, row_alike, runs_by_none, set_layout,
};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::Stage;
#[cfg(verus_keep_ghost)]
use super::renamed::lemma_known_held;
#[cfg(verus_keep_ghost)]
use super::staged::{given, stage_said, told_stage};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
#[cfg(verus_keep_ghost)]
use super::table::Running;
use super::table::{Column, Kind, Table, own};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

// ---- What is said
/// Whether something is said of a `fillnull` of these names.
#[verifier::opaque]
pub(in crate::spl) open spec fn told_fill(cols: Layout, of: Stage, names: Seq<Text>) -> bool {
    &&& options_in(of, seq!["value"@])
    &&& names.len() == 0 ==> is_every(cols)
    &&& forall|i: int| 0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i])
}

/// Whether every column of a table is one that is filled, where none is named: the table has no
/// column but those that are known, and one of them.
pub(in crate::spl) open spec fn is_every(cols: Layout) -> bool {
    &&& cols.closed
    &&& exists|name: Text| #[trigger] cols.known.contains_key(name)
    &&& forall|name: Text| #[trigger] cols.known.contains_key(name) ==> is_filled(cols, name)
}

/// Whether a name is one of a field that is filled.
pub(in crate::spl) open spec fn is_filled(cols: Layout, name: Text) -> bool {
    &&& name.len() > 0
    &&& !starred(name)
    &&& name != "_time"@
    &&& writable(cols, name)
    &&& !(cols.arrival && name == "_indextime"@)
}

/// Whether each of some names is.
pub(in crate::spl) open spec fn are_filled_in(cols: Layout, names: Seq<Text>) -> bool {
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& forall|i: int| 0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i])
}

/// Whether a row is another one with the text in each of these fields that it lacks.
pub(in crate::spl) open spec fn refill_row(
    names: Seq<Text>,
    v: Text,
    was: Record,
    r: Record,
) -> bool {
    &&& is_plain_row(was)
    &&& is_plain_row(r)
    &&& forall|c: Text| #[trigger]
        is_read(c) ==> cell(r, c) == if columns_of(names).contains(c) {
            or_text(one(cell(was, c)), v)
        } else {
            cell(was, c)
        }
}

/// The tables that are allowed, with these fields filled.
pub(in crate::spl) open spec fn refills(
    cols: Layout,
    names: Seq<Text>,
    v: Text,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|was: Flow| #[trigger]
            may(g, was) && was.cols == cols && f.cols == texts_written(cols, names, false)
                && f.rows.len() == was.rows.len() && forall|i: int|
                0 <= i < f.rows.len() ==> refill_row(names, v, was.rows[i], #[trigger] f.rows[i])
}

/// A value, or the text where it is none.
pub open spec fn or_text(a: Value, v: Text) -> Value {
    if a is Missing {
        Value::Str(v)
    } else {
        a
    }
}

/// The names of the columns of some fields.
pub open spec fn columns_of(names: Seq<Text>) -> Seq<Text> {
    names.map_values(|name: Text| column_of(name))
}

/// What is said of a table with some columns filled: `set` are the columns that are written, each
/// once, to `terms`.
pub(in crate::spl) open spec fn filled_from(
    table: Table,
    pin: Table,
    names: Seq<Text>,
    v: Text,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    r: Table,
) -> bool {
    &&& pins(table, pin) || pin == table && runs_by_none(table.order, columns_of(names))
    &&& cols_of(r) == texts_written(cols_of(table), names, false)
    &&& r.order == pin.order
    &&& maps(r.plan.formal(), pin.plan.formal(), set, None, no_names())
    &&& writes(names, v, terms, set)
}

/// Whether these are the columns to write, and their terms.
pub(in crate::spl) open spec fn writes(
    names: Seq<Text>,
    v: Text,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
) -> bool {
    &&& terms.len() == set.len()
    &&& forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).1 == terms[i].formal()
    &&& forall|i: int, j: int|
        0 <= i < j < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[j]).0
    &&& forall|c: Text| #[trigger]
        columns_of(names).contains(c) <==> exists|i: int|
            0 <= i < set.len() && (#[trigger] set[i]).0 == c
    &&& forall|i: int, w: World, here: Scope|
        0 <= i < set.len() ==> #[trigger] worth(
            w,
            terms[i],
            here,
            or_text(one(column_at(Value::Map(here.row), set[i].0)), v),
        )
}

} // verus!

// ---- The code
/// What `value=` says, and `0` where it is not written. None where another option is written, or
/// this one twice.
#[verus_spec(r =>
    ensures
        match r {
            Some(v) => options_in(*of, seq!["value"@]) && v@ == fill_value(*of),
            None => !options_in(*of, seq!["value"@]),
        },
)]
fn value_said(of: &Stage) -> Option<&str> {
    proof! {
        let names = seq!["value"@];
        assert(names[0] == "value"@);
        assert(names.contains("value"@));
        if of.options@.len() > 1 && options_in(*of, names) {
            assert(of.options@[0].name@ == "value"@ && of.options@[1].name@ == "value"@);
        }
    }
    match of.options.as_slice() {
        [] => Some("0"),
        [only] if !only.joins && only.name.as_str() == "value" => {
            proof! { assert(of.options@[0] == *only); }
            Some(only.value.as_str())
        }
        _ => {
            proof! {
                if of.options@.len() == 1 && options_in(*of, seq!["value"@]) {
                    let o = of.options@[0];
                    assert(!o.joins && o.name@ == "value"@);
                }
            }
            None
        }
    }
}

/// Whether every name is one of a field that is filled, and there is one.
#[verus_spec(r =>
    ensures
        !r ==> !(names@.len() > 0 && forall|i: int| 0 <= i < names@.len() ==> is_filled(cols_of(*table), #[trigger] texts_of(names@)[i])),
        r ==> names@.len() > 0,
)]
fn are_filled(names: &[String], table: &Table) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! { assert(texts_of(names@)[i as int] == name@); }
        if super::time::characters(name).is_empty()
            || has_char(name, '*')
            || name == "_time"
            || matches!(table.column(name).kind, Kind::Time)
        {
            return false;
        }
        i += 1;
    }
    !names.is_empty()
}

/// What is known of a column that may be given a text.
#[verus_spec(r => ensures r == with_text(of, false))]
fn texted(of: Column) -> Column {
    let kind = if matches!(of.kind, Kind::Str) {
        Kind::Str
    } else {
        Kind::Text
    };
    Column {
        kind,
        list: of.list,
        evaluated: of.evaluated,
    }
}

/// The columns to write: each field that is named, once.
#[verus_spec(r =>
    ensures
        writes(texts_of(names@), value@, r@.map_values(|one: (String, Term)| one.1), sets(r@)),
)]
fn written(names: &[String], value: &str) -> Vec<(String, Term)> {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost all = texts_of(names@); }
    proof! { assert(columns_of(all.take(0)) =~= Seq::<Text>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == texts_of(names@),
            writes(all.take(i as int), value@, set@.map_values(|one: (String, Term)| one.1), sets(set@)),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = own(names[i].as_str());
        proof_decl! { let ghost before = set@; }
        let there = is_set(set.as_slice(), &name);
        if !there {
            let read = super::table::read_column(&name);
            let text = Term::text(value);
            proof_decl! { let ghost (one, other) = (read, text); }
            let term = or_else(read, text);
            proof_decl! { let ghost made = term; }
            set.push((name, term));
            proof! {
                assert(set@.drop_last() =~= before);
                lemma_one_written(all, i as int, value@, before, set@, one, other, made);
            }
        }
        proof! {
            if there {
                lemma_written_already(all, i as int, value@, before);
            }
        }
        i += 1;
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    set
}

/// Whether a column is written.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < sets(set@).len() && (#[trigger] sets(set@)[i]).0 == name@,
)]
pub(super) fn is_set(set: &[(String, Term)], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= set@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] sets(set@)[k]).0 != name@,
        decreases set@.len() - i,
    ))]
    while i < set.len() {
        proof! { assert(sets(set@)[i as int].0 == set@[i as int].0@); }
        if set[i].0.as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// The columns of some fields.
#[verus_spec(r => ensures texts_of(r@) == columns_of(texts_of(names@)))]
pub(super) fn own_all(names: &[String]) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] r@[k])@ == column_of(names@[k]@),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        r.push(own(names[i].as_str()));
        i += 1;
    }
    proof! { assert(texts_of(r@) =~= columns_of(texts_of(names@))); }
    r
}

/// What is known of the columns once the fields are filled.
#[verus_spec(r =>
    ensures
        r.plan == table.plan && r.order == table.order,
        (forall|i: int| 0 <= i < names@.len() ==> is_filled(cols_of(table), #[trigger] texts_of(names@)[i]))
            ==> cols_of(r) == texts_written(cols_of(table), texts_of(names@), false),
)]
pub(super) fn known(table: Table, names: &[String]) -> Table {
    proof_decl! { let ghost (from, all) = (table, texts_of(names@)); }
    proof_decl! { let ghost so = forall|i: int| 0 <= i < all.len() ==> is_filled(cols_of(from), #[trigger] all[i]); }
    let mut table = table;
    let mut i = 0;
    proof! { assert(all.skip(0) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all == texts_of(names@),
            table.plan == from.plan && table.order == from.order,
            so ==> {
                &&& texts_written(cols_of(table), all.skip(i as int), false) == texts_written(cols_of(from), all, false)
                &&& forall|k: int| 0 <= k < all.len() ==> is_filled(cols_of(table), #[trigger] all[k])
            },
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof_decl! { let ghost before = cols_of(table); }
        let column = texted(table.column(name));
        table.set(name, column);
        proof! {
            assert(all[i as int] == name@);
            assert(all.skip(i as int).skip(1) =~= all.skip(i + 1));
            assert(all.skip(i as int)[0] == name@);
            if so {
                assert(is_filled(before, name@));
                assert(cols_of(table) == next_layout(before, name@));
                assert forall|k: int| 0 <= k < all.len() implies is_filled(cols_of(table), #[trigger] all[k]) by {
                    lemma_still_filled(before, name@, all[k]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(all.skip(all.len() as int) =~= Seq::<Text>::empty()); }
    table
}

/// A `fillnull` of names.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => (forall|m: Lowering| #[trigger] carries(m, table, m, to)) && (me.speaks_spl() ==> forall|m: Lowering, first: bool| #![trigger stage_said(m, table, m, to, *of, first)]
                (of.does matches Does::Fill(Some(all)) && all@ == names@) ==> stage_said(m, table, m, to, *of, first)),
            Err(from) => from == table && !told_fill(cols_of(table), *of, texts_of(names@)),
        },
)]
pub(super) fn filled(
    me: &Lowering<'_>,
    of: &Stage,
    names: &[String],
    table: Table,
) -> Result<Table, Table> {
    let Some(value) = value_said(of) else {
        proof! { reveal(told_fill); }
        return Err(table);
    };
    if names.is_empty() {
        proof! { assert(texts_of(names@) =~= Seq::<Text>::empty()); }
        return super::filled_all::every(me, of, value, table);
    }
    if !are_filled(names, &table) {
        proof! { reveal(told_fill); }
        return Err(table);
    }
    proof_decl! { let ghost (from, all) = (table, texts_of(names@)); }
    let r = refilled(names, value, table);
    proof! {
        let (pinned, terms, set) = choose|pin: Table, terms: Seq<Term>, set: Seq<(Text, formal::Json)>| are_filled_in(cols_of(from), all) ==> #[trigger] filled_from(from, pin, all, value@, terms, set, r);
        if told_fill(cols_of(from), *of, all) {
            reveal(told_fill);
            assert(filled_from(from, pinned, all, value@, terms, set, r));
        }
        assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, r, *of, first)]
            (of.does matches Does::Fill(Some(all)) && all@ == names@) implies stage_said(me, from, me, r, *of, first) by {
            lemma_fill(me, from, pinned, r, *of, first, all, value@, terms, set);
        }
    }
    Ok(r)
}

/// The table with a text in each of some fields that a row lacks.
#[verus_spec(r =>
    ensures
        forall|me: Lowering| #[trigger] carries(me, table, me, r),
        are_filled_in(cols_of(table), texts_of(names@)) ==> {
            &&& cols_of(r) == texts_written(cols_of(table), texts_of(names@), false)
            &&& table.order is By ==> r.order is By
            &&& exists|pin: Table, terms: Seq<Term>, set: Seq<(Text, formal::Json)>| #[trigger] filled_from(table, pin, texts_of(names@), value@, terms, set, r)
            &&& forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #![trigger flows(me, table, may)]
                flows(me, table, may) ==> flows(me, r, refills(cols_of(table), texts_of(names@), value@, may))
        },
)]
pub(super) fn refilled(names: &[String], value: &str, table: Table) -> Table {
    proof_decl! { let ghost (from, all) = (table, texts_of(names@)); }
    let lost = own_all(names);
    let pin = pinned(table, lost.as_slice());
    proof_decl! { let ghost pinned = pin; }
    let set = written(names, value);
    proof_decl! { let ghost made = set@; }
    let to = known(pin, names);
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
        lemma_maps(r.plan.formal(), pinned.plan.formal(), made);
        assert forall|me: Lowering| #[trigger] carries(me, from, me, r) by {
            lemma_goes_on_itself(me);
            super::stopped::lemma_carries_through(me, from, pinned, me, r);
        }
        let terms = made.map_values(|one: (String, Term)| one.1);
        if are_filled_in(cols_of(from), all) {
            assert(filled_from(from, pinned, all, value@, terms, sets(made), r));
            assert forall|me: Lowering, may: spec_fn(Ground, Flow) -> bool| #![trigger flows(me, from, may)]
                flows(me, from, may) implies flows(me, r, refills(cols_of(from), all, value@, may)) by {
                lemma_filled_flow(me, from, pinned, r, all, value@, terms, sets(made), may);
            }
        }
    }
    r
}

verus! {

// ---- What is written
/// What is known of the columns after one name.
pub(in crate::spl) open spec fn next_layout(cols: Layout, name: Text) -> Layout {
    Layout { known: cols.known.insert(name, with_text(known_of(cols, name), false)), ..cols }
}

pub(in crate::spl) proof fn lemma_still_filled(cols: Layout, name: Text, other: Text)
    requires
        is_filled(cols, name),
        is_filled(cols, other),
    ensures
        is_filled(next_layout(cols, name), other),
{
}

/// One column more.
#[verifier::spinoff_prover]
proof fn lemma_one_written(
    all: Seq<Text>,
    i: int,
    v: Text,
    before: Seq<(String, Term)>,
    after: Seq<(String, Term)>,
    one_term: Term,
    other: Term,
    made: Term,
)
    requires
        0 <= i < all.len(),
        writes(all.take(i), v, before.map_values(|one: (String, Term)| one.1), sets(before)),
        after.len() == before.len() + 1,
        after.drop_last() == before,
        after.last().0@ == column_of(all[i]),
        after.last().1 == made,
        forall|k: int|
            0 <= k < sets(before).len() ==> (#[trigger] sets(before)[k]).0 != column_of(all[i]),
        super::table::reads(one_term, column_of(all[i])),
        forall|x: opentide_semantics::module::Term| #[trigger]
            crate::made::says_term(other.formal(), x) ==> x
                == opentide_semantics::module::Term::Const(Value::Str(v)),
        forall|w: World, at: Scope, a: Value, b: Value|
            #![trigger worth(w, one_term, at, a), worth(w, other, at, b)]
            worth(w, one_term, at, a) && worth(w, other, at, b) ==> worth(
                w,
                made,
                at,
                if a is Missing {
                    b
                } else {
                    a
                },
            ),
    ensures
        writes(all.take(i + 1), v, after.map_values(|one: (String, Term)| one.1), sets(after)),
{
    let (terms, set) = (after.map_values(|one: (String, Term)| one.1), sets(after));
    let (less, old) = (before.map_values(|one: (String, Term)| one.1), sets(before));
    let n = old.len();
    assert forall|k: int| 0 <= k < n implies #[trigger] set[k] == old[k] && terms[k] == less[k] by {
        assert(after.drop_last()[k] == after[k]);
    }
    assert(set[n as int].0 == column_of(all[i]) && terms[n as int] == made);
    assert forall|c: Text| #[trigger]
        columns_of(all.take(i + 1)).contains(c) <==> exists|k: int|
            0 <= k < set.len() && (#[trigger] set[k]).0 == c by {
        lemma_columns_more(all, i, c);
        if exists|k: int| 0 <= k < old.len() && (#[trigger] old[k]).0 == c {
            let k = choose|k: int| 0 <= k < old.len() && (#[trigger] old[k]).0 == c;
            assert(set[k].0 == c);
        }
        if exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == c {
            let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == c;
            if k < n {
                assert(old[k].0 == c);
            }
        }
    }
    assert forall|k: int, w: World, here: Scope| 0 <= k < set.len() implies #[trigger] worth(
        w,
        terms[k],
        here,
        or_text(one(column_at(Value::Map(here.row), set[k].0)), v),
    ) by {
        if k < n {
            assert(worth(
                w,
                less[k],
                here,
                or_text(one(column_at(Value::Map(here.row), old[k].0)), v),
            ));
        } else {
            crate::told::lemma_text_worth(w, other, here, v);
            assert(worth(
                w,
                one_term,
                here,
                one(column_at(Value::Map(here.row), column_of(all[i]))),
            ));
        }
    }
}

proof fn lemma_columns_more(all: Seq<Text>, i: int, c: Text)
    requires
        0 <= i < all.len(),
    ensures
        columns_of(all.take(i + 1)).contains(c) <==> columns_of(all.take(i)).contains(c) || c
            == column_of(all[i]),
{
    let (x, y) = (columns_of(all.take(i)), columns_of(all.take(i + 1)));
    assert(y =~= x.push(column_of(all[i])));
    if x.contains(c) {
        let k = choose|k: int| 0 <= k < x.len() && x[k] == c;
        assert(y[k] == c);
    }
    assert(y[i] == column_of(all[i]));
}

/// A field that is named again is written once.
proof fn lemma_written_already(all: Seq<Text>, i: int, v: Text, set: Seq<(String, Term)>)
    requires
        0 <= i < all.len(),
        writes(all.take(i), v, set.map_values(|one: (String, Term)| one.1), sets(set)),
        exists|k: int| 0 <= k < sets(set).len() && (#[trigger] sets(set)[k]).0 == column_of(all[i]),
    ensures
        writes(all.take(i + 1), v, set.map_values(|one: (String, Term)| one.1), sets(set)),
{
    assert forall|c: Text| #[trigger]
        columns_of(all.take(i + 1)).contains(c) <==> exists|k: int|
            0 <= k < sets(set).len() && (#[trigger] sets(set)[k]).0 == c by {
        lemma_columns_more(all, i, c);
    }
}

// ---- One row
/// A row with each of some fields written: its value, or the text.
spec fn each_filled(row: Record, names: Seq<Text>, v: Text) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        let c = column_of(names[0]);
        each_filled(with(row, c, or_text(one(cell(row, c)), v)), names.skip(1), v)
    }
}

/// It is one that an expression may be asked of, and what stands in it.
#[verifier::spinoff_prover]
proof fn lemma_each_filled(
    g: Ground,
    of: Whole,
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    v: Text,
)
    requires
        is_row(g, of, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        forall|i: int| 0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i]),
    ensures
        is_row(g, of, texts_written(cols, names, false), each_filled(row, names, v)),
        forall|c: Text| #[trigger]
            cell(each_filled(row, names, v), c) == if columns_of(names).contains(c) {
                or_text(one(cell(row, c)), v)
            } else {
                cell(row, c)
            },
    decreases names.len(),
{
    if names.len() > 0 {
        let (name, rest) = (names[0], names.skip(1));
        let c = column_of(name);
        let was = one(cell(row, c));
        let value = or_text(was, v);
        let column = with_text(known_of(cols, name), false);
        let next = next_layout(cols, name);
        assert(is_filled(cols, names[0]));
        assert(place_of(cols, name) == c);
        lemma_known_held(g, of, cols, row, name);
        assert(is_held(column, value)) by {
            assert(can_hold(known_of(cols, name), was));
            if was is Missing {
                assert(opentide_semantics::value::listed(value) =~= seq![value]);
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
        lemma_each_filled(g, of, next, one_more, rest, v);
        assert forall|n: Text| #[trigger]
            cell(each_filled(row, names, v), n) == (if columns_of(names).contains(n) {
                or_text(one(cell(row, n)), v)
            } else {
                cell(row, n)
            }) by {
            assert(cell(each_filled(one_more, rest, v), n) == cell(each_filled(row, names, v), n));
            lemma_first_column(names, n);
            lemma_one_twice(cell(row, n));
        }
    }
}

pub(in crate::spl) proof fn lemma_first_column(names: Seq<Text>, c: Text)
    requires
        names.len() > 0,
    ensures
        columns_of(names).contains(c) <==> c == column_of(names[0]) || columns_of(
            names.skip(1),
        ).contains(c),
{
    let (x, y) = (columns_of(names), columns_of(names.skip(1)));
    assert(x[0] == column_of(names[0]));
    if y.contains(c) {
        let k = choose|k: int| 0 <= k < y.len() && y[k] == c;
        assert(x[k + 1] == c);
    }
    if x.contains(c) {
        let k = choose|k: int| 0 <= k < x.len() && x[k] == c;
        if k > 0 {
            assert(y[k - 1] == c);
        }
    }
}

/// What the meaning makes of it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_filled_cells(cols: Layout, row: Record, names: Seq<Text>, v: Text)
    requires
        is_plain_row(row),
        forall|i: int| 0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i]),
    ensures
        is_plain_row(filled_all(cols, row, names, v)),
        forall|c: Text| #[trigger]
            cell(filled_all(cols, row, names, v), c) == if columns_of(names).contains(c) && one(
                cell(row, c),
            ) is Missing {
                Value::Str(v)
            } else {
                cell(row, c)
            },
    decreases names.len(),
{
    if names.len() > 0 {
        let (name, rest) = (names[0], names.skip(1));
        let c = column_of(name);
        assert(is_filled(cols, names[0]));
        assert(place_of(cols, name) == c);
        lemma_reads_itself(row, c);
        lemma_put(row, c, Value::Str(v));
        let next = filled_one(cols, row, name, v);
        assert(is_plain_row(next));
        assert forall|i: int| 0 <= i < rest.len() implies is_filled(cols, #[trigger] rest[i]) by {
            assert(rest[i] == names[i + 1]);
        }
        lemma_filled_cells(cols, next, rest, v);
        assert forall|n: Text| #[trigger]
            cell(filled_all(cols, row, names, v), n) == (if columns_of(names).contains(n) && one(
                cell(row, n),
            ) is Missing {
                Value::Str(v)
            } else {
                cell(row, n)
            }) by {
            assert(cell(filled_all(cols, next, rest, v), n) == cell(
                filled_all(cols, row, names, v),
                n,
            ));
            lemma_first_column(names, n);
        }
    }
}

/// The row that the module makes.
#[verifier::spinoff_prover]
proof fn lemma_made_cells(
    row: Record,
    names: Seq<Text>,
    v: Text,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    values: Seq<Value>,
)
    requires
        is_plain_row(row),
        writes(names, v, terms, set),
        values == Seq::new(set.len(), |i: int| or_text(one(cell(row, set[i].0)), v)),
    ensures
        is_plain_row(made_row(row, set, None, no_names(), values)),
        forall|c: Text| #[trigger]
            cell(made_row(row, set, None, no_names(), values), c) == if columns_of(names).contains(
                c,
            ) {
                or_text(one(cell(row, c)), v)
            } else {
                cell(row, c)
            },
{
    assert forall|i: int| 0 <= i < set.len() implies is_flat(one(#[trigger] values[i])) by {
        lemma_reads_itself(row, set[i].0);
        lemma_one_twice(cell(row, set[i].0));
    }
    lemma_made_row(row, set, None, no_names(), values);
    lemma_all_stay();
    let r = made_row(row, set, None, no_names(), values);
    assert forall|c: Text| #[trigger]
        cell(r, c) == (if columns_of(names).contains(c) {
            or_text(one(cell(row, c)), v)
        } else {
            cell(row, c)
        }) by {
        if columns_of(names).contains(c) {
            let i = choose|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == c;
            assert(cell(r, set[i].0) == values[i]);
        } else {
            assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != c by {}
        }
    }
}

/// Each column that is named is filled.
pub(in crate::spl) proof fn lemma_every_named(
    s: super::meaning::stages::Searched,
    of: Stage,
    cols: Layout,
    names: Seq<Text>,
    rows: Seq<Record>,
)
    ensures
        rows::columns_filled(s, of, cols, names, true, rows) == names,
    decreases names.len(),
{
    reveal(Seq::filter);
    if names.len() > 0 {
        let less = names.drop_last();
        lemma_every_named(s, of, cols, less, rows);
        assert(less.push(names.last()) =~= names);
    } else {
        assert(rows::columns_filled(s, of, cols, names, true, rows) =~= names);
    }
}

// ---- The table
/// The stage has done what it promises.
#[verifier::spinoff_prover]
proof fn lemma_fill(
    me: Lowering,
    from: Table,
    pin: Table,
    to: Table,
    of: Stage,
    first: bool,
    names: Seq<Text>,
    v: Text,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
)
    requires
        of.does matches Does::Fill(Some(all)) && texts_of(all@) == names,
        names.len() > 0,
        v == fill_value(of),
        told_fill(cols_of(from), of, names) ==> filled_from(from, pin, names, v, terms, set, to),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    if told_stage(cols_of(from), of) {
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, from, may) implies flows(me, to, given(me.whole(), of, first, may)) by {
            reveal(told_fill);
            let cols = cols_of(from);
            let (less, more) = (refills(cols, names, v, may), given(me.whole(), of, first, may));
            lemma_filled_flow(me, from, pin, to, names, v, terms, set, may);
            assert forall|g: Ground, f: Flow| #[trigger]
                less(g, f) && f.cols == cols_of(to) && rows_in(g, me.whole(), f) implies more(
                g,
                f,
            ) by {
                lemma_refill_command(asks_of(g, me.whole()), g, of, first, cols, names, v, may, f);
            }
            lemma_wider_flow(me, to, less, more);
        }
    }
}

/// A table with the fields filled is what the command gives.
#[verifier::spinoff_prover]
proof fn lemma_refill_command(
    s: super::meaning::stages::Searched,
    g: Ground,
    of: Stage,
    first: bool,
    cols: Layout,
    names: Seq<Text>,
    v: Text,
    may: spec_fn(Ground, Flow) -> bool,
    f: Flow,
)
    requires
        names.len() > 0,
        told_fill(cols, of, names),
        of.does matches Does::Fill(Some(all)) && texts_of(all@) == names,
        v == fill_value(of),
        refills(cols, names, v, may)(g, f),
    ensures
        exists|before: Flow| #[trigger] may(g, before) && command(s, of, first, before, f),
{
    hide(command);
    hide(filled_all);
    hide(same_row);
    hide(texts_written);
    reveal(told_fill);
    let was = choose|was: Flow| #[trigger]
        may(g, was) && was.cols == cols && f.cols == texts_written(cols, names, false)
            && f.rows.len() == was.rows.len() && forall|i: int|
            0 <= i < f.rows.len() ==> refill_row(names, v, was.rows[i], #[trigger] f.rows[i]);
    assert forall|i: int| 0 <= i < f.rows.len() implies same_row(
        f.cols,
        #[trigger] f.rows[i],
        filled_all(cols, was.rows[i], names, v),
    ) by {
        lemma_filled_same(cols, f.cols, was.rows[i], f.rows[i], names, v);
    }
    lemma_fill_command(s, of, first, names, v, was, f);
}

#[verifier::spinoff_prover]
proof fn lemma_filled_flow(
    me: Lowering,
    from: Table,
    pin: Table,
    to: Table,
    names: Seq<Text>,
    v: Text,
    terms: Seq<Term>,
    set: Seq<(Text, formal::Json)>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        filled_from(from, pin, names, v, terms, set, to),
        are_filled_in(cols_of(from), names),
    ensures
        flows(me, to, refills(cols_of(from), names, v, may)),
{
    let (whole, cols, after) = (me.whole(), cols_of(from), cols_of(to));
    let some = loosely(may);
    assert(flows(me, pin, some)) by {
        if pins(from, pin) {
            lemma_pinned_flow(me, from, pin, may);
        } else {
            assert forall|g: Ground, f: Flow| #[trigger]
                may(g, f) && rows_in(g, whole, f) implies some(g, f) by {
                assert(flow_alike(f, f));
            }
            lemma_wider_flow(me, pin, may, some);
        }
    }
    assert(cols_of(pin) == cols);
    let values = |g: Ground, row: Record|
        Seq::new(set.len(), |i: int| or_text(one(cell(row, set[i].0)), v));
    let made = |g: Ground, row: Record| made_row(row, set, None, no_names(), values(g, row));
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, super::flows::names(me)) && is_row(ground(w), whole, cols, here.row)
            && is_among(some, ground(w), cols, here.row) && 0 <= i
            < terms.len() implies #[trigger] worth(
        w,
        terms[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        lemma_reads_itself(here.row, set[i].0);
        assert(worth(
            w,
            terms[i],
            here,
            or_text(one(column_at(Value::Map(here.row), set[i].0)), v),
        ));
    }
    lemma_maps_made(me, pin, to, some, terms, set, None, no_names(), values, made);
    assert forall|g: Ground, row: Record| is_given(me, pin, some, g, row) implies is_row(
        g,
        whole,
        after,
        #[trigger] made(g, row),
    ) by {
        let full = each_filled(row, names, v);
        lemma_each_filled(g, whole, cols, row, names, v);
        lemma_made_cells(row, names, v, terms, set, values(g, row));
        assert(row_alike(made(g, row), full)) by {
            assert forall|c: Text| #[trigger] is_read(c) implies cell(made(g, row), c) == cell(
                full,
                c,
            ) by {}
        }
        lemma_alike_row(g, whole, after, full, made(g, row));
    }
    let more = refills(cols, names, v, may);
    assert forall|g: Ground, f: Flow| #[trigger]
        some(g, f) && f.cols == cols && is_run(me, g) && rows_in(g, whole, f) implies more(
        g,
        made_flow(g, made, after, f),
    ) by {
        let was = choose|was: Flow| #[trigger] may(g, was) && flow_alike(f, was);
        let r = made_flow(g, made, after, f);
        assert forall|i: int| 0 <= i < r.rows.len() implies refill_row(
            names,
            v,
            was.rows[i],
            #[trigger] r.rows[i],
        ) by {
            assert(row_alike(f.rows[i], was.rows[i]));
            assert(r.rows[i] == made(g, f.rows[i]));
            lemma_made_cells(f.rows[i], names, v, terms, set, values(g, f.rows[i]));
        }
    }
    if let Running::By(keys) = pin.order {
        assert forall|g: Ground, row: Record, k: int, n: Text|
            is_given(me, pin, some, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                n,
            ) implies column_at(Value::Map(#[trigger] made(g, row)), n) == #[trigger] column_at(
            Value::Map(row),
            n,
        ) by {
            let lost = columns_of(names);
            assert(!lost.contains(n)) by {
                if lost.contains(n) {
                    let i = choose|i: int| 0 <= i < lost.len() && lost[i] == n;
                    lemma_column_of(names[i], names[i]);
                    if pins(from, pin) {
                        lemma_pinned_keys(from, pin);
                    } else {
                        assert(runs_by_none(pin.order, lost));
                        assert(!names_field(keys@[k].0.formal(), lost[i]));
                    }
                }
            }
            lemma_made_cells(row, names, v, terms, set, values(g, row));
            lemma_reads_itself(row, n);
            lemma_reads_itself(made(g, row), n);
        }
    }
    lemma_mapped_flow(me, pin, to, made, some, more);
}

/// The row that the module makes is the one of the meaning.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_filled_same(
    cols: Layout,
    after: Layout,
    was: Record,
    r: Record,
    names: Seq<Text>,
    v: Text,
)
    requires
        refill_row(names, v, was, r),
        forall|i: int| 0 <= i < names.len() ==> is_filled(cols, #[trigger] names[i]),
    ensures
        same_row(after, r, filled_all(cols, was, names, v)),
{
    lemma_filled_cells(cols, was, names, v);
    let out = filled_all(cols, was, names, v);
    assert(is_read("$time"@) && is_read("$arrived"@));
    assert forall|c: Text| #[trigger] is_read(c) implies (cell(r, c) is Missing <==> cell(
        out,
        c,
    ) is Missing) && one(cell(r, c)) == one(cell(out, c)) by {
        lemma_one_twice(cell(was, c));
    }
    assert forall|n: Text| !is_own(n) implies (#[trigger] cell(r, n) is Missing <==> cell(
        out,
        n,
    ) is Missing) && one(cell(r, n)) == one(cell(out, n)) by {
        assert(is_read(n));
    }
    lemma_same_row(after, r, out);
}

#[verifier::spinoff_prover]
proof fn lemma_fill_command(
    s: super::meaning::stages::Searched,
    of: Stage,
    first: bool,
    names: Seq<Text>,
    v: Text,
    before: Flow,
    after: Flow,
)
    requires
        names.len() > 0,
        told_fill(before.cols, of, names),
        of.does matches Does::Fill(Some(all)) && texts_of(all@) == names,
        v == fill_value(of),
        after.cols == texts_written(before.cols, names, false),
        after.rows.len() == before.rows.len(),
        forall|i: int|
            0 <= i < after.rows.len() ==> same_row(
                after.cols,
                #[trigger] after.rows[i],
                filled_all(before.cols, before.rows[i], names, v),
            ),
    ensures
        command(s, of, first, before, after),
{
    hide(filled_all);
    hide(same_row);
    hide(texts_written);
    reveal(told_fill);
    if let Does::Fill(all) = of.does {
        assert(rows::texts_of(all->0@) =~= names);
        assert(all->0@.len() == names.len());
        lemma_every_named(s, of, before.cols, names, before.rows);
        let each = |row: Record| filled_all(before.cols, row, names, v);
        assert(same_rows(after.cols, after.rows, before.rows.map_values(each)));
        assert forall|i: int| 0 <= i < names.len() implies !starred(#[trigger] names[i]) && names[i]
            != "_time"@ && writable(before.cols, names[i]) by {
            assert(is_filled(before.cols, names[i]));
        }
        assert(rows::fillnull_command(s, of, all, first, before, after));
    }
}

} // verus!
