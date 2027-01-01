//! The rows of a subsearch as `join` puts them beside others: each field with one text, and none
//! whose name begins with `_`.
//!
//! What is proved ([`Lowering::flattened`]): each row of the plan stands for the row of the
//! subsearch at its place ([`stands_for`]): what `join` may take of a field is there, the values
//! of a list in one text with a line feed between them, and so is the key of each field that the
//! rows are joined on.
//!
//! A list can be put in one text only where the lowering knows the name of its column. So
//! [`stands_for`] says nothing of a row that has a list in another ([`lists_named`]), and nothing
//! of one with a column that holds a list of nothing ([`is_there`]).
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{fits_name, names_it};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed as items_of, one, own as is_own};
use vstd::prelude::*;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_reads_itself, lemma_time_names,
};
use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
use super::expression::lines::as_one_text;
#[cfg(verus_keep_ghost)]
use super::expression::lines::{lines, one_line};
#[cfg(verus_keep_ghost)]
use super::expression::said::lemma_field_told;
#[cfg(verus_keep_ghost)]
use super::expression::{as_splunk_holds, as_tested, asked, told_val};
#[cfg(verus_keep_ghost)]
use super::flows::{
    asks_of, cols_of, flows, is_among, is_given, is_mapped, is_row, lemma_asked, lemma_mapped_flow,
    made_flow, names, rows_in,
};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat, laid_out};
use super::joined::key_text;
#[cfg(verus_keep_ghost)]
use super::joined::lemma_flat_text;
#[cfg(verus_keep_ghost)]
use super::mapped::{
    lemma_made_row, lemma_maps_dropping, lemma_maps_made, made_row, maps, sets, stays,
};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::{flat, join_key};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{at, field_of, internal, tested_text};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::like;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, Searched, on_row};
#[cfg(verus_keep_ghost)]
use super::meaning::values::{Made as Meant, Ty};
#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, can_hold, column_of, field, known_of, may_have, place_of, read};
use super::names::{has, is_internal};
#[cfg(verus_keep_ghost)]
use super::table::any_text;
use super::table::{Clock, Column, Kind, Running, Table, own};
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

// ---- The columns
/// The names that the lowering knows of a table of which it does not know every column.
pub(in crate::spl) open spec fn listed_of(table: Table) -> Seq<Text> {
    match table.listed {
        Some(names) => texts_of(names@),
        None => Seq::empty(),
    }
}

/// The names beside the known columns that are written again: the listed ones, and, where not
/// every column of the table is known, those that the search names from its `join` on.
pub(in crate::spl) open spec fn listed_with(table: Table, named: Seq<Text>) -> Seq<Text> {
    if cols_of(table).closed {
        listed_of(table)
    } else {
        listed_of(table) + named
    }
}

/// Whether a column of times is one of seconds beside another table, which has no times there.
pub(in crate::spl) open spec fn is_counted(a: Layout, b: Layout, name: Text) -> bool {
    b.known[name].kind is Time && may_have(a, name) && !(known_of(a, name).kind is Time)
}

/// Whether a column is written again: it may have a list, or its times are seconds.
pub(in crate::spl) open spec fn is_lined(
    a: Layout,
    b: Layout,
    listed: Seq<Text>,
    name: Text,
) -> bool {
    !internal(name) && if b.known.contains_key(name) {
        b.known[name].list || is_counted(a, b, name)
    } else {
        listed.contains(name)
    }
}

/// What is known of a column then.
pub(in crate::spl) open spec fn flat_column(a: Layout, b: Layout, name: Text) -> Column {
    let c = b.known[name];
    if c.list {
        Column {
            kind: if c.kind is Str {
                Kind::Str
            } else {
                Kind::Text
            },
            list: false,
            evaluated: c.evaluated,
        }
    } else if is_counted(a, b, name) {
        Column { kind: Kind::Num, list: false, evaluated: c.evaluated }
    } else {
        c
    }
}

/// Whether these are the columns of the second table then.
pub(in crate::spl) open spec fn flat_cols(a: Layout, b: Layout, to: Layout) -> bool {
    &&& to.closed == b.closed && to.clock is Gone && !to.arrival
    &&& to.elements == Map::<Text, Text>::empty()
    &&& forall|name: Text| #[trigger]
        to.known.contains_key(name) <==> b.known.contains_key(name) && !internal(name)
    &&& forall|name: Text| #[trigger]
        to.known.contains_key(name) ==> to.known[name] == flat_column(a, b, name)
}

/// The column of the module's own that has the key of a field whose name begins with `_`.
pub(in crate::spl) open spec fn key_column(name: Text) -> Text {
    "$join"@ + name
}

// ---- The rows
/// Whether no field of a row holds a list of nothing, which is not nothing to a module.
pub(in crate::spl) open spec fn is_there(row: Record) -> bool {
    forall|name: Text|
        one(cell(row, #[trigger] column_of(name))) is Missing ==> cell(
            row,
            column_of(name),
        ) is Missing
}

/// Whether a row has a list only in columns that the lowering knows the names of.
pub(in crate::spl) open spec fn lists_named(
    s: Searched,
    b: Layout,
    listed: Seq<Text>,
    row: Record,
) -> bool {
    forall|name: Text|
        !internal(name) && !b.known.contains_key(name) && !listed.contains(name) ==> !(
        #[trigger] field_of(s, b, row, name) is List)
}

/// The key that a row has of a field after [`Lowering::flattened`].
pub(in crate::spl) open spec fn flat_key(
    s: Searched,
    cols: Layout,
    row: Record,
    name: Text,
) -> Value {
    if internal(name) {
        at(row, key_column(name))
    } else {
        Value::Str(join_key(field_of(s, cols, row, name)))
    }
}

/// Whether a value is what `join` may take of a field.
pub(in crate::spl) open spec fn is_taken(name: Text, other: Value, v: Value) -> bool {
    if internal(name) || other is Missing {
        v is Missing
    } else {
        flat(other) is Some ==> !(v is Missing) && like(v, Value::Str(flat(other)->0))
    }
}

/// Whether a row of the module is what `join` may take of a row of the subsearch.
pub(in crate::spl) open spec fn stands_for(
    s: Searched,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    row: Record,
    to: Layout,
    made: Record,
) -> bool {
    &&& cell(made, "$time"@) is Missing && cell(made, "$arrived"@) is Missing
    &&& cell(made, "_time"@) is Missing && cell(made, "_indextime"@) is Missing
    &&& forall|name: Text| internal(name) ==> #[trigger] at(made, column_of(name)) is Missing
    &&& forall|i: int|
        0 <= i < fields.len() ==> #[trigger] flat_key(s, to, made, fields[i]) == Value::Str(
            join_key(field_of(s, b, row, fields[i])),
        )
    &&& is_there(row) && lists_named(s, b, listed, row) ==> is_there(made) && forall|name: Text|
        is_taken(name, field_of(s, b, row, name), #[trigger] at(made, column_of(name)))
}

/// The tables whose rows stand for those of a table that is allowed.
pub(in crate::spl) open spec fn flat_from(
    whole: Whole,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|sub: Flow| #[trigger]
            may(g, sub) && sub.cols == b && f.rows.len() == sub.rows.len() && forall|i: int|
                0 <= i < f.rows.len() ==> stands_for(
                    asks_of(g, whole),
                    b,
                    listed,
                    fields,
                    sub.rows[i],
                    f.cols,
                    #[trigger] f.rows[i],
                )
}

// ---- What is written
/// What is written of a field: its text, or its seconds.
pub(in crate::spl) open spec fn line_of(c: Column, v: Value) -> Value {
    if c.list {
        lines(as_tested(c.kind, v))
    } else {
        as_tested(c.kind, v)
    }
}

/// The columns that are written: each of `lined`, and the key of each of `keys`.
spec fn place_at(lined: Seq<Text>, keys: Seq<Text>, i: int) -> Text {
    if i < lined.len() {
        column_of(lined[i])
    } else {
        key_column(keys[i - lined.len()])
    }
}

/// What is written there.
spec fn value_at(
    s: Searched,
    b: Layout,
    lined: Seq<Text>,
    keys: Seq<Text>,
    row: Record,
    i: int,
) -> Value {
    if i < lined.len() {
        line_of(known_of(b, lined[i]), field_of(s, b, row, lined[i]))
    } else {
        Value::Str(join_key(field_of(s, b, row, keys[i - lined.len()])))
    }
}

spec fn values_at(s: Searched, b: Layout, lined: Seq<Text>, keys: Seq<Text>, row: Record) -> Seq<
    Value,
> {
    Seq::new(lined.len() + keys.len(), |i: int| value_at(s, b, lined, keys, row, i))
}

/// Whether a term is worth what is written there.
spec fn is_worth(
    me: Lowering,
    right: Table,
    lined: Seq<Text>,
    keys: Seq<Text>,
    i: int,
    term: Term,
) -> bool {
    forall|w: World, here: Scope| #[trigger]
        asked(me, right, on_row(asks_of(ground(w), me.whole()), cols_of(right), here.row), w, here)
            ==> worth(
            w,
            term,
            here,
            value_at(asks_of(ground(w), me.whole()), cols_of(right), lined, keys, here.row, i),
        )
}

/// Whether these are the first `n` that are written.
spec fn are_set(
    me: Lowering,
    right: Table,
    lined: Seq<Text>,
    keys: Seq<Text>,
    set: Seq<(String, Term)>,
    n: int,
) -> bool {
    &&& set.len() == n
    &&& forall|i: int|
        0 <= i < n ==> (#[trigger] set[i]).0@ == place_at(lined, keys, i) && is_worth(
            me,
            right,
            lined,
            keys,
            i,
            set[i].1,
        )
}

/// Whether these columns go: the two times, the event's own or not, and each whose name begins
/// with `_`.
spec fn are_gone(b: Layout, drop: means::Naming) -> bool {
    &&& names_it(drop, "$time"@) && names_it(drop, "$arrived"@)
    &&& names_it(drop, column_of("_time"@)) && names_it(drop, column_of("_indextime"@))
    &&& forall|name: Text| #[trigger] names_it(drop, column_of(name)) ==> internal(name)
    &&& forall|name: Text|
        internal(name) && (!b.closed || b.known.contains_key(name)) ==> #[trigger] names_it(
            drop,
            column_of(name),
        )
}

} // verus!

// ---- The code
/// Each of `more` after those of `to`.
#[verus_spec(
    ensures
        texts_of(final(to)@) == texts_of(old(to)@) + texts_of(more@),
)]
fn push_names(to: &mut Vec<String>, more: &[String]) {
    proof_decl! { let ghost was = texts_of(to@); }
    let mut i = 0;
    proof! { assert(was + texts_of(more@.take(0)) =~= was); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= more@.len(),
            texts_of(to@) == was + texts_of(more@.take(i as int)),
        decreases more@.len() - i,
    ))]
    while i < more.len() {
        let name = more[i].as_str();
        push_name(to, name);
        proof! {
            assert(texts_of(more@.take(i + 1)) =~= texts_of(more@.take(i as int)).push(name@));
            assert((was + texts_of(more@.take(i as int))).push(name@) =~= was + texts_of(more@.take(i + 1)));
        }
        i += 1;
    }
    proof! { assert(more@.take(more@.len() as int) =~= more@); }
}

/// The names beside the known columns: see [`listed_with`].
#[verus_spec(r =>
    ensures
        texts_of(r@) == listed_with(*right, texts_of(later@)),
)]
fn beside_the_known(right: &Table, later: &[String]) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    if let Some(names) = &right.listed {
        push_names(&mut r, as_slice(names));
    }
    proof! { assert(texts_of(r@) =~= listed_of(*right)); }
    if !right.closed {
        push_names(&mut r, later);
    }
    r
}

/// The names of the columns that are written again.
#[verus_spec(r =>
    ensures
        texts_of(r@).no_duplicates(),
        forall|name: Text| #[trigger] texts_of(r@).contains(name) <==> is_lined(cols_of(*left), cols_of(*right), texts_of(names@), name),
)]
fn lined_names(right: &Table, left: &Table, names: &[String]) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let all = right.columns.names();
    proof_decl! { let ghost (a, b, more) = (cols_of(*left), cols_of(*right), texts_of(names@)); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            a == cols_of(*left) && b == cols_of(*right) && more == texts_of(names@),
            forall|name: Text| #[trigger] texts_of(all@).contains(name) <==> b.known.contains_key(name),
            texts_of(all@).no_duplicates(),
            texts_of(r@).no_duplicates(),
            forall|name: Text| #[trigger] texts_of(r@).contains(name) <==> is_lined(a, b, more, name) && texts_of(all@.take(i as int)).contains(name),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let name = all[i].as_str();
        proof! {
            assert(texts_of(all@)[i as int] == name@);
            assert(texts_of(all@).contains(name@));
            assert(texts_of(all@.take(i + 1)) =~= texts_of(all@.take(i as int)).push(name@));
            lemma_one_more(texts_of(all@.take(i as int)), name@);
            assert(!texts_of(all@.take(i as int)).contains(name@)) by {
                if texts_of(all@.take(i as int)).contains(name@) {
                    let k = choose|k: int| 0 <= k < i && texts_of(all@.take(i as int))[k] == name@;
                    assert(texts_of(all@)[k] == name@);
                }
            }
        }
        if !is_internal(name) && writes_again(right, left, name) {
            push_name(&mut r, name);
        }
        i += 1;
    }
    proof! { assert(all@.take(all@.len() as int) =~= all@); }
    i = 0;
    proof! { assert(texts_of(names@.take(0)) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            more == texts_of(names@),
            b == cols_of(*right),
            texts_of(r@).no_duplicates(),
            forall|name: Text| #[trigger] texts_of(r@).contains(name) <==> is_lined(a, b, more, name)
                && (b.known.contains_key(name) || texts_of(names@.take(i as int)).contains(name)),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! {
            assert(more[i as int] == name@);
            assert(texts_of(names@.take(i + 1)) =~= texts_of(names@.take(i as int)).push(name@));
            lemma_one_more(texts_of(names@.take(i as int)), name@);
        }
        if !is_internal(name) && !right.columns.contains_key(name) && !has(&r, name) {
            push_name(&mut r, name);
        }
        i += 1;
    }
    proof! { assert(names@.take(names@.len() as int) =~= names@); }
    r
}

/// The names of a box as a slice.
#[verus_spec(r => ensures r@ == of@)]
#[expect(
    clippy::borrowed_box,
    reason = "Verus has no `Option::as_deref`, so the box is what is matched"
)]
pub(super) fn as_slice(of: &Box<[String]>) -> &[String] {
    of
}

/// One name more.
#[verus_spec(
    ensures
        texts_of(final(to)@) == texts_of(old(to)@).push(name@),
        forall|x: Text| #[trigger] texts_of(final(to)@).contains(x) <==> texts_of(old(to)@).contains(x) || x == name@,
        texts_of(old(to)@).no_duplicates() && !texts_of(old(to)@).contains(name@) ==> texts_of(final(to)@).no_duplicates(),
)]
fn push_name(to: &mut Vec<String>, name: &str) {
    proof_decl! { let ghost was = to@; }
    to.push(name.to_owned());
    proof! {
        assert(texts_of(to@) =~= texts_of(was).push(name@));
        lemma_one_more(texts_of(was), name@);
    }
}

/// Whether a column that is known is written again.
#[verus_spec(r =>
    ensures
        r == (cols_of(*right).known.contains_key(name@) && !internal(name@) && (cols_of(*right).known[name@].list || is_counted(cols_of(*left), cols_of(*right), name@))),
)]
fn writes_again(right: &Table, left: &Table, name: &str) -> bool {
    if is_internal(name) {
        return false;
    }
    match right.columns.get(name) {
        Some(c) => c.list || counts(c, left, name),
        None => false,
    }
}

/// Whether a column of times is one of seconds beside another table.
#[verus_spec(r =>
    ensures
        r == (c.kind is Time && may_have(cols_of(*left), name@) && !(known_of(cols_of(*left), name@).kind is Time)),
)]
fn counts(c: Column, left: &Table, name: &str) -> bool {
    matches!(c.kind, Kind::Time)
        && left.may_have(name)
        && !matches!(left.column(name).kind, Kind::Time)
}

/// The names that begin with `_`.
#[verus_spec(r =>
    requires
        texts_of(names@).no_duplicates(),
    ensures
        texts_of(r@).no_duplicates(),
        forall|name: Text| #[trigger] texts_of(r@).contains(name) <==> texts_of(names@).contains(name) && internal(name),
)]
fn internal_ones(names: &[String]) -> Vec<String> {
    let mut r: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            texts_of(names@).no_duplicates(),
            texts_of(r@).no_duplicates(),
            forall|name: Text| #[trigger] texts_of(r@).contains(name) <==> texts_of(names@.take(i as int)).contains(name) && internal(name),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        proof! {
            assert(texts_of(names@)[i as int] == name@);
            assert(texts_of(names@.take(i + 1)) =~= texts_of(names@.take(i as int)).push(name@));
            lemma_one_more(texts_of(names@.take(i as int)), name@);
            assert(!texts_of(names@.take(i as int)).contains(name@)) by {
                if texts_of(names@.take(i as int)).contains(name@) {
                    let k = choose|k: int| 0 <= k < i && texts_of(names@.take(i as int))[k] == name@;
                    assert(texts_of(names@)[k] == name@);
                }
            }
        }
        if is_internal(name) {
            push_name(&mut r, name);
        }
        i += 1;
    }
    proof! { assert(names@.take(names@.len() as int) =~= names@); }
    r
}

/// The columns that go, by name and by pattern.
#[verus_spec(r =>
    ensures
        are_gone(cols_of(*right), means::Naming { names: texts_of(r.0@), like: texts_of(r.1@) }),
)]
fn gone(right: &Table) -> (Vec<String>, Vec<String>) {
    let mut names = vec!["$time".to_owned(), "$arrived".to_owned()];
    proof_decl! { let ghost (b, start) = (cols_of(*right), names@); }
    proof! {
        assert(texts_of(names@) =~= seq!["$time"@, "$arrived"@]);
        assert(texts_of(names@)[0] == "$time"@ && texts_of(names@)[1] == "$arrived"@);
    }
    if !right.closed {
        let like = vec!["_*".to_owned()];
        proof! {
            let drop = means::Naming { names: texts_of(names@), like: texts_of(like@) };
            assert(drop.like[0] == "_*"@);
            assert forall|name: Text| #[trigger] names_it(drop, column_of(name)) == internal(name) by {
                lemma_column_of(name, name);
                lemma_internal_column(name);
            }
            lemma_internal_times();
        }
        return (names, like);
    }
    push_name(&mut names, "_time");
    push_name(&mut names, "_indextime");
    let all = right.columns.names();
    let mut i = 0;
    proof! {
        assert(texts_of(all@.take(0)) =~= Seq::empty());
        lemma_internal_times();
        assert(texts_of(start)[0] == "$time"@ && texts_of(start)[1] == "$arrived"@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            internal("_time"@) && internal("_indextime"@),
            forall|c: Text| #[trigger] texts_of(names@).contains(c) <==> c == "$time"@ || c == "$arrived"@
                || c == "_time"@ || c == "_indextime"@
                || internal(c) && texts_of(all@.take(i as int)).contains(c),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let name = all[i].as_str();
        proof! {
            assert(texts_of(all@.take(i + 1)) =~= texts_of(all@.take(i as int)).push(name@));
            lemma_one_more(texts_of(all@.take(i as int)), name@);
        }
        if is_internal(name) && name != "_time" && name != "_indextime" {
            push_name(&mut names, name);
        }
        i += 1;
    }
    let like: Vec<String> = Vec::new();
    proof! {
        assert(all@.take(all@.len() as int) =~= all@);
        let drop = means::Naming { names: texts_of(names@), like: texts_of(like@) };
        assert(drop.like.len() == 0);
        assert forall|name: Text| #[trigger] names_it(drop, column_of(name)) == (internal(name) && (b.known.contains_key(name) || name == "_time"@ || name == "_indextime"@)) by {
            lemma_column_of(name, name);
            if internal(name) || internal(column_of(name)) {
                assert(column_of(name) == name);
            }
        }
    }
    (names, like)
}

/// The name of the column that has the key of a field whose name begins with `_`.
#[verus_spec(r => ensures r@ == key_column(name@))]
pub(super) fn key_place(name: &str) -> String {
    let mut r = "$join".to_owned();
    r.push_str(name);
    r
}

/// What is known of the columns then.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] r.known().contains_key(name) <==> cols_of(*right).known.contains_key(name) && !internal(name),
        forall|name: Text| #[trigger] r.known().contains_key(name) ==> r.known()[name] == flat_column(cols_of(*left), cols_of(*right), name),
)]
fn flat_columns(right: &Table, left: &Table) -> Columns {
    let mut r = Columns::new();
    let all = right.columns.names();
    let mut i = 0;
    proof! { assert(texts_of(all@.take(0)) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|name: Text| #[trigger] texts_of(all@).contains(name) <==> cols_of(*right).known.contains_key(name),
            forall|name: Text| #[trigger] r.known().contains_key(name) <==> texts_of(all@.take(i as int)).contains(name) && !internal(name),
            forall|name: Text| #[trigger] r.known().contains_key(name) ==> r.known()[name] == flat_column(cols_of(*left), cols_of(*right), name),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        let name = all[i].as_str();
        proof! {
            assert(texts_of(all@)[i as int] == name@);
            assert(texts_of(all@).contains(name@));
            assert(texts_of(all@.take(i + 1)) =~= texts_of(all@.take(i as int)).push(name@));
            lemma_one_more(texts_of(all@.take(i as int)), name@);
        }
        if !is_internal(name) {
            let of = right.columns.get(name);
            if let Some(c) = of {
                r.insert(name, flat_one(c, left, name));
            }
        }
        i += 1;
    }
    proof! { assert(all@.take(all@.len() as int) =~= all@); }
    r
}

/// What is known of one of them.
#[verus_spec(r =>
    ensures
        forall|b: Layout| #[trigger] b.known.contains_key(name@) && b.known[name@] == c ==> r == flat_column(cols_of(*left), b, name@),
)]
fn flat_one(c: Column, left: &Table, name: &str) -> Column {
    if c.list {
        let kind = if matches!(c.kind, Kind::Str) {
            Kind::Str
        } else {
            Kind::Text
        };
        Column {
            kind,
            list: false,
            evaluated: c.evaluated,
        }
    } else if counts(c, left, name) {
        Column {
            kind: Kind::Num,
            list: false,
            evaluated: c.evaluated,
        }
    } else {
        c
    }
}

impl Lowering<'_> {
    /// The columns that are written, with their terms.
    #[verus_spec(r =>
        ensures
            are_set(*self, *right, texts_of(lined@), texts_of(keys@), r@, (lined@.len() + keys@.len()) as int),
    )]
    fn lines_written(
        &self,
        right: &Table,
        lined: &[String],
        keys: &[String],
    ) -> Vec<(String, Term)> {
        let mut r: Vec<(String, Term)> = Vec::new();
        proof_decl! { let ghost (p, q) = (texts_of(lined@), texts_of(keys@)); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= lined@.len(),
                p == texts_of(lined@),
                are_set(*self, *right, p, q, r@, i as int),
            decreases lined@.len() - i,
        ))]
        while i < lined.len() {
            let name = lined[i].as_str();
            proof! { assert(p[i as int] == name@); }
            let of = self.field(name, right);
            let term = as_one_text(&of);
            proof! {
                assert(is_worth(*self, *right, p, q, i as int, term)) by {
                    lemma_line_worth(*self, *right, name@, of, term, p, q, i as int);
                }
            }
            r.push((own(name), term));
            i += 1;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= keys@.len(),
                p == texts_of(lined@) && q == texts_of(keys@),
                are_set(*self, *right, p, q, r@, lined@.len() + k),
            decreases keys@.len() - k,
        ))]
        while k < keys.len() {
            let name = keys[k].as_str();
            proof! { assert(q[k as int] == name@); }
            let of = self.field(name, right);
            let term = key_text(&of);
            proof! {
                assert(is_worth(*self, *right, p, q, lined@.len() + k, term)) by {
                    lemma_key_worth(*self, *right, name@, of, term, p, q, lined@.len() + k);
                }
            }
            r.push((key_place(name), term));
            k += 1;
        }
        r
    }

    /// The rows of a subsearch as `join` puts them beside those of `left`.
    #[verus_spec(r =>
        requires
            texts_of(fields@).no_duplicates(),
        ensures
            flat_cols(cols_of(*left), cols_of(right), cols_of(r)),
            forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(*self, right, may) && right.order is Unknown
                ==> flows(*self, r, flat_from(self.whole(), cols_of(right), listed_with(right, texts_of(later@)), texts_of(fields@), may)),
    )]
    pub(super) fn flattened(
        &self,
        right: Table,
        left: &Table,
        fields: &[String],
        later: &[String],
    ) -> Table {
        let more = beside_the_known(&right, later);
        let lined = lined_names(&right, left, &more);
        let keys = internal_ones(fields);
        let set = self.lines_written(&right, &lined, &keys);
        let (drop, like) = gone(&right);
        let columns = flat_columns(&right, left);
        proof_decl! { let ghost (from, made, gone, wild, p, q) = (right, set@, drop@, like@, texts_of(lined@), texts_of(keys@)); }
        proof_decl! { let ghost listed = texts_of(more@); }
        let r = Table {
            plan: right.plan.moving_all(set, drop, like),
            columns,
            closed: right.closed,
            clock: Clock::Gone,
            arrival: false,
            order: Running::Unknown,
            listed: right.listed,
        };
        proof! {
            let drop = means::Naming { names: texts_of(gone), like: texts_of(wild) };
            lemma_maps_dropping(r.plan.formal(), from.plan.formal(), made, gone, wild);
            assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(*self, from, may) && from.order is Unknown
                implies flows(*self, r, flat_from(self.whole(), cols_of(from), listed, texts_of(fields@), may)) by {
                lemma_flattened(*self, *left, from, r, listed, texts_of(fields@), p, q, made, drop, may);
            }
        }
        r
    }
}

verus! {

/// What a sequence has with one more.
pub(in crate::spl) proof fn lemma_one_more(of: Seq<Text>, more: Text)
    ensures
        forall|x: Text| #[trigger] of.push(more).contains(x) <==> of.contains(x) || x == more,
        of.no_duplicates() && !of.contains(more) ==> of.push(more).no_duplicates(),
{
    let all = of.push(more);
    assert(all[of.len() as int] == more);
    assert forall|x: Text| #[trigger] of.contains(x) implies all.contains(x) by {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
        assert(all[i] == x);
    }
}

/// The names of the two times begin with `_`.
pub(in crate::spl) proof fn lemma_internal_times()
    ensures
        internal("_time"@) && internal("_indextime"@),
        column_of("_time"@) == "_time"@ && column_of("_indextime"@) == "_indextime"@,
{
    reveal_strlit("_time");
    reveal_strlit("_indextime");
}

/// `_*` asks for the columns of the names that begin with `_`.
proof fn lemma_internal_column(name: Text)
    ensures
        fits_name("_*"@, column_of(name)) == internal(name),
{
    super::names::lemma_internal_names(column_of(name));
}

// ---- What the terms are worth
/// A field that an expression may be asked of is one value, or a list as Splunk has them.
proof fn lemma_told(
    me: Lowering,
    right: Table,
    name: Text,
    of: super::expression::Val,
    w: World,
    here: Scope,
)
    requires
        asked(me, right, on_row(asks_of(ground(w), me.whole()), cols_of(right), here.row), w, here),
        me.elements() == Map::<Text, Text>::empty(),
        of.types.field && of.whole_of is None,
        crate::made::plainly(of.term.formal()),
        of.kind == known_of(right.layout(me.elements()), name).kind,
        of.list == known_of(right.layout(me.elements()), name).list,
        forall|on: super::meaning::On, w: World, at: Scope| #[trigger]
            me.fits(right, on, w, at) ==> worth(w, of.term, at, field(on, name)),
    ensures
        ({
            let v = field_of(asks_of(ground(w), me.whole()), cols_of(right), here.row, name);
            told_val(of, w, here, Meant { v, ty: Ty::Field }) && as_splunk_holds(v) && one(v) == v
        }),
{
    let on = on_row(asks_of(ground(w), me.whole()), cols_of(right), here.row);
    lemma_field_told(me, right, on, w, here, name, of);
    assert(as_splunk_holds(field(on, name)));
}

/// The line of a field.
proof fn lemma_line_worth(
    me: Lowering,
    right: Table,
    name: Text,
    of: super::expression::Val,
    term: Term,
    lined: Seq<Text>,
    keys: Seq<Text>,
    i: int,
)
    requires
        0 <= i < lined.len(),
        lined[i] == name,
        of.types.field && of.whole_of is None,
        crate::made::plainly(of.term.formal()),
        of.kind == known_of(right.layout(me.elements()), name).kind,
        of.list == known_of(right.layout(me.elements()), name).list,
        forall|on: super::meaning::On, w: World, at: Scope| #[trigger]
            me.fits(right, on, w, at) ==> worth(w, of.term, at, field(on, name)),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(of, w, at, a) && as_splunk_holds(a.v) ==> worth(
                w,
                term,
                at,
                one_line(of, a.v),
            ),
    ensures
        is_worth(me, right, lined, keys, i, term),
{
    assert forall|w: World, here: Scope| #[trigger]
        asked(
            me,
            right,
            on_row(asks_of(ground(w), me.whole()), cols_of(right), here.row),
            w,
            here,
        ) implies worth(
        w,
        term,
        here,
        value_at(asks_of(ground(w), me.whole()), cols_of(right), lined, keys, here.row, i),
    ) by {
        let on = on_row(asks_of(ground(w), me.whole()), cols_of(right), here.row);
        assert(on.cols.elements == me.elements());
        lemma_told(me, right, name, of, w, here);
        let v = field_of(asks_of(ground(w), me.whole()), cols_of(right), here.row, name);
        assert(told_val(of, w, here, Meant { v, ty: Ty::Field }));
    }
}

/// The key of a field.
proof fn lemma_key_worth(
    me: Lowering,
    right: Table,
    name: Text,
    of: super::expression::Val,
    term: Term,
    lined: Seq<Text>,
    keys: Seq<Text>,
    i: int,
)
    requires
        0 <= i - lined.len() < keys.len(),
        keys[i - lined.len()] == name,
        of.types.field && of.whole_of is None,
        crate::made::plainly(of.term.formal()),
        of.kind == known_of(right.layout(me.elements()), name).kind,
        of.list == known_of(right.layout(me.elements()), name).list,
        forall|on: super::meaning::On, w: World, at: Scope| #[trigger]
            me.fits(right, on, w, at) ==> worth(w, of.term, at, field(on, name)),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(of, w, at, a) && as_splunk_holds(a.v) && one(a.v) == a.v ==> worth(
                w,
                term,
                at,
                Value::Str(join_key(a.v)),
            ),
    ensures
        is_worth(me, right, lined, keys, i, term),
{
    assert forall|w: World, here: Scope| #[trigger]
        asked(
            me,
            right,
            on_row(asks_of(ground(w), me.whole()), cols_of(right), here.row),
            w,
            here,
        ) implies worth(
        w,
        term,
        here,
        value_at(asks_of(ground(w), me.whole()), cols_of(right), lined, keys, here.row, i),
    ) by {
        let on = on_row(asks_of(ground(w), me.whole()), cols_of(right), here.row);
        assert(on.cols.elements == me.elements());
        lemma_told(me, right, name, of, w, here);
        let v = field_of(asks_of(ground(w), me.whole()), cols_of(right), here.row, name);
        assert(told_val(of, w, here, Meant { v, ty: Ty::Field }));
    }
}

// ---- What a row has then
/// A line is one value, of the kind that its column is said to be, and has the field's text.
#[verifier::spinoff_prover]
proof fn lemma_line(c: Column, v: Value)
    requires
        as_splunk_holds(v),
        one(v) == v,
        is_flat(v),
        can_hold(c, v),
    ensures
        ({
            let u = line_of(c, v);
            &&& one(u) == u && is_flat(u) && !(u is List) && as_splunk_holds(u) && !(u is Time)
            &&& v is Missing ==> u is Missing
            &&& flat(v) is Some ==> !(u is Missing) && like(u, Value::Str(flat(v)->0))
            &&& join_key(u) == join_key(v)
            &&& c.list ==> u is Str || u is Missing
            &&& c.kind is Time && !c.list ==> can_hold(super::table::one_of(Kind::Num), u)
        }),
{
    lemma_flat_text(v);
    let side = as_tested(c.kind, v);
    if !(v is Missing) {
        lemma_line_text(c, v);
    }
    let u = line_of(c, v);
    assert(listed_is_one(u));
}

spec fn listed_is_one(u: Value) -> bool {
    !(u is List) && !(u is Missing) ==> items_of(u) == seq![u]
}

/// The text of a line is that of the field.
proof fn lemma_line_text(c: Column, v: Value)
    requires
        as_splunk_holds(v),
        one(v) == v,
        is_flat(v),
        can_hold(c, v),
        !(v is Missing),
    ensures
        ({
            let u = line_of(c, v);
            &&& as_text(u) == flat(v)
            &&& flat(v) is Some
            &&& c.list ==> u is Str
            &&& !c.list ==> !(u is List) && !(u is Time) && !(u is Bool) && !(u is Duration)
            &&& !c.list && c.kind is Time ==> u is Real
        }),
{
    let side = as_tested(c.kind, v);
    let items = items_of(v);
    lemma_flat_text(v);
    if v is List {
        assert(items == v->List_0);
        assert(c.list && !(c.kind is Time));
        assert forall|i: int| 0 <= i < items.len() implies as_text(#[trigger] items[i]) is Some
            && super::meaning::terms::text_of(items[i]) == as_text(items[i]) by {
            assert(super::meaning::is_of(c.kind, items[i]));
        }
        super::expression::lines::lemma_all_texts(items);
        assert(items.map_values(|x: Value| as_text(x)->0) =~= items.map_values(
            |x: Value| super::meaning::terms::text_of(x)->0,
        ));
    } else {
        assert(items =~= seq![v]);
        assert(super::meaning::is_of(c.kind, items[0]));
        if c.kind is Time {
            super::compared::lemma_has_seconds(v);
        }
        assert(!(side is List) && !(side is Missing));
        assert(items_of(side) =~= seq![side]);
        assert(as_text(side) is Some && as_text(side) == flat(v));
        super::expression::lines::lemma_all_texts(items_of(side));
        let t = as_text(side)->0;
        assert(items_of(side).map_values(|x: Value| as_text(x)->0) =~= seq![t]);
        reveal_with_fuel(opentide_semantics::text::joined, 2);
        assert(opentide_semantics::text::joined(seq![t], "\n"@) =~= t);
    }
}

/// The columns that are written are different ones.
proof fn lemma_places(lined: Seq<Text>, keys: Seq<Text>)
    requires
        lined.no_duplicates(),
        keys.no_duplicates(),
    ensures
        forall|i: int, j: int|
            0 <= i < j < lined.len() + keys.len() ==> #[trigger] place_at(lined, keys, i)
                != #[trigger] place_at(lined, keys, j),
        forall|n: Text, i: int|
            lined.len() <= i < lined.len() + keys.len() ==> #[trigger] place_at(lined, keys, i)
                != #[trigger] column_of(n),
        forall|n: Text| #[trigger]
            is_own(key_column(n)) && key_column(n) != "$time"@ && key_column(n) != "$arrived"@,
{
    reveal_strlit("$join");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    let start = "$join"@;
    assert forall|n: Text| #[trigger]
        is_own(key_column(n)) && key_column(n) != "$time"@ && key_column(n) != "$arrived"@ by {
        let c = key_column(n);
        assert(c[0] == start[0] && c[1] == start[1] && c[1] == 'j');
        assert("$time"@[1] == 't' && "$arrived"@[1] == 'a');
    }
    assert forall|i: int, j: int| 0 <= i < j < lined.len() + keys.len() implies #[trigger] place_at(
        lined,
        keys,
        i,
    ) != #[trigger] place_at(lined, keys, j) by {
        let n = lined.len();
        if j < n {
            lemma_column_of(lined[i], lined[j]);
        } else if i < n {
            lemma_column_of(lined[i], lined[i]);
            assert(is_own(key_column(keys[j - n])));
        } else {
            let (x, y) = (keys[i - n], keys[j - n]);
            assert(key_column(x).skip(start.len() as int) =~= x);
            assert(key_column(y).skip(start.len() as int) =~= y);
        }
    }
    assert forall|n: Text, i: int|
        lined.len() <= i < lined.len() + keys.len() implies #[trigger] place_at(lined, keys, i)
        != #[trigger] column_of(n) by {
        lemma_column_of(n, n);
        assert(is_own(key_column(keys[i - lined.len()])));
    }
}

/// The row that the `map` makes.
spec fn flat_row(
    s: Searched,
    b: Layout,
    lined: Seq<Text>,
    keys: Seq<Text>,
    set: Seq<(String, Term)>,
    drop: means::Naming,
    row: Record,
) -> Record {
    made_row(row, sets(set), None, drop, values_at(s, b, lined, keys, row))
}

/// Whether these are the names of what is written.
spec fn are_named(
    a: Layout,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    lined: Seq<Text>,
    keys: Seq<Text>,
) -> bool {
    &&& lined.no_duplicates() && keys.no_duplicates()
    &&& forall|name: Text| #[trigger] lined.contains(name) <==> is_lined(a, b, listed, name)
    &&& forall|name: Text| #[trigger]
        keys.contains(name) <==> fields.contains(name) && internal(name)
}

/// Whether a column of the row that is made has what is written there, or what the row had.
spec fn stands_in(
    s: Searched,
    a: Layout,
    b: Layout,
    listed: Seq<Text>,
    row: Record,
    made: Record,
    name: Text,
) -> bool {
    let (was, now) = (cell(row, column_of(name)), cell(made, column_of(name)));
    if internal(name) {
        now is Missing || now == was && one(was) is Missing
    } else if is_lined(a, b, listed, name) {
        now == line_of(known_of(b, name), field_of(s, b, row, name))
    } else {
        now == was
    }
}

/// What a field holds in a row that may be asked, and where it stands.
proof fn lemma_held(g: Ground, whole: Whole, b: Layout, row: Record, name: Text)
    requires
        is_row(g, whole, b, row),
        b.elements == Map::<Text, Text>::empty(),
    ensures
        ({
            let v = field_of(asks_of(g, whole), b, row, name);
            &&& as_splunk_holds(v) && one(v) == v && is_flat(v) && can_hold(known_of(b, name), v)
            &&& v == at(row, place_of(b, name))
            &&& !internal(name) ==> place_of(b, name) == column_of(name)
        }),
{
    let on = on_row(asks_of(g, whole), b, row);
    let place = place_of(b, name);
    let v = field_of(asks_of(g, whole), b, row, name);
    assert(v == field(on, name));
    assert(as_splunk_holds(field(on, name)));
    assert(v == read(on, place));
    lemma_one_twice(opentide_semantics::value::column(Value::Map(row), place));
    assert(is_flat(read(on, place)));
    if !internal(name) {
        reveal_strlit("_time");
        reveal_strlit("_indextime");
        assert(internal("_time"@) && internal("_indextime"@));
    }
}

/// What stands in the row that is made.
#[verifier::spinoff_prover]
proof fn lemma_flat_cells(
    g: Ground,
    whole: Whole,
    a: Layout,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    lined: Seq<Text>,
    keys: Seq<Text>,
    set: Seq<(String, Term)>,
    drop: means::Naming,
    row: Record,
)
    requires
        is_row(g, whole, b, row),
        b.elements == Map::<Text, Text>::empty(),
        are_named(a, b, listed, fields, lined, keys),
        are_gone(b, drop),
        set.len() == lined.len() + keys.len(),
        forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0@ == place_at(lined, keys, i),
    ensures
        ({
            let s = asks_of(g, whole);
            let made = flat_row(s, b, lined, keys, set, drop, row);
            &&& is_plain_row(made)
            &&& cell(made, "$time"@) is Missing && cell(made, "$arrived"@) is Missing
            &&& cell(made, "_time"@) is Missing && cell(made, "_indextime"@) is Missing
            &&& forall|name: Text| #[trigger] stands_in(s, a, b, listed, row, made, name)
            &&& forall|i: int|
                0 <= i < fields.len() && internal(#[trigger] fields[i]) ==> cell(
                    made,
                    key_column(fields[i]),
                ) == Value::Str(join_key(field_of(s, b, row, fields[i])))
        }),
{
    hide(line_of);
    hide(join_key);
    hide(is_row);
    let s = asks_of(g, whole);
    let (of, values) = (sets(set), values_at(s, b, lined, keys, row));
    let made = flat_row(s, b, lined, keys, set, drop, row);
    lemma_places(lined, keys);
    lemma_time_names();
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 == place_at(
        lined,
        keys,
        i,
    ) by {
        assert(set[i].0@ == place_at(lined, keys, i));
    }
    assert forall|i: int, j: int| 0 <= i < j < of.len() implies (#[trigger] of[i]).0 != (
    #[trigger] of[j]).0 by {
        assert(place_at(lined, keys, i) != place_at(lined, keys, j));
    }
    assert forall|i: int| 0 <= i < of.len() implies is_flat(one(#[trigger] values[i])) by {
        if i < lined.len() {
            lemma_held(g, whole, b, row, lined[i]);
            lemma_line(known_of(b, lined[i]), field_of(s, b, row, lined[i]));
        }
    }
    lemma_made_row(row, of, None, drop, values);
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 != "$time"@ && of[i].0
        != "$arrived"@ by {
        if i < lined.len() {
            lemma_column_of(lined[i], lined[i]);
        } else {
            assert(is_own(key_column(keys[i - lined.len()])));
        }
    }
    assert(!stays(None, drop, "$time"@) && !stays(None, drop, "$arrived"@));
    lemma_internal_times();
    assert forall|name: Text| internal(name) implies forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i]).0 != #[trigger] column_of(name) by {
        assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 != column_of(name) by {
            assert(of[i].0 == place_at(lined, keys, i));
            if i < lined.len() {
                lemma_column_of(lined[i], name);
                assert(lined.contains(lined[i]));
            }
        }
    }
    assert(!stays(None, drop, column_of("_time"@)) && !stays(None, drop, column_of("_indextime"@)));
    assert(cell(made, column_of("_time"@)) is Missing && cell(
        made,
        column_of("_indextime"@),
    ) is Missing);
    assert forall|name: Text| #[trigger] stands_in(s, a, b, listed, row, made, name) by {
        if is_lined(a, b, listed, name) {
            assert(lined.contains(name));
            let i = choose|i: int| 0 <= i < lined.len() && lined[i] == name;
            assert(of[i].0 == place_at(lined, keys, i));
            assert(cell(made, of[i].0) == values[i]);
        } else {
            assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 != column_of(
                name,
            ) by {
                assert(of[i].0 == place_at(lined, keys, i));
                if i < lined.len() {
                    lemma_column_of(lined[i], name);
                    assert(lined.contains(lined[i]));
                }
            }
            if internal(name) {
                if !names_it(drop, column_of(name)) {
                    lemma_nothing_there(g, whole, b, row, name);
                }
            } else {
                assert(!names_it(drop, column_of(name)));
                assert(stays(None, drop, column_of(name)));
            }
        }
    }
    assert forall|i: int| 0 <= i < fields.len() && internal(#[trigger] fields[i]) implies cell(
        made,
        key_column(fields[i]),
    ) == Value::Str(join_key(field_of(s, b, row, fields[i]))) by {
        assert(fields.contains(fields[i]));
        assert(keys.contains(fields[i]));
        let k = choose|k: int| 0 <= k < keys.len() && keys[k] == fields[i];
        let n = lined.len() + k;
        assert(of[n].0 == place_at(lined, keys, n));
        assert(cell(made, of[n].0) == values[n]);
    }
}

/// A column that a table does not have holds nothing.
proof fn lemma_nothing_there(g: Ground, whole: Whole, b: Layout, row: Record, name: Text)
    requires
        is_row(g, whole, b, row),
        b.closed && !b.known.contains_key(name),
        internal(name),
    ensures
        one(cell(row, column_of(name))) is Missing,
{
    let on = on_row(asks_of(g, whole), b, row);
    lemma_reads_itself(row, column_of(name));
    lemma_time_names();
    if name == "_time"@ && b.clock is Own {
        assert(cell(row, "_time"@) is Missing);
    } else {
        assert(!may_have(b, name));
        assert(read(on, column_of(name)) is Missing);
    }
}

/// What stands under one field, and what `join` may take of it.
#[verifier::spinoff_prover]
proof fn lemma_one_field(
    g: Ground,
    whole: Whole,
    a: Layout,
    b: Layout,
    listed: Seq<Text>,
    to: Layout,
    row: Record,
    made: Record,
    name: Text,
)
    requires
        is_row(g, whole, b, row),
        is_plain_row(made),
        b.elements == Map::<Text, Text>::empty(),
        flat_cols(a, b, to),
        stands_in(asks_of(g, whole), a, b, listed, row, made, name),
    ensures
        ({
            let s = asks_of(g, whole);
            let (other, v) = (field_of(s, b, row, name), at(made, column_of(name)));
            &&& v == field_of(s, to, made, name) && v == read(on_row(s, to, made), column_of(name))
            &&& as_splunk_holds(v) && is_flat(v)
            &&& to.known.contains_key(name) ==> can_hold(to.known[name], v)
            &&& can_hold(any_text(), v) || to.known.contains_key(name)
            &&& !may_have(to, name) ==> v is Missing
            &&& internal(name) ==> v is Missing
            &&& !internal(name) ==> join_key(v) == join_key(other)
            &&& is_there(row) ==> (one(cell(made, column_of(name))) is Missing ==> cell(
                made,
                column_of(name),
            ) is Missing)
            &&& lists_named(s, b, listed, row) ==> is_taken(name, other, v)
        }),
{
    hide(line_of);
    hide(join_key);
    hide(flat);
    hide(is_row);
    hide(lists_named);
    let s = asks_of(g, whole);
    let (other, v) = (field_of(s, b, row, name), at(made, column_of(name)));
    let c = known_of(b, name);
    lemma_reads_itself(made, column_of(name));
    assert(is_plain_row(row)) by {
        reveal(is_row);
    }
    lemma_reads_itself(row, column_of(name));
    lemma_time_names();
    assert(!super::meaning::is_arrival(to, name));
    assert(place_of(to, name) == column_of(name));
    assert(field_of(s, to, made, name) == v);
    if !internal(name) {
        lemma_held(g, whole, b, row, name);
        if is_lined(a, b, listed, name) {
            lemma_line(c, other);
            let u = line_of(c, other);
            assert(v == u);
            if b.known.contains_key(name) {
                assert(c == b.known[name]);
                assert(to.known[name] == flat_column(a, b, name));
                assert(u is Str ==> items_of(u) =~= seq![u]);
            } else {
                assert(u is Str ==> items_of(u) =~= seq![u]);
            }
        } else {
            assert(v == other);
            lemma_as_it_was(s, b, listed, row, name, other);
        }
        if !may_have(to, name) {
            assert(!may_have(b, name)) by {
                reveal_strlit("_time");
            }
            lemma_not_there(g, whole, b, row, name);
            if is_lined(a, b, listed, name) {
                lemma_line(c, other);
            }
        }
    }
}

/// What a table may not have is not there.
proof fn lemma_not_there(g: Ground, whole: Whole, b: Layout, row: Record, name: Text)
    requires
        is_row(g, whole, b, row),
        !internal(name),
        !may_have(b, name),
        b.elements == Map::<Text, Text>::empty(),
    ensures
        field_of(asks_of(g, whole), b, row, name) is Missing,
{
    let on = on_row(asks_of(g, whole), b, row);
    lemma_held(g, whole, b, row, name);
    assert(read(on, column_of(name)) is Missing);
}

/// A field that is not written again is no list, so it has the text that it had.
proof fn lemma_as_it_was(
    s: Searched,
    b: Layout,
    listed: Seq<Text>,
    row: Record,
    name: Text,
    v: Value,
)
    requires
        v == field_of(s, b, row, name),
        !internal(name),
        can_hold(known_of(b, name), v),
        b.elements == Map::<Text, Text>::empty(),
        b.known.contains_key(name) ==> !b.known[name].list,
        !b.known.contains_key(name) ==> !listed.contains(name),
    ensures
        lists_named(s, b, listed, row) ==> is_taken(name, v, v),
{
    if lists_named(s, b, listed, row) {
        reveal_strlit("_time");
        reveal_strlit("_indextime");
        assert(!(field_of(s, b, row, name) is List));
    }
}

/// The row that is made is one that an expression may be asked of, and stands for the row it was.
#[verifier::spinoff_prover]
proof fn lemma_stands(
    g: Ground,
    whole: Whole,
    a: Layout,
    b: Layout,
    listed: Seq<Text>,
    fields: Seq<Text>,
    lined: Seq<Text>,
    keys: Seq<Text>,
    set: Seq<(String, Term)>,
    drop: means::Naming,
    to: Layout,
    row: Record,
)
    requires
        is_row(g, whole, b, row),
        b.elements == Map::<Text, Text>::empty(),
        flat_cols(a, b, to),
        are_named(a, b, listed, fields, lined, keys),
        are_gone(b, drop),
        set.len() == lined.len() + keys.len(),
        forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0@ == place_at(lined, keys, i),
    ensures
        ({
            let made = flat_row(asks_of(g, whole), b, lined, keys, set, drop, row);
            &&& is_row(g, whole, to, made)
            &&& stands_for(asks_of(g, whole), b, listed, fields, row, to, made)
        }),
{
    hide(flat_row);
    hide(stands_in);
    hide(join_key);
    hide(is_taken);
    hide(lists_named);
    hide(as_splunk_holds);
    let s = asks_of(g, whole);
    let made = flat_row(s, b, lined, keys, set, drop, row);
    lemma_flat_cells(g, whole, a, b, listed, fields, lined, keys, set, drop, row);
    lemma_time_names();
    let on = on_row(s, to, made);
    assert forall|name: Text|
        #![trigger column_of(name)]
        #![trigger field(on, name)]
        #![trigger may_have(to, name)]
        ({
            let (other, v) = (field_of(s, b, row, name), at(made, column_of(name)));
            &&& v == field(on, name) && v == read(on, column_of(name))
            &&& as_splunk_holds(v)
            &&& to.known.contains_key(name) ==> can_hold(to.known[name], v)
            &&& can_hold(any_text(), v) || to.known.contains_key(name)
            &&& !may_have(to, name) ==> v is Missing
            &&& internal(name) ==> v is Missing
            &&& !internal(name) ==> join_key(v) == join_key(other)
            &&& is_there(row) ==> (one(cell(made, column_of(name))) is Missing ==> cell(
                made,
                column_of(name),
            ) is Missing)
            &&& lists_named(s, b, listed, row) ==> is_taken(name, other, v)
        }) by {
        assert(stands_in(s, a, b, listed, row, made, name));
        lemma_one_field(g, whole, a, b, listed, to, row, made, name);
    }
    assert forall|place: Text| is_flat(#[trigger] read(on, place)) by {
        lemma_reads_itself(made, place);
    }
    assert(laid_out(on));
    assert(super::expression::fields_as_splunk(on));
    assert(is_row(g, whole, to, made));
    assert forall|i: int| 0 <= i < fields.len() implies #[trigger] flat_key(s, to, made, fields[i])
        == Value::Str(join_key(field_of(s, b, row, fields[i]))) by {
        let name = fields[i];
        if internal(name) {
            lemma_reads_itself(made, key_column(name));
        } else {
            assert(field(on, name) == at(made, column_of(name)));
        }
    }
    if is_there(row) && lists_named(s, b, listed, row) {
        assert(is_there(made));
        assert forall|name: Text|
            is_taken(name, field_of(s, b, row, name), #[trigger] at(made, column_of(name))) by {}
    }
}

/// The table that is made.
#[verifier::spinoff_prover]
proof fn lemma_flattened(
    me: Lowering,
    left: Table,
    from: Table,
    to: Table,
    listed: Seq<Text>,
    fields: Seq<Text>,
    lined: Seq<Text>,
    keys: Seq<Text>,
    set: Seq<(String, Term)>,
    drop: means::Naming,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        from.order is Unknown,
        to.order is Unknown,
        flat_cols(cols_of(left), cols_of(from), cols_of(to)),
        are_named(cols_of(left), cols_of(from), listed, fields, lined, keys),
        are_gone(cols_of(from), drop),
        are_set(me, from, lined, keys, set, (lined.len() + keys.len()) as int),
        maps(to.plan.formal(), from.plan.formal(), sets(set), None, drop),
    ensures
        flows(me, to, flat_from(me.whole(), cols_of(from), listed, fields, may)),
{
    hide(is_row);
    hide(stands_for);
    hide(flat_row);
    hide(value_at);
    hide(is_worth);
    hide(are_gone);
    hide(are_named);
    hide(flat_cols);
    let (whole, a, b) = (me.whole(), cols_of(left), cols_of(from));
    let made = |g: Ground, row: Record| flat_row(asks_of(g, whole), b, lined, keys, set, drop, row);
    let values = |g: Ground, row: Record| values_at(asks_of(g, whole), b, lined, keys, row);
    let terms = Seq::new(set.len(), |i: int| set[i].1);
    assert(me.elements() == Map::<Text, Text>::empty()) by {
        reveal(flows);
    }
    assert forall|w: World, here: Scope, i: int|
        has_plans(w, names(me)) && is_row(ground(w), whole, b, here.row) && is_among(
            may,
            ground(w),
            b,
            here.row,
        ) && 0 <= i < terms.len() implies #[trigger] worth(
        w,
        terms[i],
        here,
        values(ground(w), here.row)[i],
    ) by {
        lemma_asked(me, from, w, here);
        assert(is_worth(me, from, lined, keys, i, set[i].1));
        reveal(is_worth);
        assert(asked(me, from, on_row(asks_of(ground(w), whole), b, here.row), w, here));
    }
    assert forall|g: Ground, row: Record| #[trigger]
        made(g, row) == made_row(row, sets(set), None, drop, values(g, row)) by {
        reveal(flat_row);
    }
    lemma_maps_made(me, from, to, may, terms, sets(set), None, drop, values, made);
    let more = flat_from(whole, b, listed, fields, may);
    assert forall|g: Ground, row: Record| is_row(g, whole, b, row) implies is_row(
        g,
        whole,
        cols_of(to),
        #[trigger] made(g, row),
    ) && stands_for(asks_of(g, whole), b, listed, fields, row, cols_of(to), made(g, row)) by {
        lemma_stands(g, whole, a, b, listed, fields, lined, keys, set, drop, cols_of(to), row);
    }
    assert forall|g: Ground, f: Flow| #[trigger]
        may(g, f) && f.cols == b && rows_in(g, whole, f) implies more(
        g,
        made_flow(g, made, cols_of(to), f),
    ) by {
        let after = made_flow(g, made, cols_of(to), f);
        assert forall|i: int| 0 <= i < after.rows.len() implies stands_for(
            asks_of(g, whole),
            b,
            listed,
            fields,
            f.rows[i],
            after.cols,
            #[trigger] after.rows[i],
        ) by {
            assert(is_row(g, whole, b, f.rows[i]));
            assert(after.rows[i] == made(g, f.rows[i]));
        }
    }
    lemma_mapped_flow(me, from, to, made, may, more);
}

} // verus!
