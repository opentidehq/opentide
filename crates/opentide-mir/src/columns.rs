//! What a term reads of a row (specs/mir.md, "Traces, rows and environments"
//! and "Terms").

use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{each_value as formal_each_value, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{self as formal, Record, Text, Value as Means, below, place};

use crate::compared::same_text;
use crate::keyed::{again, one};
use crate::members::gather;
#[cfg(verus_keep_ghost)]
use crate::members::lemma_one_more;
use crate::read::characters;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};

/// Where a map has a name.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < of@.len() && place(record_of(*of), name@) == i,
            None => place(record_of(*of), name@) == -1,
        },
)]
pub(crate) fn find(of: &Vec<(String, Value)>, name: &[char]) -> Option<usize> {
    let mut i: usize = of.len();
    proof_decl! { let ghost all = record_of(*of); }
    proof! { assert(all.take(i as int) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == record_of(*of),
            all.len() == of@.len(),
            place(all, name@) == place(all.take(i as int), name@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof! {
            let upto = all.take(i + 1);
            assert(upto.drop_last() =~= all.take(i as int));
            assert(upto.last() == all[i as int]);
            assert(all[i as int] == (of@[i as int].0@, value_of(of@[i as int].1)));
        }
        if same_text(name, of[i].0.as_str()) {
            return Some(i);
        }
    }
    None
}

/// Where a row has a name, the name as a text: it is not read into its
/// characters first, which every field of every row would.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < of@.len() && place(record_of(*of), name@) == i,
            None => place(record_of(*of), name@) == -1,
        },
)]
fn find_text(of: &Vec<(String, Value)>, name: &str) -> Option<usize> {
    let mut i: usize = of.len();
    proof_decl! { let ghost all = record_of(*of); }
    proof! { assert(all.take(i as int) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all == record_of(*of),
            all.len() == of@.len(),
            place(all, name@) == place(all.take(i as int), name@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof! {
            let upto = all.take(i + 1);
            assert(upto.drop_last() =~= all.take(i as int));
            assert(upto.last() == all[i as int]);
            assert(all[i as int] == (of@[i as int].0@, value_of(of@[i as int].1)));
        }
        if of[i].0.as_str() == name {
            return Some(i);
        }
    }
    None
}

/// The value of a field: the column of the name, a list of one as its value.
#[verus_spec(r =>
    ensures
        value_of(r) == opentide_semantics::value::one(
            formal::column(Means::Map(record_of(*of)), name@),
        ),
)]
pub(crate) fn field_value(of: &Vec<(String, Value)>, name: &str) -> Value {
    proof! { reveal(formal::column); }
    if let Some(i) = find_text(of, name) {
        proof! { assert(record_of(*of)[i as int].1 == value_of(of@[i as int].1)); }
        return again(one(&of[i].1));
    }
    again(one(&column_of_row(of, characters(name).as_slice())))
}

/// The value of a held column: the column of the name, as it stands.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::column(Means::Map(record_of(*of)), name@),
)]
pub(crate) fn held_value(of: &Vec<(String, Value)>, name: &str) -> Value {
    proof! { reveal(formal::column); }
    if let Some(i) = find_text(of, name) {
        proof! { assert(record_of(*of)[i as int].1 == value_of(of@[i as int].1)); }
        return again(&of[i].1);
    }
    column_of_row(of, characters(name).as_slice())
}

/// The value of a row's own column.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::value_at(record_of(*row), name@),
)]
pub(crate) fn own_value(row: &Vec<(String, Value)>, name: &str) -> Value {
    let name = characters(name);
    match find(row, &name) {
        Some(i) => {
            proof! { assert(record_of(*row)[i as int].1 == value_of(row@[i as int].1)); }
            again(&row[i].1)
        }
        None => Value::Missing,
    }
}

/// "The longest existing column that is a prefix of it, then key by key, and
/// into each map of a list."
#[verus_spec(r =>
    ensures
        value_of(r) == formal::column(value_of(*v), name@),
    decreases *v,
)]
pub(crate) fn column(v: &Value, name: &[char]) -> Value {
    proof! { reveal(formal::column); }
    match v {
        Value::Map(of) => column_of_row(of, name),
        Value::List(items) => gather(&column_of_each(items, name)),
        _ => Value::Missing,
    }
}

/// The same of a row.
#[verus_spec(r =>
    ensures
        value_of(r) == formal::column(Means::Map(record_of(*of)), name@),
    decreases *of,
)]
pub(crate) fn column_of_row(of: &Vec<(String, Value)>, name: &[char]) -> Value {
    proof! { reveal(formal::column); }
    proof_decl! { let ghost row = Means::Map(record_of(*of)); }
    if let Some(i) = find(of, name) {
        proof! { assert(record_of(*of)[i as int].1 == value_of(of@[i as int].1)); }
        return again(&of[i].1);
    }
    let mut most = name.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            row == Means::Map(record_of(*of)),
            most <= name@.len(),
            formal::column(row, name@) == below(row, name@, most as nat),
        decreases most,
    ))]
    while most > 1 {
        proof! { reveal(formal::column); }
        let at = most - 1;
        if name[at] == '.' {
            if let Some(i) = find(of, slice_subrange(name, 0, at)) {
                proof! {
                    assert(name@.subrange(0, at as int) =~= name@.take(at as int));
                    assert(name@.subrange(at + 1, name@.len() as int) =~= name@.skip(at + 1));
                    assert(record_of(*of)[i as int].1 == value_of(of@[i as int].1));
                }
                return column(&of[i].1, slice_subrange(name, at + 1, name.len()));
            }
            proof! { assert(name@.subrange(0, at as int) =~= name@.take(at as int)); }
        }
        most = at;
    }
    Value::Missing
}

/// The column of each item.
#[verus_spec(r =>
    ensures
        values_of(r) == formal::columns(values_of(*items), name@),
    decreases *items,
)]
fn column_of_each(items: &Vec<Value>, name: &[char]) -> Vec<Value> {
    let mut found: Vec<Value> = Vec::with_capacity(items.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            found@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] found@[k]) == formal::column(
                value_of(items@[k]),
                name@,
            ),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        found.push(column(&items[i], name));
        i += 1;
    }
    proof! {
        reveal(formal::column);
        assert(values_of(found) =~= formal::columns(values_of(*items), name@));
    }
    found
}

/// The same for a list.
#[verus_spec(
    ensures
        values_of(*final(out)) == values_of(*old(out)) + formal::leaves_of(values_of(*items)).flatten(),
    decreases *items,
)]
fn add_from_list(items: &Vec<Value>, out: &mut Vec<Value>) {
    proof_decl! {
        let ghost before = values_of(*out);
        let ghost each = formal::leaves_of(values_of(*items));
    }
    proof! {
        assert(each.take(0) =~= Seq::empty());
        assert(before + each.take(0).flatten() =~= before);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            each == formal::leaves_of(values_of(*items)),
            values_of(*out) == before + each.take(i as int).flatten(),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        add_leaves(&items[i], out);
        proof! {
            assert(each[i as int] == formal::leaves(value_of(items@[i as int])));
            lemma_one_more(each.take(i as int), each[i as int]);
            assert(each.take(i + 1) =~= each.take(i as int).push(each[i as int]));
            assert(values_of(*out) =~= before + each.take(i + 1).flatten());
        }
        i += 1;
    }
    proof! { assert(each.take(i as int) =~= each); }
}

/// The same for a map.
#[verus_spec(
    ensures
        values_of(*final(out)) == values_of(*old(out)) + formal::leaves_under(record_of(*items)).flatten(),
    decreases *items,
)]
fn add_from_map(items: &Vec<(String, Value)>, out: &mut Vec<Value>) {
    proof_decl! {
        let ghost before = values_of(*out);
        let ghost each = formal::leaves_under(record_of(*items));
    }
    proof! {
        assert(each.take(0) =~= Seq::empty());
        assert(before + each.take(0).flatten() =~= before);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            each == formal::leaves_under(record_of(*items)),
            values_of(*out) == before + each.take(i as int).flatten(),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        add_leaves(&items[i].1, out);
        proof! {
            assert(each[i as int] == formal::leaves(value_of(items@[i as int].1)));
            lemma_one_more(each.take(i as int), each[i as int]);
            assert(each.take(i + 1) =~= each.take(i as int).push(each[i as int]));
            assert(values_of(*out) =~= before + each.take(i + 1).flatten());
        }
        i += 1;
    }
    proof! { assert(each.take(i as int) =~= each); }
}

/// Adds every value in one, those inside maps and lists.
#[verus_spec(
    ensures
        values_of(*final(out)) == values_of(*old(out)) + formal::leaves(value_of(*v)),
    decreases *v,
)]
fn add_leaves(v: &Value, out: &mut Vec<Value>) {
    proof_decl! { let ghost before = values_of(*out); }
    match v {
        Value::Missing => {
            proof! { assert(before + formal::leaves(value_of(*v)) =~= before); }
        }
        Value::List(items) => {
            add_from_list(items, out);
        }
        Value::Map(items) => {
            add_from_map(items, out);
        }
        _ => {
            out.push(again(v));
            proof! { assert(values_of(*out) =~= before + seq![value_of(*v)]); }
        }
    }
}

/// "A list of every value in the row's columns, those inside maps and lists
/// included."
#[verus_spec(r =>
    ensures
        values_of(r) == formal::leaves(value_of(*v)),
)]
pub(crate) fn leaves(v: &Value) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    add_leaves(v, &mut out);
    proof! { assert(values_of(out) =~= formal::leaves(value_of(*v))); }
    out
}

/// "A name that starts with one `$` is the module's own."
#[verus_spec(r =>
    ensures
        r == formal::own(name@),
)]
pub(crate) fn is_own(name: &str) -> bool {
    let name = characters(name);
    !name.is_empty() && name[0] == '$' && !(name.len() > 1 && name[1] == '$')
}

verus! {

/// A row without the module's own columns.
pub open(crate) spec fn outside(row: Record) -> Record {
    row.filter(|c: (Text, Means)| !formal::own(c.0))
}

} // verus!

/// A row without the module's own columns, and, where asked, those that are
/// `missing`.
#[verus_spec(r =>
    ensures
        record_of(r) == if present {
            visible(record_of(*row))
        } else {
            outside(record_of(*row))
        },
)]
pub(crate) fn columns(row: &Vec<(String, Value)>, present: bool) -> Vec<(String, Value)> {
    // No block larger than the row that is copied, which is what is counted.
    let mut out: Vec<(String, Value)> = Vec::with_capacity(row.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = record_of(*row);
        let ghost seen = |of: Record| if present { visible(of) } else { outside(of) };
    }
    proof! {
        reveal(Seq::filter);
        assert(record_of(out) =~= seen(all.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
            all == record_of(*row),
            all.len() == row@.len(),
            seen == |of: Record| if present { visible(of) } else { outside(of) },
            record_of(out) == seen(all.take(i as int)),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        proof! {
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == all[i as int]);
            assert(all[i as int] == (row@[i as int].0@, value_of(row@[i as int].1)));
        }
        let gone = present && matches!(row[i].1, Value::Missing);
        if !is_own(row[i].0.as_str()) && !gone {
            proof_decl! { let ghost was = record_of(out); }
            out.push((row[i].0.clone(), again(&row[i].1)));
            proof! { assert(record_of(out) =~= was.push(all[i as int])); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// The values of some columns, each as it is.
#[verus_spec(r =>
    ensures
        values_of(r) == formal_each_value(record_of(*row)),
)]
pub(crate) fn each_value(row: &Vec<(String, Value)>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(row.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= row@.len(),
            values_of(out) =~= formal_each_value(record_of(*row)).take(i as int),
        decreases row@.len() - i,
    ))]
    while i < row.len() {
        proof_decl! { let ghost was = values_of(out); }
        out.push(again(&row[i].1));
        proof! { assert(values_of(out) =~= was.push(value_of(row@[i as int].1))); }
        i += 1;
    }
    proof! { assert(values_of(out) =~= formal_each_value(record_of(*row))); }
    out
}
