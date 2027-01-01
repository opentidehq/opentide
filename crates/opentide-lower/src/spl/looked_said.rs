//! What a `lookup` makes of a row, and that the meaning allows it (`looked`).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::json as formal;
use opentide_semantics::json::as_text;
use opentide_semantics::module as means;
use opentide_semantics::nodes::merged;
use opentide_semantics::value::{Record, Text, Value, lemma_one_is_settled, listed, one, with};
use vstd::prelude::*;

use super::Lowering;
use super::cells::{
    cell, is_plain_row, lemma_column_of, lemma_one_twice, lemma_reads_itself, lemma_same_but,
    lemma_same_row, lemma_time_names, lemma_written,
};
use super::extracted::holds_or_not;
use super::extracted_said::{lemma_field_cell, lemma_held_side};
use super::filed::{files_hold_texts, full, held_at, is_text_row, is_texty, lemma_text_cells};
use super::flows::{as_splunk, asks_of, is_row};
use super::found::{
    as_list, firsts, found_row, got, hidden_name, hits, lemma_beside_found, lemma_hidden_name, met,
    row_met,
};
use super::held::Whole;
use super::mapped::{lemma_made_row, made_row};
use super::meaning::stages::Searched;
use super::meaning::stages::joined::{
    cell as file_cell, each_once, found_rows, found_values, is_file, keys_asked, looked_up,
    lookup_said, matches_pick, pair, picks_of,
};
use super::meaning::stages::rows::{field_of, options_in};
use super::meaning::stages::statistics::{honest, values_of, written_over};
use super::meaning::terms::text_of;
use super::meaning::{Layout, column_of, known_of, may_have, place_of, plain as as_splunk_has};
use super::pins::{
    is_held, is_read, lemma_alike_row, lemma_places_read, lemma_set_row, row_alike, set_layout,
};
use super::plain::{Lookup, Stage};
use super::renamed::lemma_known_held;
use super::table::any_text;
use crate::told::plans::Ground;
use crate::told::there;

verus! {

// ---- What is said
/// What a `lookup` asks for: the file, the columns of its keys and the fields that these are
/// compared with, and the columns that are brought and the fields that they become.
pub(in crate::spl) ghost struct Looks {
    pub(in crate::spl) name: Text,
    pub(in crate::spl) columns: Seq<Text>,
    pub(in crate::spl) fields: Seq<Text>,
    pub(in crate::spl) gives: Seq<Text>,
    pub(in crate::spl) into: Seq<Text>,
    pub(in crate::spl) only_new: bool,
}

/// The fields that some pairs end with.
pub(in crate::spl) open spec fn seconds(of: Seq<(String, String)>) -> Seq<Text> {
    of.map_values(|p: (String, String)| p.1@)
}

/// What a stage says of it.
pub(in crate::spl) open spec fn looks_of(asks: Lookup) -> Looks {
    Looks {
        name: asks.name->0@,
        columns: firsts(asks.keys@),
        fields: seconds(asks.keys@),
        gives: firsts(asks.outputs@),
        into: seconds(asks.outputs@),
        only_new: asks.only_new,
    }
}

/// Whether something is said of a `lookup`.
pub(in crate::spl) open spec fn told_lookup(cols: Layout, of: Stage, asks: Lookup) -> bool {
    options_in(of, seq!["local"@, "update"@]) && lookup_said(cols, asks)
}

/// What a field holds, as Splunk has it.
pub(in crate::spl) open spec fn side(cols: Layout, row: Record, field: Text) -> Value {
    as_splunk_has(one(cell(row, place_of(cols, field))))
}

/// The same of the fields that are compared.
pub(in crate::spl) open spec fn sides(cols: Layout, of: Looks, row: Record) -> Seq<Value> {
    Seq::new(of.fields.len(), |i: int| side(cols, row, of.fields[i]))
}

/// Whether a row has what is taken for granted: one value at most in each field that is compared,
/// which find one row of the file at most, and no list of one null where a field is written.
pub(in crate::spl) open spec fn lookup_in_reach(
    s: Searched,
    cols: Layout,
    asks: Lookup,
    row: Record,
) -> bool {
    let of = looks_of(asks);
    &&& forall|i: int|
        0 <= i < of.fields.len() ==> !(one(
            cell(row, place_of(cols, #[trigger] of.fields[i])),
        ) is List)
    &&& hits((s.env.references)(of.name), of.columns, sides(cols, of, row)).len() <= 1
    &&& holds_or_not(cols, row, of.into)
}

/// What is so of a row that the terms are asked of.
pub(in crate::spl) open spec fn is_look_row(
    g: Ground,
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    row: Record,
) -> bool {
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& files_hold_texts(g.env)
    &&& is_row(g, me.whole(), cols, row)
    &&& lookup_said(cols, asks)
    &&& lookup_in_reach(asks_of(g, me.whole()), cols, asks, row)
}

// ---- The rows of the module
/// The rows of the file that a row finds.
pub(in crate::spl) open spec fn found_of(g: Ground, cols: Layout, of: Looks, row: Record) -> Seq<
    Record,
> {
    hits((g.env.references)(of.name), of.columns, sides(cols, of, row))
}

/// The row beside what it finds.
pub(in crate::spl) open spec fn mid_row(g: Ground, cols: Layout, of: Looks, row: Record) -> Record {
    merged(row, found_row(found_of(g, cols, of, row), of.gives))
}

/// Whether each field that is compared has a value.
pub(in crate::spl) open spec fn are_there(cols: Layout, row: Record, fields: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < fields.len() ==> there(side(cols, row, #[trigger] fields[i]))
}

/// What a column of the module's own has, where it has a value.
pub(in crate::spl) open spec fn brought(row: Record, i: int) -> Value {
    let v = held_at(row, hidden_name(i));
    if there(v) {
        v
    } else {
        Value::Missing
    }
}

/// What the term of a field that is written has.
pub(in crate::spl) open spec fn written_value(
    cols: Layout,
    of: Looks,
    row: Record,
    i: int,
) -> Value {
    let old = one(cell(row, column_of(of.into[i])));
    if !may_have(cols, of.into[i]) {
        brought(row, i)
    } else if of.only_new {
        if old is Missing {
            brought(row, i)
        } else {
            old
        }
    } else if are_there(cols, row, of.fields) {
        brought(row, i)
    } else {
        old
    }
}

/// The same of each.
pub(in crate::spl) open spec fn written_values(cols: Layout, of: Looks, row: Record) -> Seq<Value> {
    Seq::new(of.into.len(), |i: int| written_value(cols, of, row, i))
}

/// The columns that are dropped at the end.
pub(in crate::spl) open spec fn dropped(of: Looks) -> means::Naming {
    means::Naming { names: Seq::new(of.gives.len(), |i: int| hidden_name(i)), like: Seq::empty() }
}

/// The row with the fields that are written, and without those columns.
pub(in crate::spl) open spec fn last_row(
    cols: Layout,
    of: Looks,
    set: Seq<(Text, formal::Json)>,
    row: Record,
) -> Record {
    made_row(row, set, None, dropped(of), written_values(cols, of, row))
}

/// Whether these are the columns that are written.
pub(in crate::spl) open spec fn are_columns(of: Looks, set: Seq<(Text, formal::Json)>) -> bool {
    &&& of.into.len() == of.gives.len()
    &&& of.columns.len() == of.fields.len()
    &&& set.len() == of.into.len()
    &&& forall|i: int| 0 <= i < set.len() ==> (#[trigger] set[i]).0 == column_of(of.into[i])
}

/// The columns after some are written: of each nothing is known.
pub(in crate::spl) open spec fn texts_after(cols: Layout, names: Seq<Text>) -> Layout
    decreases names.len(),
{
    if names.len() == 0 {
        cols
    } else {
        set_layout(texts_after(cols, names.drop_last()), names.last(), any_text())
    }
}

/// The row with these values written, one after the other.
spec fn wrote(row: Record, names: Seq<Text>, values: Seq<Value>) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        with(
            wrote(row, names.drop_last(), values),
            column_of(names.last()),
            values[names.len() - 1],
        )
    }
}

// ---- What a row finds
/// A field that is compared has a value exactly where Splunk sees one.
pub(in crate::spl) proof fn lemma_side_there(
    g: Ground,
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    row: Record,
    i: int,
)
    requires
        is_look_row(g, me, cols, asks, row),
        0 <= i < asks.keys@.len(),
    ensures
        ({
            let v = one(cell(row, place_of(cols, looks_of(asks).fields[i])));
            let s = side(cols, row, looks_of(asks).fields[i]);
            &&& !(v is List) && !(s is List)
            &&& v is Missing <==> s is Missing
            &&& there(s) <==> !(v is Missing)
            &&& s is Missing ==> as_text(s) is None
        }),
{
    let of = looks_of(asks);
    let v = one(cell(row, place_of(cols, of.fields[i])));
    lemma_known_held(g, me.whole(), cols, row, of.fields[i]);
    if !(v is Missing) {
        lemma_held_side(known_of(cols, of.fields[i]), v);
    }
}

/// With a field that has no value a row finds none.
proof fn lemma_none_found(g: Ground, me: Lowering, cols: Layout, asks: Lookup, row: Record)
    requires
        is_look_row(g, me, cols, asks, row),
        !are_there(cols, row, looks_of(asks).fields),
    ensures
        found_of(g, cols, looks_of(asks), row).len() == 0,
{
    let of = looks_of(asks);
    let i = choose|i: int|
        0 <= i < of.fields.len() && !there(side(cols, row, #[trigger] of.fields[i]));
    lemma_side_there(g, me, cols, asks, row, i);
    let rows = (g.env.references)(of.name);
    let held = sides(cols, of, row);
    let f = |r: Record| row_met(of.columns, held, r);
    if rows.filter(f).len() > 0 {
        let r = rows.filter(f)[0];
        rows.lemma_filter_contains_rev(f, r);
        assert(met(full(held_at(r, column_of(of.columns[i]))), held[i]));
        assert(held[i] == side(cols, row, of.fields[i]));
    }
}

/// What is found is a row of the file.
proof fn lemma_found_text(
    g: Ground,
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    row: Record,
    column: Text,
)
    requires
        is_look_row(g, me, cols, asks, row),
    ensures
        is_texty(got(found_of(g, cols, looks_of(asks), row), column)),
        forall|i: int|
            0 <= i < found_of(g, cols, looks_of(asks), row).len() ==> is_text_row(
                #[trigger] found_of(g, cols, looks_of(asks), row)[i],
            ),
{
    let of = looks_of(asks);
    let rows = (g.env.references)(of.name);
    let f = |r: Record| row_met(of.columns, sides(cols, of, row), r);
    let found = found_of(g, cols, of, row);
    assert forall|i: int| 0 <= i < found.len() implies is_text_row(#[trigger] found[i]) by {
        rows.lemma_filter_contains_rev(f, found[i]);
        let k = choose|k: int| 0 <= k < rows.len() && rows[k] == found[i];
        assert(is_text_row(rows[k]));
    }
    if found.len() > 0 {
        lemma_text_cells(found[0]);
        lemma_reads_itself(found[0], column_of(column));
        assert(is_texty(cell(found[0], column_of(column))));
    }
}

// ---- What stands in the rows
/// The row beside what it finds.
pub(in crate::spl) proof fn lemma_mid_row(
    g: Ground,
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    row: Record,
)
    requires
        is_look_row(g, me, cols, asks, row),
    ensures
        is_row(g, me.whole(), cols, mid_row(g, cols, looks_of(asks), row)),
        row_alike(mid_row(g, cols, looks_of(asks), row), row),
        forall|n: Text|
            (forall|k: int| 0 <= k < asks.outputs@.len() ==> #[trigger] hidden_name(k) != n)
                ==> #[trigger] cell(mid_row(g, cols, looks_of(asks), row), n) == cell(row, n),
        forall|i: int|
            0 <= i < asks.outputs@.len() ==> #[trigger] brought(
                mid_row(g, cols, looks_of(asks), row),
                i,
            ) == got(found_of(g, cols, looks_of(asks), row), looks_of(asks).gives[i]),
{
    let of = looks_of(asks);
    let found = found_of(g, cols, of, row);
    assert forall|k: int| 0 <= k < of.gives.len() implies is_texty(
        #[trigger] got(found, of.gives[k]),
    ) by {
        lemma_found_text(g, me, cols, asks, row, of.gives[k]);
    }
    lemma_beside_found(row, found, of.gives);
    let mid = mid_row(g, cols, of, row);
    assert forall|n: Text| #[trigger] is_read(n) implies cell(mid, n) == cell(row, n) by {
        assert forall|k: int| 0 <= k < of.gives.len() implies #[trigger] hidden_name(k) != n by {
            lemma_hidden_name(k, k);
        }
    }
    lemma_alike_row(g, me.whole(), cols, row, mid);
    assert forall|i: int| 0 <= i < asks.outputs@.len() implies #[trigger] brought(mid, i) == got(
        found,
        of.gives[i],
    ) by {
        let c = got(found, of.gives[i]);
        lemma_reads_itself(mid, hidden_name(i));
        assert(cell(mid, hidden_name(i)) == as_list(c));
        reveal_with_fuel(one, 3);
        assert(is_texty(got(found, of.gives[i])));
        if c is Missing {
            assert(as_list(c)->List_0 =~= Seq::empty());
            assert(one(as_list(c)) == as_list(c));
        } else {
            assert(one(as_list(c)) == c);
        }
    }
}

/// What a field is given, by what the row was.
pub(in crate::spl) open spec fn gets(
    g: Ground,
    cols: Layout,
    of: Looks,
    row: Record,
    i: int,
) -> Value {
    let old = one(cell(row, column_of(of.into[i])));
    if !are_there(cols, row, of.fields) || of.only_new && !(old is Missing) {
        old
    } else {
        got(found_of(g, cols, of, row), of.gives[i])
    }
}

/// The terms have what the field is given, which it can hold.
proof fn lemma_gets(g: Ground, me: Lowering, cols: Layout, asks: Lookup, row: Record, i: int)
    requires
        is_look_row(g, me, cols, asks, row),
        0 <= i < asks.outputs@.len(),
    ensures
        written_value(cols, looks_of(asks), mid_row(g, cols, looks_of(asks), row), i) == gets(
            g,
            cols,
            looks_of(asks),
            row,
            i,
        ),
        is_held(any_text(), gets(g, cols, looks_of(asks), row, i)),
{
    let of = looks_of(asks);
    let mid = mid_row(g, cols, of, row);
    let name = of.into[i];
    let old = one(cell(row, column_of(name)));
    lemma_mid_row(g, me, cols, asks, row);
    lemma_places_read(cols);
    assert(is_read(column_of(name)));
    assert(cell(mid, column_of(name)) == cell(row, column_of(name)));
    assert forall|k: int| 0 <= k < of.fields.len() implies side(cols, mid, #[trigger] of.fields[k])
        == side(cols, row, of.fields[k]) by {
        assert(is_read(place_of(cols, of.fields[k])));
    }
    assert(are_there(cols, mid, of.fields) == are_there(cols, row, of.fields)) by {
        assert forall|k: int| 0 <= k < of.fields.len() implies there(
            side(cols, mid, #[trigger] of.fields[k]),
        ) == there(side(cols, row, of.fields[k])) by {}
    }
    assert(brought(mid, i) == got(found_of(g, cols, of, row), of.gives[i]));
    if !are_there(cols, row, of.fields) {
        lemma_none_found(g, me, cols, asks, row);
    }
    assert(pair(asks.outputs@[i]).1 == name);
    assert(place_of(cols, name) == column_of(name));
    lemma_known_held(g, me.whole(), cols, row, name);
    assert(is_held(known_of(cols, name), old));
    assert(is_held(any_text(), old));
    if !may_have(cols, name) {
        lemma_reads_itself(row, column_of(name));
        let on = super::meaning::stages::on_row(asks_of(g, me.whole()), cols, row);
        assert(super::meaning::read(on, column_of(name)) is Missing);
    }
    lemma_found_text(g, me, cols, asks, row, of.gives[i]);
    let c = got(found_of(g, cols, of, row), of.gives[i]);
    assert(is_held(any_text(), c)) by {
        assert(listed(c) =~= seq![c]);
    }
}

/// The names of the fields that are written are each one's own.
proof fn lemma_into_apart(cols: Layout, asks: Lookup)
    requires
        lookup_said(cols, asks),
    ensures
        forall|i: int, j: int|
            0 <= i < j < asks.outputs@.len() ==> #[trigger] looks_of(asks).into[i]
                != #[trigger] looks_of(asks).into[j] && column_of(looks_of(asks).into[i])
                != column_of(looks_of(asks).into[j]),
{
    let of = looks_of(asks);
    assert forall|i: int, j: int| 0 <= i < j < asks.outputs@.len() implies #[trigger] of.into[i]
        != #[trigger] of.into[j] && column_of(of.into[i]) != column_of(of.into[j]) by {
        assert(pair(asks.outputs@[i]).1 != pair(asks.outputs@[j]).1);
        lemma_column_of(of.into[i], of.into[j]);
    }
}

/// The rows with some values written.
proof fn lemma_wrote(
    g: Ground,
    whole: Whole,
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    values: Seq<Value>,
)
    requires
        is_row(g, whole, cols, row),
        cols.elements == Map::<Text, Text>::empty(),
        names.len() <= values.len(),
        forall|i: int| 0 <= i < names.len() ==> is_held(any_text(), #[trigger] values[i]),
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> column_of(#[trigger] names[i]) != column_of(
                #[trigger] names[j],
            ),
    ensures
        is_row(g, whole, texts_after(cols, names), wrote(row, names, values)),
        texts_after(cols, names).elements == cols.elements,
        forall|i: int|
            0 <= i < names.len() ==> cell(wrote(row, names, values), column_of(#[trigger] names[i]))
                == values[i],
        forall|n: Text|
            (forall|i: int| 0 <= i < names.len() ==> column_of(#[trigger] names[i]) != n)
                ==> #[trigger] cell(wrote(row, names, values), n) == cell(row, n),
    decreases names.len(),
{
    if names.len() > 0 {
        let (rest, last) = (names.drop_last(), names.len() - 1);
        lemma_wrote(g, whole, cols, row, rest, values);
        let before = wrote(row, rest, values);
        let c = column_of(names.last());
        lemma_set_row(
            g,
            whole,
            texts_after(cols, rest),
            before,
            names.last(),
            any_text(),
            values[last],
        );
        lemma_one_twice(values[last]);
        lemma_written(before, c, values[last]);
        assert forall|i: int| 0 <= i < names.len() implies cell(
            wrote(row, names, values),
            column_of(#[trigger] names[i]),
        ) == values[i] by {
            if i < last {
                assert(rest[i] == names[i]);
                assert(column_of(names[i]) != column_of(names[last]));
            }
        }
        assert forall|n: Text|
            (forall|i: int|
                0 <= i < names.len() ==> column_of(#[trigger] names[i])
                    != n) implies #[trigger] cell(wrote(row, names, values), n) == cell(row, n) by {
            assert(column_of(names[last]) != n);
            assert forall|i: int| 0 <= i < rest.len() implies column_of(#[trigger] rest[i])
                != n by {
                assert(rest[i] == names[i]);
            }
        }
    }
}

/// What stands in the row at the end.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_last_cells(
    g: Ground,
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    set: Seq<(Text, formal::Json)>,
    row: Record,
)
    requires
        is_look_row(g, me, cols, asks, row),
        are_columns(looks_of(asks), set),
    ensures
        ({
            let of = looks_of(asks);
            let last = last_row(cols, of, set, mid_row(g, cols, of, row));
            &&& is_plain_row(last)
            &&& forall|i: int|
                0 <= i < of.into.len() ==> cell(last, column_of(#[trigger] of.into[i])) == gets(
                    g,
                    cols,
                    of,
                    row,
                    i,
                )
            &&& forall|n: Text|
                is_read(n) && (forall|i: int|
                    0 <= i < of.into.len() ==> column_of(#[trigger] of.into[i]) != n)
                    ==> #[trigger] cell(last, n) == cell(row, n)
            &&& forall|n: Text|
                (forall|k: int| 0 <= k < of.gives.len() ==> #[trigger] hidden_name(k) != n) && (
                forall|i: int| 0 <= i < of.into.len() ==> column_of(#[trigger] of.into[i]) != n)
                    ==> #[trigger] cell(last, n) == cell(row, n)
        }),
{
    hide(gets);
    hide(written_value);
    let of = looks_of(asks);
    let mid = mid_row(g, cols, of, row);
    let last = last_row(cols, of, set, mid);
    let values = written_values(cols, of, mid);
    lemma_mid_row(g, me, cols, asks, row);
    lemma_into_apart(cols, asks);
    assert forall|i: int| 0 <= i < set.len() implies (#[trigger] values[i]) == gets(
        g,
        cols,
        of,
        row,
        i,
    ) && super::held::is_flat(one(values[i])) by {
        lemma_gets(g, me, cols, asks, row, i);
    }
    assert forall|i: int, j: int| 0 <= i < j < set.len() implies (#[trigger] set[i]).0 != (
    #[trigger] set[j]).0 by {
        assert(of.into[i] != of.into[j]);
    }
    lemma_made_row(mid, set, None, dropped(of), values);
    assert forall|i: int| 0 <= i < of.into.len() implies cell(
        last,
        column_of(#[trigger] of.into[i]),
    ) == gets(g, cols, of, row, i) by {
        assert(set[i].0 == column_of(of.into[i]));
        assert(values[i] == gets(g, cols, of, row, i));
    }
    assert forall|n: Text|
        is_read(n) && (forall|i: int|
            0 <= i < of.into.len() ==> column_of(#[trigger] of.into[i])
                != n) implies #[trigger] cell(last, n) == cell(row, n) by {
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != n by {
            assert(column_of(of.into[i]) != n);
        }
        assert forall|k: int| 0 <= k < of.gives.len() implies #[trigger] hidden_name(k) != n by {
            lemma_hidden_name(k, k);
        }
        assert(!dropped(of).names.contains(n));
        assert(super::mapped::stays(None, dropped(of), n));
    }
    assert forall|n: Text|
        (forall|k: int| 0 <= k < of.gives.len() ==> #[trigger] hidden_name(k) != n) && (forall|
            i: int,
        |
            0 <= i < of.into.len() ==> column_of(#[trigger] of.into[i])
                != n) implies #[trigger] cell(last, n) == cell(row, n) by {
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != n by {
            assert(column_of(of.into[i]) != n);
        }
        assert(!dropped(of).names.contains(n));
        assert(super::mapped::stays(None, dropped(of), n));
    }
}

/// The row at the end is one that a stage after it may be asked of.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_last_row(
    g: Ground,
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    set: Seq<(Text, formal::Json)>,
    row: Record,
)
    requires
        is_look_row(g, me, cols, asks, row),
        are_columns(looks_of(asks), set),
    ensures
        is_row(
            g,
            me.whole(),
            texts_after(cols, looks_of(asks).into),
            last_row(cols, looks_of(asks), set, mid_row(g, cols, looks_of(asks), row)),
        ),
{
    hide(gets);
    let of = looks_of(asks);
    let values = Seq::new(of.into.len(), |i: int| gets(g, cols, of, row, i));
    lemma_into_apart(cols, asks);
    assert forall|i: int| 0 <= i < of.into.len() implies is_held(
        any_text(),
        #[trigger] values[i],
    ) by {
        lemma_gets(g, me, cols, asks, row, i);
    }
    lemma_wrote(g, me.whole(), cols, row, of.into, values);
    lemma_last_cells(g, me, cols, asks, set, row);
    let to = wrote(row, of.into, values);
    let last = last_row(cols, of, set, mid_row(g, cols, of, row));
    assert forall|n: Text| #[trigger] is_read(n) implies cell(last, n) == cell(to, n) by {
        if exists|i: int| 0 <= i < of.into.len() && column_of(#[trigger] of.into[i]) == n {
            let i = choose|i: int| 0 <= i < of.into.len() && column_of(#[trigger] of.into[i]) == n;
            assert(cell(to, column_of(of.into[i])) == values[i]);
        }
    }
    lemma_alike_row(g, me.whole(), texts_after(cols, of.into), to, last);
}

// ---- The row of the meaning
/// One value of each key is one pick.
proof fn lemma_one_pick(held: Seq<Value>)
    requires
        forall|i: int| 0 <= i < held.len() ==> values_of(#[trigger] held[i]).len() == 1,
    ensures
        picks_of(held) == seq![Seq::new(held.len(), |i: int| 0int)],
    decreases held.len(),
{
    if held.len() == 0 {
        assert(Seq::new(0, |i: int| 0int) =~= Seq::<int>::empty());
    } else {
        let rest = held.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies values_of(#[trigger] rest[i]).len()
            == 1 by {
            assert(rest[i] == held[i]);
        }
        lemma_one_pick(rest);
        assert(values_of(held[held.len() - 1]).len() == 1);
        let first = Seq::new(rest.len(), |i: int| 0int);
        let more = |p: Seq<int>| Seq::new(1, |i: int| p.push(i));
        let all = Seq::new(held.len(), |i: int| 0int);
        assert(more(first) =~= seq![all]) by {
            assert(first.push(0) =~= all);
        }
        assert(picks_of(rest).map_values(more) =~= seq![seq![all]]);
        seq![seq![all]].lemma_flatten_one_element();
    }
}

/// One value once is itself.
proof fn lemma_each_once(v: Value)
    requires
        !(v is List) && !(v is Missing),
    ensures
        values_of(v) == seq![v],
        values_of(each_once(v)) == seq![v],
{
    reveal_with_fuel(one, 3);
    let items = values_of(v);
    assert(items =~= seq![v]);
    let of = Seq::new(items.len(), |i: int| (i, items[i]));
    let p = |p: (int, Value)|
        forall|j: int| 0 <= j < p.0 ==> text_of(#[trigger] items[j]) != text_of(p.1);
    assert(of =~= seq![(0int, v)]);
    assert(p(of[0]));
    crate::told::lemma_all_stay(of, p);
    assert(each_once(v)->List_0 =~= seq![v]);
    assert(one(each_once(v)) == v);
}

/// The rows of the file that the meaning finds are those that the module does.
#[verifier::spinoff_prover]
proof fn lemma_same_found(g: Ground, me: Lowering, cols: Layout, asks: Lookup, row: Record)
    requires
        is_look_row(g, me, cols, asks, row),
        are_there(cols, row, looks_of(asks).fields),
    ensures
        ({
            let of = looks_of(asks);
            let s = asks_of(g, me.whole());
            let held = asks.keys@.map_values(
                |p: (String, String)| field_of(s, cols, row, pair(p).1),
            );
            found_rows(
                (s.env.references)(asks.name->0@),
                asks.keys@.map_values(|p: (String, String)| pair(p).0),
                keys_asked(asks.only_new, held),
            ) == found_of(g, cols, of, row)
        }),
{
    let of = looks_of(asks);
    let s = asks_of(g, me.whole());
    let was = asks.keys@.map_values(|p: (String, String)| field_of(s, cols, row, pair(p).1));
    let columns = asks.keys@.map_values(|p: (String, String)| pair(p).0);
    let held = keys_asked(asks.only_new, was);
    let wanted = sides(cols, of, row);
    let table = (g.env.references)(of.name);
    assert(columns =~= of.columns);
    assert forall|i: int| 0 <= i < held.len() implies values_of(#[trigger] held[i]).len() == 1
        && text_of(values_of(held[i])[0]) == as_text(wanted[i]) by {
        let name = of.fields[i];
        assert(pair(asks.keys@[i]).1 == name);
        lemma_field_cell(s, cols, row, name);
        lemma_side_there(g, me, cols, asks, row, i);
        assert(there(side(cols, row, of.fields[i])));
        assert(was[i] == one(cell(row, place_of(cols, name))));
        lemma_each_once(was[i]);
    }
    lemma_one_pick(held);
    let zeros = Seq::new(held.len(), |i: int| 0int);
    let f = |r: Record| matches_pick(r, columns, held, zeros);
    let h = |r: Record| row_met(of.columns, wanted, r);
    assert forall|k: int| 0 <= k < table.len() implies f(#[trigger] table[k]) == h(table[k]) by {
        let r = table[k];
        assert(is_text_row(r));
        assert forall|j: int| 0 <= j < columns.len() implies ({
            let c = file_cell(r, #[trigger] columns[j]);
            (!(c is Missing) && text_of(c) == super::meaning::stages::joined::picked_text(
                held[j],
                zeros[j],
            )) == met(full(held_at(r, column_of(of.columns[j]))), wanted[j])
        }) by {
            lemma_text_cells(r);
            lemma_reads_itself(r, column_of(columns[j]));
            assert(is_texty(cell(r, column_of(columns[j]))));
            assert(values_of(held[j]).len() == 1);
        }
        if h(r) {
            assert forall|j: int| 0 <= j < columns.len() implies {
                let c = file_cell(r, #[trigger] columns[j]);
                !(c is Missing) && text_of(c) == super::meaning::stages::joined::picked_text(
                    held[j],
                    zeros[j],
                )
            } by {
                assert(met(full(held_at(r, column_of(of.columns[j]))), wanted[j]));
            }
        }
        if f(r) {
            assert forall|j: int| 0 <= j < of.columns.len() implies met(
                full(held_at(r, column_of(#[trigger] of.columns[j]))),
                wanted[j],
            ) by {
                assert(!(file_cell(r, columns[j]) is Missing));
            }
        }
    }
    lemma_filters_same(table, f, h);
    let all = |p: Seq<int>| table.filter(|r: Record| matches_pick(r, columns, held, p));
    assert(all(zeros) == table.filter(f));
    assert(picks_of(held).map_values(all) =~= seq![table.filter(f)]);
    seq![table.filter(f)].lemma_flatten_one_element();
    assert(found_of(g, cols, of, row) == table.filter(h));
}

/// Two tests that agree on the items of a list leave the same.
proof fn lemma_filters_same<A>(of: Seq<A>, f: spec_fn(A) -> bool, h: spec_fn(A) -> bool)
    requires
        forall|k: int| 0 <= k < of.len() ==> f(#[trigger] of[k]) == h(of[k]),
    ensures
        of.filter(f) == of.filter(h),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|k: int| 0 <= k < rest.len() implies f(#[trigger] rest[k]) == h(rest[k]) by {
            assert(rest[k] == of[k]);
        }
        lemma_filters_same(rest, f, h);
        assert(f(of[of.len() - 1]) == h(of[of.len() - 1]));
    }
}

/// What one row gives a field.
proof fn lemma_same_values(rows: Seq<Record>, column: Text)
    requires
        rows.len() <= 1,
        forall|i: int| 0 <= i < rows.len() ==> is_text_row(#[trigger] rows[i]),
    ensures
        one(found_values(rows, column)) == got(rows, column),
{
    reveal_with_fuel(Seq::filter, 2);
    let there = |v: Value| !(v is Missing);
    let cells = rows.map_values(|row: Record| file_cell(row, column));
    if rows.len() == 0 {
        assert(cells =~= Seq::empty());
        assert(cells.filter(there) =~= Seq::empty());
    } else {
        lemma_text_cells(rows[0]);
        lemma_reads_itself(rows[0], column_of(column));
        assert(is_texty(cell(rows[0], column_of(column))));
        let c = got(rows, column);
        assert(cells =~= seq![c]);
        assert(cells.drop_last() =~= Seq::empty());
        assert(cells.filter(there) =~= if c is Missing {
            Seq::empty()
        } else {
            seq![c]
        });
    }
}

/// The row at the end is one that the meaning allows.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_looked_up(
    g: Ground,
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    set: Seq<(Text, formal::Json)>,
    row: Record,
    was: Record,
    to: Layout,
)
    requires
        is_look_row(g, me, cols, asks, row),
        is_look_row(g, me, cols, asks, was),
        row_alike(row, was),
        are_columns(looks_of(asks), set),
    ensures
        looked_up(
            asks_of(g, me.whole()),
            cols,
            asks,
            was,
            to,
            last_row(cols, looks_of(asks), set, mid_row(g, cols, looks_of(asks), row)),
        ),
{
    hide(found_rows);
    hide(found_values);
    let of = looks_of(asks);
    let s = asks_of(g, me.whole());
    let last = last_row(cols, of, set, mid_row(g, cols, of, row));
    lemma_last_cells(g, me, cols, asks, set, row);
    lemma_places_read(cols);
    lemma_same_sides(cols, of, row, was);
    let held = asks.keys@.map_values(|p: (String, String)| field_of(s, cols, was, pair(p).1));
    let names = asks.outputs@.map_values(|p: (String, String)| column_of(pair(p).1));
    assert forall|i: int| 0 <= i < held.len() implies (values_of(#[trigger] held[i]).len() == 0)
        == !there(side(cols, was, of.fields[i])) by {
        assert(pair(asks.keys@[i]).1 == of.fields[i]);
        lemma_field_cell(s, cols, was, of.fields[i]);
        lemma_side_there(g, me, cols, asks, was, i);
        lemma_one_twice(cell(was, place_of(cols, of.fields[i])));
    }
    assert((exists|i: int| 0 <= i < held.len() && values_of(#[trigger] held[i]).len() == 0)
        == !are_there(cols, was, of.fields)) by {
        if !are_there(cols, was, of.fields) {
            let i = choose|i: int|
                0 <= i < of.fields.len() && !there(side(cols, was, #[trigger] of.fields[i]));
            assert(values_of(held[i]).len() == 0);
        }
        if exists|i: int| 0 <= i < held.len() && values_of(#[trigger] held[i]).len() == 0 {
            let i = choose|i: int| 0 <= i < held.len() && values_of(#[trigger] held[i]).len() == 0;
            assert(!there(side(cols, was, of.fields[i])));
        }
    }
    assert forall|i: int| 0 <= i < of.into.len() implies cell(
        last,
        column_of(#[trigger] of.into[i]),
    ) == gets(g, cols, of, was, i) && one(cell(last, column_of(of.into[i]))) == cell(
        last,
        column_of(of.into[i]),
    ) by {
        assert(is_read(column_of(of.into[i])));
        assert(cell(row, column_of(of.into[i])) == cell(was, column_of(of.into[i])));
        lemma_gets(g, me, cols, asks, was, i);
    }
    lemma_reads_itself(last, "$time"@);
    assert(is_read("$time"@) && is_read("$arrived"@));
    assert forall|i: int| 0 <= i < of.into.len() implies column_of(#[trigger] of.into[i])
        != "$time"@ && column_of(of.into[i]) != "$arrived"@ && !opentide_semantics::value::own(
        column_of(of.into[i]),
    ) && names[i] == column_of(of.into[i]) by {
        lemma_column_of(of.into[i], of.into[i]);
        assert(pair(asks.outputs@[i]).1 == of.into[i]);
    }
    assert(cell(last, "$time"@) == cell(was, "$time"@));
    assert(cell(last, "$arrived"@) == cell(was, "$arrived"@));
    if !are_there(cols, was, of.fields) {
        assert forall|n: Text| !opentide_semantics::value::own(n) implies (#[trigger] cell(
            last,
            n,
        ) is Missing <==> cell(was, n) is Missing) && one(cell(last, n)) == one(cell(was, n)) by {
            assert(is_read(n));
            if exists|i: int| 0 <= i < of.into.len() && column_of(#[trigger] of.into[i]) == n {
                let i = choose|i: int|
                    0 <= i < of.into.len() && column_of(#[trigger] of.into[i]) == n;
                lemma_one_twice(cell(was, n));
                assert(one(cell(was, column_of(of.into[i]))) is Missing ==> cell(
                    was,
                    column_of(of.into[i]),
                ) is Missing);
            }
        }
        lemma_same_row(to, last, was);
    } else {
        lemma_same_found(g, me, cols, asks, was);
        assert forall|n: Text| !opentide_semantics::value::own(n) && !names.contains(n) implies (
        #[trigger] cell(last, n) is Missing <==> cell(was, n) is Missing) && one(cell(last, n))
            == one(cell(was, n)) by {
            assert(is_read(n));
            assert forall|i: int| 0 <= i < of.into.len() implies column_of(#[trigger] of.into[i])
                != n by {
                assert(names[i] == column_of(of.into[i]));
            }
        }
        lemma_same_but(to, last, was, names);
        let found = found_of(g, cols, of, was);
        assert forall|i: int| 0 <= i < asks.outputs@.len() implies ({
            let (column, name) = pair(#[trigger] asks.outputs@[i]);
            let old = super::meaning::stages::rows::at(was, column_of(name));
            super::meaning::stages::rows::at(last, column_of(name)) == if asks.only_new && !(
            old is Missing) {
                old
            } else {
                one(found_values(found, column))
            }
        }) by {
            assert(of.into[i] == pair(asks.outputs@[i]).1);
            assert(of.gives[i] == pair(asks.outputs@[i]).0);
            lemma_reads_itself(was, column_of(of.into[i]));
            lemma_reads_itself(last, column_of(of.into[i]));
            lemma_found_text(g, me, cols, asks, was, of.gives[i]);
            lemma_same_values(found, of.gives[i]);
            assert(cell(last, column_of(of.into[i])) == gets(g, cols, of, was, i));
        }
    }
}

/// Rows that a search cannot tell apart find the same.
proof fn lemma_same_sides(cols: Layout, of: Looks, a: Record, b: Record)
    requires
        row_alike(a, b),
    ensures
        sides(cols, of, a) == sides(cols, of, b),
        are_there(cols, a, of.fields) == are_there(cols, b, of.fields),
{
    lemma_places_read(cols);
    assert forall|i: int| 0 <= i < of.fields.len() implies side(cols, a, #[trigger] of.fields[i])
        == side(cols, b, of.fields[i]) by {
        assert(is_read(place_of(cols, of.fields[i])));
    }
    assert(sides(cols, of, a) =~= sides(cols, of, b));
    if are_there(cols, a, of.fields) {
        assert(are_there(cols, b, of.fields)) by {
            assert forall|i: int| 0 <= i < of.fields.len() implies there(
                side(cols, b, #[trigger] of.fields[i]),
            ) by {
                assert(there(side(cols, a, of.fields[i])));
            }
        }
    }
    if are_there(cols, b, of.fields) {
        assert forall|i: int| 0 <= i < of.fields.len() implies there(
            side(cols, a, #[trigger] of.fields[i]),
        ) by {
            assert(there(side(cols, b, of.fields[i])));
        }
    }
}

/// A row like one that is in reach is in reach.
pub(in crate::spl) proof fn lemma_look_reached(
    g: Ground,
    me: Lowering,
    cols: Layout,
    asks: Lookup,
    row: Record,
    was: Record,
)
    requires
        cols.elements == Map::<Text, Text>::empty(),
        files_hold_texts(g.env),
        lookup_said(cols, asks),
        is_row(g, me.whole(), cols, row),
        row_alike(row, was),
        lookup_in_reach(asks_of(g, me.whole()), cols, asks, was),
    ensures
        is_look_row(g, me, cols, asks, row),
{
    let of = looks_of(asks);
    lemma_places_read(cols);
    lemma_same_sides(cols, of, row, was);
    assert forall|i: int| 0 <= i < of.fields.len() implies !(one(
        cell(row, place_of(cols, #[trigger] of.fields[i])),
    ) is List) by {
        assert(is_read(place_of(cols, of.fields[i])));
    }
    assert(holds_or_not(cols, row, of.into)) by {
        assert forall|i: int|
            0 <= i < of.into.len() && one(
                cell(row, column_of(#[trigger] of.into[i])),
            ) is Missing implies cell(row, column_of(of.into[i])) is Missing by {
            assert(is_read(column_of(of.into[i])));
        }
    }
}

// ---- The columns
/// The columns are written over as the meaning says, and nothing is known of them.
pub(in crate::spl) proof fn lemma_texts_after(cols: Layout, names: Seq<Text>)
    ensures
        ({
            let to = texts_after(cols, names);
            &&& to == Layout {
                known: to.known,
                clock: if names.contains("_time"@) {
                    super::table::Clock::Column
                } else {
                    cols.clock
                },
                arrival: cols.arrival && !names.contains("_indextime"@),
                ..cols
            }
            &&& to.known.dom() == cols.known.dom().union(names.to_set())
            &&& forall|n: Text| #[trigger]
                to.known.contains_key(n) ==> to.known[n] == if names.contains(n) {
                    any_text()
                } else {
                    cols.known[n]
                }
        }),
    decreases names.len(),
{
    if names.len() == 0 {
        assert(cols.known.dom() =~= cols.known.dom().union(names.to_set()));
    } else {
        let (rest, last) = (names.drop_last(), names.last());
        lemma_texts_after(cols, rest);
        assert(rest.push(last) =~= names);
        assert forall|n: Text| #[trigger] names.contains(n) <==> rest.contains(n) || n == last by {
            if names.contains(n) {
                let i = choose|i: int| 0 <= i < names.len() && names[i] == n;
                if i < rest.len() {
                    assert(rest[i] == n);
                }
            }
            if rest.contains(n) {
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == n;
                assert(names[i] == n);
            }
            if n == last {
                assert(names[names.len() - 1] == n);
            }
        }
        let to = texts_after(cols, names);
        assert(to.known.dom() =~= cols.known.dom().union(names.to_set())) by {
            assert forall|n: Text| #[trigger]
                to.known.dom().contains(n) <==> cols.known.dom().union(names.to_set()).contains(
                    n,
                ) by {
                assert(names.contains(n) <==> rest.contains(n) || n == last);
                assert(texts_after(cols, rest).known.dom().contains(n)
                    <==> cols.known.dom().contains(n) || rest.contains(n));
            }
        }
    }
}

} // verus!
