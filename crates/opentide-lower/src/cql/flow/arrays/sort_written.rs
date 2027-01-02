//! What `array:sort()` of an array that is one column writes: a row whose list holds the
//! sorted values shows the event that the page states.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::merged::{lemma_into_list, merged};
#[cfg(verus_keep_ghost)]
use super::sort_worth::lemma_sorted_texts_worth;
#[cfg(verus_keep_ghost)]
use super::split_written::{
    lemma_column_of_the_name, lemma_element_name, lemma_last_open, lemma_other_field,
    lemma_still_sound, list_set,
};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::columns::list_in;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::{alike, asked, event_of, flat, is_row, sound};
#[cfg(verus_keep_ghost)]
use crate::cql::meaning::{Layout, column_of, list_column, list_of, numbered};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::arrays::{
    behind_gap, but_for_the_name, longer_than_read, sort_does, unnumbered,
};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::parsed::row_asked;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use crate::cql::stages::rows::{self, arranged, written};
#[cfg(verus_keep_ghost)]
use crate::cql::stages::{Event, nth};
#[cfg(verus_keep_ghost)]
use crate::cql::steps::calls::array_filter::{
    elements_of, flat_items, held, lemma_column_reads, lemma_element_read, lemma_reads_column,
};
#[cfg(verus_keep_ghost)]
use crate::cql::steps::calls::sort_built::{by_texts, sorts_texts, texted};
#[cfg(verus_keep_ghost)]
use crate::form::{Order, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::told::expanded::elements;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::words::{Dir, Maps};

verus! {

/// The values in the order that `turn` gives.
pub(in crate::cql) open spec fn in_turn(items: Seq<Value>, turn: Seq<int>) -> Seq<Value> {
    Seq::new(items.len(), |i: int| items[turn[i]])
}

/// Values that fields hold are such values in any order.
proof fn lemma_turned_flat(items: Seq<Value>, turn: Seq<int>)
    requires
        flat_items(items),
        is_order(turn, items.len()),
    ensures
        flat_items(in_turn(items, turn)),
{
    let sorted = in_turn(items, turn);
    assert forall|i: int| 0 <= i < sorted.len() implies !(#[trigger] sorted[i] is Map) && !(
    sorted[i] is List) && !(sorted[i] is Missing) by {
        assert(0 <= turn[i] < items.len());
        assert(sorted[i] == items[turn[i]]);
    }
}

/// No event has a field of the name that a list column has in a row.
proof fn lemma_whole_missing(g: Ground, query: Text, cols: Layout, row: Record, to: Text)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(to)),
    ensures
        event_of(g, query, cols, row)(to + seq!['[', ']']) is Missing,
{
    let whole = to + seq!['[', ']'];
    let p = asked(g, query, cols, row);
    lemma_column_of_the_name(to);
    assert(whole.len() == to.len() + 2);
    assert(to.push('[') + seq![']'] =~= whole);
    lemma_last_open(to, seq![']']);
    assert(whole.subrange(to.len() + 1int, whole.len() - 1) =~= Seq::<char>::empty());
    assert(!numbered(whole));
    assert(cols.elements == Map::<Text, Text>::empty());
    assert(p.cols == cols);
    assert(list_of(p, whole) is None);
    assert(cols.lists.contains(column_of(whole)));
}

/// An event with the sorted values written, where both arrays are one column, is what the
/// stage makes of the event.
proof fn lemma_sorted_stage(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    y: Event,
    array: Text,
    number: bool,
    down: bool,
    to: Text,
    at: ByteSpan,
    items: Seq<Value>,
    turn: Seq<int>,
)
    requires
        is_row(g, asked(g, query, cols, row), event_of(g, query, cols, row)),
        cols.lists.contains(list_column(array)),
        cols.lists.contains(list_column(to)),
        rows::reads(event_of(g, query, cols, row), array, items),
        is_order(turn, items.len()),
        arranged(rows_asked(g), in_turn(items, turn), number, down),
        exists|made: Event| #[trigger]
            but_for_the_name(
                written(event_of(g, query, cols, row), to, 0, in_turn(items, turn), true),
                made,
                to,
            ) && alike(made, y),
        event_of(g, query, cols, row)(to + seq!['[', ']']) is Missing,
        y(to + seq!['[', ']']) is Missing,
    ensures
        exists|made: Event| #[trigger]
            sort_does(query, cols, array, number, down, to, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, y),
{
    hide(sound);
    hide(event_of);
    hide(arranged);
    hide(written);
    hide(but_for_the_name);
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let wrote = written(x, to, 0, in_turn(items, turn), true);
    let parted = choose|made: Event| #[trigger] but_for_the_name(wrote, made, to) && alike(made, y);
    // The stage writes the event itself, and neither event has a field of the list's own
    // name.
    let whole = to + seq!['[', ']'];
    assert(alike(wrote, y)) by {
        assert forall|name: Text| name.len() > 0 implies #[trigger] wrote(name) == #[trigger] y(
            name,
        ) by {
            if name == whole {
                assert(wrote(whole) == x(whole)) by {
                    reveal(written);
                    assert forall|i: nat| whole != #[trigger] nth(to, i) by {
                        lemma_element_name(to, i);
                    }
                }
            } else {
                reveal(but_for_the_name);
                assert(parted(name) == wrote(name));
                assert(parted(name) == y(name));
            }
        }
    }
    assert(rows::array_sort(rows_asked(g), x, array, number, down, to, wrote));
    assert(row_asked(g, query, cols, x, q));
    assert(!longer_than_read(cols, x, array, to) && !longer_than_read(cols, x, to, to));
    assert(!behind_gap(cols, x, to));
    assert(sort_does(query, cols, array, number, down, to, at)(g, x, wrote));
}

/// An array that is one column, sorted into another that is one: what that one holds past
/// the values may stay.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sorted_into(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    array: Text,
    number: bool,
    down: bool,
    to: Text,
    at: ByteSpan,
    turn: Seq<int>,
)
    requires
        sound(g, query, cols, row),
        to != array,
        cols.lists.contains(list_column(array)),
        cols.lists.contains(list_column(to)),
        !unnumbered(event_of(g, query, cols, row), array),
        !unnumbered(event_of(g, query, cols, row), to),
        is_order(turn, elements_of(asked(g, query, cols, row), array).len()),
        arranged(
            rows_asked(g),
            in_turn(elements_of(asked(g, query, cols, row), array), turn),
            number,
            down,
        ),
        list_set(
            row,
            new,
            to,
            Value::List(
                merged(
                    in_turn(elements_of(asked(g, query, cols, row), array), turn),
                    elements_of(asked(g, query, cols, row), to),
                ),
            ),
        ),
    ensures
        sound(g, query, list_in(cols, to), new),
        exists|made: Event| #[trigger]
            sort_does(query, cols, array, number, down, to, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, to), new)),
{
    let q = asked(g, query, cols, row);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, list_in(cols, to), new);
    let items = elements_of(q, array);
    let sorted = in_turn(items, turn);
    lemma_column_reads(g, query, cols, row, array);
    lemma_reads_column(g, query, cols, row, array);
    lemma_turned_flat(items, turn);
    lemma_into_list(g, query, cols, row, new, to, sorted, true);
    lemma_whole_missing(g, query, cols, row, to);
    lemma_whole_missing(g, query, list_in(cols, to), new, to);
    lemma_sorted_stage(g, query, cols, row, y, array, number, down, to, at, items, turn);
}

/// The row whose list holds other values, as many, shows the event with them written.
#[verifier::spinoff_prover]
proof fn lemma_itself_alike(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    array: Text,
    v: Value,
    sorted: Seq<Value>,
)
    requires
        sound(g, query, cols, row),
        sound(g, query, list_in(cols, array), new),
        cols.lists.contains(list_column(array)),
        list_set(row, new, array, v),
        flat(v),
        sorted.len() <= i64::MAX,
        elements_of(asked(g, query, cols, row), array).len() == sorted.len(),
        elements_of(asked(g, query, list_in(cols, array), new), array) == sorted,
    ensures
        alike(
            written(event_of(g, query, cols, row), array, 0, sorted, true),
            event_of(g, query, list_in(cols, array), new),
        ),
{
    hide(sound);
    hide(elements_of);
    let after = list_in(cols, array);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, after, new);
    let wrote = written(x, array, 0, sorted, true);
    let whole = array + seq!['[', ']'];
    lemma_whole_missing(g, query, cols, row, array);
    lemma_whole_missing(g, query, after, new, array);
    assert forall|name: Text| name.len() > 0 implies #[trigger] wrote(name) == #[trigger] y(
        name,
    ) by {
        if exists|i: nat| i < sorted.len() && name == #[trigger] nth(array, 0 + i) {
            let i = choose|i: nat| i < sorted.len() && name == #[trigger] nth(array, 0 + i);
            assert(0 + i == i);
            lemma_element_read(g, query, after, new, array, i);
        } else if exists|i: nat| name == #[trigger] nth(array, i) {
            let i = choose|i: nat| name == #[trigger] nth(array, i);
            if i < sorted.len() {
                assert(name == nth(array, 0 + i));
            }
            lemma_element_read(g, query, cols, row, array, i);
            lemma_element_read(g, query, after, new, array, i);
        } else if name != whole {
            lemma_other_field(g, query, cols, row, new, array, v, name);
        }
    }
}

/// An array that is one column, sorted into itself.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_sorted_itself(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    array: Text,
    number: bool,
    down: bool,
    at: ByteSpan,
    turn: Seq<int>,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
        !unnumbered(event_of(g, query, cols, row), array),
        is_order(turn, elements_of(asked(g, query, cols, row), array).len()),
        arranged(
            rows_asked(g),
            in_turn(elements_of(asked(g, query, cols, row), array), turn),
            number,
            down,
        ),
        list_set(
            row,
            new,
            array,
            one(Value::List(in_turn(elements_of(asked(g, query, cols, row), array), turn))),
        ),
    ensures
        sound(g, query, list_in(cols, array), new),
        exists|made: Event| #[trigger]
            sort_does(query, cols, array, number, down, array, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, array), new)),
{
    hide(event_of);
    hide(arranged);
    let q = asked(g, query, cols, row);
    let after = list_in(cols, array);
    let x = event_of(g, query, cols, row);
    let y = event_of(g, query, after, new);
    let items = elements_of(q, array);
    let sorted = in_turn(items, turn);
    lemma_column_reads(g, query, cols, row, array);
    lemma_reads_column(g, query, cols, row, array);
    lemma_turned_flat(items, turn);
    let v = one(Value::List(sorted));
    assert(flat(v) && held(v) =~= sorted) by {
        reveal_with_fuel(one, 3);
        if sorted.len() == 1 {
            assert(!(sorted[0] is List) && !(sorted[0] is Map) && !(sorted[0] is Missing));
            assert(v == sorted[0]);
        }
    }
    lemma_still_sound(g, query, cols, row, new, array, v);
    lemma_column_reads(g, query, after, new, array);
    assert(value_at(new, list_column(array)) == v);
    assert(elements_of(asked(g, query, after, new), array) == sorted);
    let wrote = written(x, array, 0, sorted, true);
    lemma_itself_alike(g, query, cols, row, new, array, v, sorted);
    assert(rows::array_sort(rows_asked(g), x, array, number, down, array, wrote)) by {
        assert(rows::reads(x, array, items));
        assert(is_order(turn, items.len()));
    }
    assert(is_row(g, q, x)) by {
        reveal(event_of);
    }
    assert(row_asked(g, query, cols, x, q));
    assert(!longer_than_read(cols, x, array, array));
    assert(sort_does(query, cols, array, number, down, array, at)(g, x, wrote));
}

/// Whether a row with `v` in the list of the array shows what the sort of the array into
/// itself says of the row read.
pub(in crate::cql) open spec fn sorted_in_place(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
    down: bool,
    at: ByteSpan,
    v: Value,
) -> bool {
    &&& flat(v)
    &&& forall|new: Record| #[trigger]
        list_set(row, new, array, v) ==> sound(g, query, list_in(cols, array), new) && exists|
            made: Event,
        | #[trigger]
            sort_does(query, cols, array, false, down, array, at)(
                g,
                event_of(g, query, cols, row),
                made,
            ) && alike(made, event_of(g, query, list_in(cols, array), new))
}

/// Whether `v` is the elements of the array in an order of texts that the page allows, as a
/// column holds what the subquery of the sort gives.
pub(in crate::cql) open spec fn sorted_values(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
    down: bool,
    v: Value,
) -> bool {
    let items = elements_of(asked(g, query, cols, row), array);
    &&& flat(v)
    &&& exists|turn: Seq<int>|
        {
            &&& #[trigger] is_order(turn, items.len())
            &&& arranged(rows_asked(g), in_turn(items, turn), false, down)
            &&& v == one(Value::List(in_turn(items, turn)))
        }
}

/// What the term of the subquery of the sorted texts gives at a place is such a value.
pub(in crate::cql) proof fn lemma_sorted_texts_turned(
    g: Ground,
    w: World,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
    order: Dir,
    by: Order,
    values: formal::Json,
    r: formal::Json,
    x: means::Term,
    held_value: Value,
    here: Scope,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
        rows_asked(g).env == w.env,
        sorts_texts(
            choose|plan: formal::Json| #[trigger] sorts_texts(plan, by.formal(), values, r),
            by.formal(),
            values,
            r,
        ),
        by_texts(by, order),
        says_term(r, x),
        forall|y: means::Term, there: Scope|
            says_term(values, y) && #[trigger] crate::told::alike(there, here) ==> #[trigger] term(
                w,
                y,
                there,
            ) == Ok::<Value, Stop>(held_value),
        forall|maps: Maps| #[trigger]
            elements(held_value, maps) == elements_of(asked(g, query, cols, row), array),
    ensures
        term(w, x, here) matches Ok(v) && sorted_values(
            g,
            query,
            cols,
            row,
            array,
            order is Desc,
            v,
        ),
{
    let items = elements_of(asked(g, query, cols, row), array);
    lemma_column_reads(g, query, cols, row, array);
    assert forall|i: int| 0 <= i < items.len() implies texted(#[trigger] items[i]) by {
        assert(!(items[i] is Map) && !(items[i] is List) && !(items[i] is Missing));
    }
    lemma_sorted_texts_worth(rows_asked(g), w, order, by, values, r, x, items, held_value, here);
    let turn = choose|turn: Seq<int>|
        {
            let sorted = Seq::new(items.len(), |i: int| items[turn[i]]);
            &&& #[trigger] is_order(turn, items.len())
            &&& arranged(rows_asked(g), sorted, false, order is Desc)
            &&& term(w, x, here) == Ok::<Value, Stop>(one(Value::List(sorted)))
        };
    assert(Seq::new(items.len(), |i: int| items[turn[i]]) =~= in_turn(items, turn));
    lemma_turned_flat(items, turn);
    let sorted = in_turn(items, turn);
    let v = one(Value::List(sorted));
    assert(flat(v)) by {
        reveal_with_fuel(one, 3);
        if sorted.len() == 1 {
            assert(!(sorted[0] is List) && !(sorted[0] is Map) && !(sorted[0] is Missing));
        }
    }
}

/// `array:sort()` of texts of one column into itself: whatever the term of the subquery
/// gives at a place, the row with it in the list shows what the stage says.
pub(in crate::cql) proof fn lemma_sorted_texts_gives(
    g: Ground,
    w: World,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
    at: ByteSpan,
    order: Dir,
    by: Order,
    values: formal::Json,
    r: formal::Json,
    x: means::Term,
    held_value: Value,
    here: Scope,
)
    requires
        sound(g, query, cols, row),
        cols.lists.contains(list_column(array)),
        rows_asked(g).env == w.env,
        sorts_texts(
            choose|plan: formal::Json| #[trigger] sorts_texts(plan, by.formal(), values, r),
            by.formal(),
            values,
            r,
        ),
        by_texts(by, order),
        says_term(r, x),
        forall|y: means::Term, there: Scope|
            says_term(values, y) && #[trigger] crate::told::alike(there, here) ==> #[trigger] term(
                w,
                y,
                there,
            ) == Ok::<Value, Stop>(held_value),
        forall|maps: Maps| #[trigger]
            elements(held_value, maps) == elements_of(asked(g, query, cols, row), array),
    ensures
        term(w, x, here) matches Ok(v) && sorted_in_place(
            g,
            query,
            cols,
            row,
            array,
            order is Desc,
            at,
            v,
        ),
{
    lemma_sorted_texts_turned(g, w, query, cols, row, array, order, by, values, r, x, held_value,
        here);
    let items = elements_of(asked(g, query, cols, row), array);
    let v = term(w, x, here)->Ok_0;
    assert(sorted_values(g, query, cols, row, array, order is Desc, v));
    let turn = choose|turn: Seq<int>|
        {
            &&& #[trigger] is_order(turn, items.len())
            &&& arranged(rows_asked(g), in_turn(items, turn), false, order is Desc)
            &&& v == one(Value::List(in_turn(items, turn)))
        };
    lemma_column_reads(g, query, cols, row, array);
    let sorted = in_turn(items, turn);
    assert forall|new: Record| #[trigger] list_set(row, new, array, v) implies sound(
        g,
        query,
        list_in(cols, array),
        new,
    ) && exists|made: Event| #[trigger]
        sort_does(query, cols, array, false, order is Desc, array, at)(
            g,
            event_of(g, query, cols, row),
            made,
        ) && alike(made, event_of(g, query, list_in(cols, array), new)) by {
        if unnumbered(event_of(g, query, cols, row), array) {
            // Of such an array nothing is said.
            lemma_still_sound(g, query, cols, row, new, array, v);
            assert(sort_does(query, cols, array, false, order is Desc, array, at)(
                g,
                event_of(g, query, cols, row),
                event_of(g, query, list_in(cols, array), new),
            ));
        } else {
            lemma_sorted_itself(g, query, cols, row, new, array, false, order is Desc, at, turn);
        }
    }
}

} // verus!
