//! What `array:sort()` of an array that is one column writes: a row whose list holds the
//! sorted values shows the event that the page states.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::merged::{lemma_into_list, merged};
#[cfg(verus_keep_ghost)]
use super::split_written::{
    holds_parts, lemma_column_of_the_name, lemma_element_name, lemma_last_open, lemma_parts_set,
    list_set,
};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::columns::list_in;
#[cfg(verus_keep_ghost)]
use crate::cql::flow::{alike, asked, event_of, is_row, sound};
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
    elements_of, flat_items, lemma_column_reads, lemma_reads_column,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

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

} // verus!
