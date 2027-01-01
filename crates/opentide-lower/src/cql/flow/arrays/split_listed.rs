//! `split()` of an array that is one column: what its meaning rules out, so that a
//! theorem of it says something.
//!
//! An event whose array has two elements gives two events, whatever order they stand in,
//! and each has in `_index` the place of the element that it has.
//!
//! The nodes of the lowering are not that stage for every row of a flow
//! ([`lemma_split_counts_inside`], [`lemma_list_and_column`]): a column such as `a[2].b`
//! beside the list of `a` is a third element to the meaning, and the `expand` does not
//! see it. Nothing that holds of a flow's rows rules such a column out.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, field, list_column, read};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{reordered, split_args, split_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::query_name;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{
    each_or_none, ends_at, has_element, piece, pieces_of, split, within,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events, there};
#[cfg(verus_keep_ghost)]
use super::super::Stage;

verus! {

/// Whether an event is the piece of the element of `x` at a place, as far as its
/// `_index` and the field of the array's name go.
spec fn is_piece_at(y: Event, x: Event, array: Text, j: nat) -> bool {
    y("_index"@) == Value::Int(j as int) && y(array) == x(within(array, j, Seq::empty()))
}

/// The two events of an array of two elements: one for each element, with its place.
proof fn lemma_two_pieces(
    query: Text,
    cols: Layout,
    call: Call,
    array: Text,
    stage: Stage,
    g: Ground,
    x: Event,
    after: Events,
)
    requires
        split_args(call) == Some(array),
        split_means(query, cols, call, stage),
        !cols.lists.contains(list_column(array)),
        array.len() > 0,
        array != "_index"@,
        array != "@id"@,
        query_name(query, array),
        query_name(query, "_index"@),
        ends_at(x, array, 2),
        there(x(within(array, 0, Seq::empty()))),
        there(x(within(array, 1, Seq::empty()))),
        stage(g, seq![x], after),
    ensures
        after.len() == 2,
        (is_piece_at(after[0], x, array, 0) && is_piece_at(after[1], x, array, 1)) || (is_piece_at(
            after[0],
            x,
            array,
            1,
        ) && is_piece_at(after[1], x, array, 0)),
{
    reveal_strlit("_index");
    let before = seq![x];
    let base = |g: Ground, before: Events, after: Events|
        split(super::super::super::stages::read::columns::rows_asked(g), before, array, after);
    let any = super::super::super::stages::arrays::in_any_order(base);
    let named = |name: Text| query_name(query, name);
    let made = choose|made: Events| #[trigger]
        any(g, before, made) && super::super::super::stages::named::agree_on(made, after, named);
    let (taken, pieces, given) = choose|taken: Seq<int>, pieces: Events, given: Seq<int>|
        {
            &&& #[trigger] opentide_semantics::env::is_order(taken, before.len())
            &&& base(g, reordered(before, taken), pieces)
            &&& #[trigger] opentide_semantics::env::is_order(given, pieces.len())
            &&& made == reordered(pieces, given)
        };
    let ordered = reordered(before, taken);
    assert(ordered =~= before);
    let count = choose|count: spec_fn(Event) -> nat|
        {
            &&& forall|i: int|
                0 <= i < ordered.len() ==> ends_at(ordered[i], array, #[trigger] count(ordered[i]))
            &&& #[trigger] each_or_none(ordered, pieces_of(array, count), pieces)
        };
    assert(ends_at(ordered[0], array, count(ordered[0])));
    let n = count(x);
    assert(n == 2) by {
        if n < 2 {
            assert(has_element(x, array, n));
        }
        if n > 2 {
            assert(has_element(x, array, 2));
        }
    }
    let of = pieces_of(array, count);
    let two = Seq::new(2, |k: int| piece(x, array, k as nat));
    assert(of(x) == Some(two));
    let kept = choose|kept: Seq<bool>|
        {
            &&& #[trigger] kept.len() == ordered.len()
            &&& pieces == Seq::new(
                ordered.len(),
                |i: int|
                    match of(ordered[i]) {
                        Some(made) => made,
                        None => if kept[i] {
                            seq![ordered[i]]
                        } else {
                            Seq::empty()
                        },
                    },
            ).flatten()
        };
    let parts = Seq::new(
        ordered.len(),
        |i: int|
            match of(ordered[i]) {
                Some(made) => made,
                None => if kept[i] {
                    seq![ordered[i]]
                } else {
                    Seq::empty()
                },
            },
    );
    assert(parts =~= seq![two]);
    seq![two].lemma_flatten_one_element();
    assert(pieces == two);
    assert forall|j: int| 0 <= j < 2 implies is_piece_at(#[trigger] two[j], x, array, j as nat) by {
        let p = piece(x, array, j as nat);
        assert(array.take(array.len() as int) =~= array);
        assert(array.skip(array.len() as int) =~= Seq::empty());
        assert(within(array, j as nat, Seq::empty()) =~= within(
            array,
            j as nat,
            array.skip(array.len() as int),
        ));
    }
    // The two are given in one order or the other.
    assert(given.len() == 2);
    assert(0 <= given[0] < 2 && 0 <= given[1] < 2);
    assert(given[0] != given[1]);
    assert forall|k: int| 0 <= k < 2 implies is_piece_at(
        #[trigger] after[k],
        x,
        array,
        given[k] as nat,
    ) by {
        assert(made[k] == two[given[k]]);
        assert(named("_index"@) && named(array));
        assert(made[k]("_index"@) == after[k]("_index"@));
        assert(made[k](array) == after[k](array));
        assert(is_piece_at(two[given[k]], x, array, given[k] as nat));
    }
    assert(is_piece_at(after[0], x, array, given[0] as nat));
    assert(is_piece_at(after[1], x, array, given[1] as nat));
}

/// An event with `[x, y]` cannot give one event.
proof fn lemma_split_not_one(
    query: Text,
    cols: Layout,
    call: Call,
    array: Text,
    stage: Stage,
    g: Ground,
    x: Event,
    one: Event,
)
    requires
        split_args(call) == Some(array),
        split_means(query, cols, call, stage),
        !cols.lists.contains(list_column(array)),
        array.len() > 0,
        array != "_index"@,
        array != "@id"@,
        query_name(query, array),
        query_name(query, "_index"@),
        ends_at(x, array, 2),
        there(x(within(array, 0, Seq::empty()))),
        there(x(within(array, 1, Seq::empty()))),
    ensures
        !stage(g, seq![x], seq![one]),
{
    if stage(g, seq![x], seq![one]) {
        lemma_two_pieces(query, cols, call, array, stage, g, x, seq![one]);
    }
}

/// Nor two events with the places of the elements swapped.
proof fn lemma_split_not_swapped(
    query: Text,
    cols: Layout,
    call: Call,
    array: Text,
    stage: Stage,
    g: Ground,
    x: Event,
    first: Event,
    second: Event,
)
    requires
        split_args(call) == Some(array),
        split_means(query, cols, call, stage),
        !cols.lists.contains(list_column(array)),
        array.len() > 0,
        array != "_index"@,
        array != "@id"@,
        query_name(query, array),
        query_name(query, "_index"@),
        ends_at(x, array, 2),
        there(x(within(array, 0, Seq::empty()))),
        there(x(within(array, 1, Seq::empty()))),
        x(within(array, 0, Seq::empty())) != x(within(array, 1, Seq::empty())),
        first(array) == x(within(array, 0, Seq::empty())),
        first("_index"@) == Value::Int(1),
    ensures
        !stage(g, seq![x], seq![first, second]),
{
    if stage(g, seq![x], seq![first, second]) {
        lemma_two_pieces(query, cols, call, array, stage, g, x, seq![first, second]);
    }
}

} // verus!
