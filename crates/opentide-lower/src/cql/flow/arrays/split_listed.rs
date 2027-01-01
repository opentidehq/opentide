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
use opentide_semantics::text::{digit, digits_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Asked, column_of, field, index_of, item, last_open, list_column, list_of, numbered, read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{reordered, split_args, split_means};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::query_name;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{
    each_or_none, ends_at, goes_on, has_element, piece, pieces_of, split, within,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events, digits, there};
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
    call: Call,
    array: Text,
    stage: Stage,
    g: Ground,
    x: Event,
    after: Events,
)
    requires
        split_args(call) == Some(array),
        split_means(query, call, stage),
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
    call: Call,
    array: Text,
    stage: Stage,
    g: Ground,
    x: Event,
    one: Event,
)
    requires
        split_args(call) == Some(array),
        split_means(query, call, stage),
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
        lemma_two_pieces(query, call, array, stage, g, x, seq![one]);
    }
}

/// Nor two events with the places of the elements swapped.
proof fn lemma_split_not_swapped(
    query: Text,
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
        split_means(query, call, stage),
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
        lemma_two_pieces(query, call, array, stage, g, x, seq![first, second]);
    }
}

/// The meaning counts a field inside an element as that element, whether or not the query
/// names it: an event that has three such elements cannot give two events.
proof fn lemma_split_counts_inside(
    query: Text,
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
        split_means(query, call, stage),
        has_element(x, array, 0),
        has_element(x, array, 1),
        has_element(x, array, 2),
    ensures
        !stage(g, seq![x], seq![first, second]),
{
    let before = seq![x];
    let after = seq![first, second];
    if stage(g, before, after) {
        let base = |g: Ground, before: Events, after: Events|
            split(super::super::super::stages::read::columns::rows_asked(g), before, array, after);
        let any = super::super::super::stages::arrays::in_any_order(base);
        let named = |name: Text| query_name(query, name);
        let made = choose|made: Events| #[trigger]
            any(g, before, made) && super::super::super::stages::named::agree_on(
                made,
                after,
                named,
            );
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
                    0 <= i < ordered.len() ==> ends_at(
                        ordered[i],
                        array,
                        #[trigger] count(ordered[i]),
                    )
                &&& #[trigger] each_or_none(ordered, pieces_of(array, count), pieces)
            };
        assert(ends_at(ordered[0], array, count(ordered[0])));
        let n = count(x);
        assert(n >= 3);
        let of = pieces_of(array, count);
        let all = Seq::new(n, |k: int| piece(x, array, k as nat));
        assert(of(x) == Some(all));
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
        assert(parts =~= seq![all]);
        seq![all].lemma_flatten_one_element();
        assert(pieces == all);
        assert(made.len() == n);
    }
}

/// So does an event whose list has two strings, where its row also has a column inside a
/// third element. The row is one of a flow as far as [`sound`] asks: nothing there rules
/// that column out. The lowering makes two events of it, so its `expand` is no node of
/// `split()`'s meaning for every row that fits.
proof fn lemma_list_and_column(q: Asked, x: Value, y: Value, z: Value, e: Event)
    requires
        q.cols.elements == Map::<Text, Text>::empty(),
        q.cols.made == Set::<Text>::empty(),
        q.cols.lists == set![list_column("a"@)],
        column(Value::Map(q.row), list_column("a"@)) == Value::List(seq![x, y]),
        column(Value::Map(q.row), "a[2].b"@) == z,
        x is Str,
        y is Str,
        z is Str,
        forall|name: Text| name.len() > 0 ==> #[trigger] e(name) == field(q, name),
    ensures
        has_element(e, "a"@, 0),
        has_element(e, "a"@, 1),
        has_element(e, "a"@, 2),
{
    reveal_strlit("a");
    reveal_strlit("a[2].b");
    reveal_strlit(".b");
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    reveal_strlit("@id");
    let a = "a"@;
    assert forall|i: nat| i < 2 implies #[trigger] has_element(e, a, i) by {
        let name = within(a, i, Seq::empty());
        let d = digit(i as int);
        assert(digits(i) =~= seq![d]);
        assert(name =~= seq!['a', '[', d, ']']);
        assert(name.drop_last() =~= seq!['a', '[', d]);
        assert(name.drop_last().drop_last() =~= seq!['a', '[']);
        reveal_with_fuel(last_open, 3);
        assert(last_open(name) == 1);
        assert(name.take(1) =~= a);
        let written = name.subrange(2, 3);
        assert(written =~= seq![d]);
        assert(numbered(name));
        assert(list_of(q, name) == Some(a));
        assert(written.drop_last() =~= Seq::empty());
        assert(digits_value(written.drop_last()) == 0);
        assert(digits_value(written) == i);
        assert(index_of(name) == Some(i));
        assert(e(name) == item(q, a, i));
        assert(there(e(name)));
    }
    assert(has_element(e, a, 2)) by {
        let name = within(a, 2, ".b"@);
        assert(digits(2) == seq!['2']);
        assert(name =~= "a[2].b"@);
        assert(name.last() == 'b');
        assert(list_of(q, name) is None);
        assert(list_column(a).last() == ']');
        assert(!q.cols.lists.contains(column_of(name)));
        assert(e(name) == read(q, name));
        assert(goes_on(".b"@));
    }
}

} // verus!
