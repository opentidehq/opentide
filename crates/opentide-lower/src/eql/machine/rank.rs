//! One order of all events that keeps time and tiebreaker, in which the events that are read stand
//! as the node breaks their ties.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::env::{Scope, Stop};
use opentide_semantics::function::sorted;
use opentide_semantics::keys::{By, as_keys, places};
use opentide_semantics::sequence::{Entry, Search, SequenceOf, Who, before, stands, turn};
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, key, keys, lemma_one_is_settled, numbers, then, turned,
};
use opentide_semantics::words::{Dir, Place, StepTies};
use vstd::prelude::*;

use super::rows::lemma_search_row;
use super::slots::lemma_read_is_asked;
use super::{at_of, event_of, is_set, stands_as};
use crate::eql::meaning::sequences::{
    all_terms, at_time, comes_before, is_one_moment, is_rank, is_timed, is_without_tiebreaker,
    row_of,
};
use crate::eql::meaning::steps::{Log, field_of, is_event_of, time_of};
use crate::eql::mirrors::{has_ties, is_read_at_all, is_told, mirrors};
use crate::told::pending::{Readings, all_of, is_ranked, is_search, is_waiting};
use crate::told::rows::{lemma_places_order, lemma_sorted_order};
use crate::told::there;
use crate::told::windowed::values_of;

verus! {

// ---- an order of all events ----
/// What an event is ordered by here: its time, or no value, and then its tiebreaker, or no value.
spec fn place_in(log: Log, i: int) -> Seq<Key> {
    seq![
        match time_of(log, row_of(log, i)) {
            Some(at) => Key::Time(at),
            None => Key::Missing,
        },
        match log.tiebreaker {
            Some(field) => key(field_of(log, field, row_of(log, i))),
            None => Key::Missing,
        },
    ]
}

/// Both parts of that, each going up, no value first.
spec fn both() -> Seq<By> {
    Seq::new(
        2,
        |j: int|
            By {
                term: |at: Scope| Ok::<Value, Stop>(Value::Missing),
                dir: Dir::Asc,
                missing: Place::First,
            },
    )
}

/// How two events stand: by time and tiebreaker, and then by their turns.
spec fn ranked_by(log: Log, broken: Seq<Entry>) -> spec_fn(int, int) -> Order {
    |i: int, j: int|
        then(
            places(both(), place_in(log, i), place_in(log, j), 2),
            numbers(
                turn(broken, Who::Events(log.events[i].behind)),
                turn(broken, Who::Events(log.events[j].behind)),
            ),
        )
}

/// It is an order, which a sort can go by.
proof fn lemma_ranked_by(log: Log, broken: Seq<Entry>)
    ensures
        forall|a: int, b: int| #[trigger]
            ranked_by(log, broken)(b, a) == turned(ranked_by(log, broken)(a, b)),
        forall|a: int, b: int, c: int|
            !(#[trigger] ranked_by(log, broken)(a, b) is After) && !(#[trigger] ranked_by(
                log,
                broken,
            )(b, c) is After) ==> !(ranked_by(log, broken)(a, c) is After),
{
    let by = ranked_by(log, broken);
    assert forall|a: int, b: int| #[trigger] by(b, a) == turned(by(a, b)) by {
        lemma_places_order(both(), place_in(log, a), place_in(log, b), place_in(log, b), 2);
    }
    assert forall|a: int, b: int, c: int|
        !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) implies !(by(
        a,
        c,
    ) is After) by {
        lemma_places_order(both(), place_in(log, a), place_in(log, b), place_in(log, c), 2);
    }
}

/// Where the first part is a time on both sides and goes up, and the second, where there is one,
/// goes up too, what the places say is the order of the times and then that of the second keys.
proof fn lemma_two_places(order: Seq<By>, a: Seq<Key>, b: Seq<Key>, at: int, other: int)
    requires
        1 <= order.len(),
        order[0].dir is Asc,
        a[0] == Key::Time(at),
        b[0] == Key::Time(other),
    ensures
        places(order, a, b, 1) == numbers(at, other),
        2 <= order.len() && a[1] is Missing && b[1] is Missing ==> places(order, a, b, 2)
            == numbers(at, other),
        2 <= order.len() && order[1].dir is Asc && !(a[1] is Missing) && !(b[1] is Missing)
            ==> places(order, a, b, 2) == then(numbers(at, other), keys(a[1], b[1])),
{
    reveal_with_fuel(places, 3);
    assert(places(order, a, b, 0) == Order::Tied);
    assert(keys(a[0], b[0]) == numbers(at, other));
    assert(places(order, a, b, 1) == numbers(at, other));
    if 2 <= order.len() && a[1] is Missing && b[1] is Missing {
        assert(places(order, a, b, 2) == places(order, a, b, 1));
    }
    if 2 <= order.len() && order[1].dir is Asc && !(a[1] is Missing) && !(b[1] is Missing) {
        assert(places(order, a, b, 2) == then(places(order, a, b, 1), keys(a[1], b[1])));
    }
}

/// Where rows of one moment are in no order, one is before another just where its event comes
/// before the other's.
pub proof fn lemma_apart(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    a: Entry,
    b: Entry,
)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        is_told(log, q, s.ties),
        all_of(x).contains(a),
        all_of(x).contains(b),
    ensures
        before(x, StepTies::Apart, a, b) <==> comes_before(log, event_of(log, a), event_of(log, b)),
{
    hide(places);
    lemma_read_place(log, q, s, r, x, a, b);
    lemma_before(log, event_of(log, a), event_of(log, b));
}

/// No event comes before itself.
pub proof fn lemma_not_before_itself(log: Log, i: int)
    ensures
        !comes_before(log, i, i),
{
    if is_timed(log, i) {
        lemma_before(log, i, i);
        let a = place_in(log, i);
        lemma_places_order(both(), a, a, a, 2);
    }
}

/// By that order one timed event is before another exactly when time and tiebreaker say so.
proof fn lemma_before(log: Log, i: int, j: int)
    requires
        is_timed(log, i),
        is_timed(log, j),
    ensures
        comes_before(log, i, j) <==> places(
            both(),
            place_in(log, i),
            place_in(log, j),
            2,
        ) is Before,
{
    hide(places);
    hide(keys);
    let (a, b) = (place_in(log, i), place_in(log, j));
    lemma_two_places(both(), a, b, at_time(log, i), at_time(log, j));
    if let Some(field) = log.tiebreaker {
        let (m, n) = (
            key(field_of(log, field, row_of(log, i))),
            key(field_of(log, field, row_of(log, j))),
        );
        assert(a[1] == m && b[1] == n);
        if m is Missing || n is Missing {
            lemma_missing_places(a, b, at_time(log, i), at_time(log, j));
        }
    } else {
        assert(a[1] is Missing && b[1] is Missing);
    }
}

/// No value stands first, as it does by the keys themselves.
proof fn lemma_missing_places(a: Seq<Key>, b: Seq<Key>, at: int, other: int)
    requires
        a[0] == Key::Time(at),
        b[0] == Key::Time(other),
        a[1] is Missing || b[1] is Missing,
    ensures
        places(both(), a, b, 2) == then(numbers(at, other), keys(a[1], b[1])),
{
    reveal_with_fuel(places, 3);
    assert(places(both(), a, b, 0) == Order::Tied);
    assert(keys(a[0], b[0]) == numbers(at, other));
    assert(places(both(), a, b, 1) == numbers(at, other));
}

// ---- the rows that are read ----
/// A field that has a value is some key.
pub(in crate::eql) proof fn lemma_held_key(log: Log, name: Text, row: Record)
    requires
        there(field_of(log, name, row)),
    ensures
        !(key(field_of(log, name, row)) is Missing),
{
    let v = field_of(log, name, row);
    let held = opentide_semantics::value::column(
        Value::Map(row),
        crate::eql::meaning::column_of(name),
    );
    assert(v == opentide_semantics::value::one(held)) by {
        assert(crate::eql::meaning::read_as(Seq::empty(), name) == name);
    }
    lemma_one_is_settled(held);
}

/// The places of two rows stand in the node's order as their events stand here.
proof fn lemma_read_place(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    a: Entry,
    b: Entry,
)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        is_told(log, q, s.ties),
        all_of(x).contains(a),
        all_of(x).contains(b),
    ensures
        is_timed(log, event_of(log, a)),
        is_timed(log, event_of(log, b)),
        places(x.seq.order, a.place, b.place, x.seq.order.len()) == places(
            both(),
            place_in(log, event_of(log, a)),
            place_in(log, event_of(log, b)),
            2,
        ),
{
    hide(places);
    hide(keys);
    lemma_search_row(log, q, s, r, x, a);
    lemma_search_row(log, q, s, r, x, b);
    let (i, j) = (event_of(log, a), event_of(log, b));
    lemma_read_values(log, q, s, r, a);
    lemma_read_values(log, q, s, r, b);
    let order = x.seq.order;
    let (m, k) = (place_in(log, i), place_in(log, j));
    let (at, other) = (at_time(log, i), at_time(log, j));
    assert(m[0] == Key::Time(at) && k[0] == Key::Time(other));
    assert(a.place[0] == m[0] && b.place[0] == k[0]);
    assert(order[0].dir is Asc);
    lemma_two_places(order, a.place, b.place, at, other);
    lemma_two_places(both(), m, k, at, other);
    if log.tiebreaker is Some {
        assert(order.len() == 2);
        assert(order[1].dir is Asc);
        assert(a.place[1] == m[1] && b.place[1] == k[1]);
        assert(!(m[1] is Missing) && !(k[1] is Missing));
    } else {
        assert(order.len() == 1);
        assert(m[1] is Missing && k[1] is Missing);
    }
}

/// The place of a row that is read holds its event's time and tiebreaker.
proof fn lemma_read_values(log: Log, q: Sequence, s: SequenceOf, r: Readings, a: Entry)
    requires
        mirrors(log, q, s, r),
        is_told(log, q, s.ties),
        0 <= event_of(log, a) < log.events.len(),
        a.tuple == log.events[event_of(log, a)],
        a.place == as_keys(values_of(r.order, a.tuple.row)),
        is_read_at_all(log, q, event_of(log, a)),
    ensures
        is_timed(log, event_of(log, a)),
        a.place[0] == place_in(log, event_of(log, a))[0],
        log.tiebreaker is Some ==> a.place[1] == place_in(log, event_of(log, a))[1] && !(place_in(
            log,
            event_of(log, a),
        )[1] is Missing),
{
    let i = event_of(log, a);
    let row = row_of(log, i);
    assert(a.tuple.row == row);
    let m = lemma_read_is_asked(log, q, i);
    assert(values_of(r.order, row)[0] == (r.order[0])(row));
    assert(time_of(log, row) is Some);
    assert(field_of(log, log.timestamp, row) == Value::Time(at_time(log, i)));
    if let Some(field) = log.tiebreaker {
        assert(values_of(r.order, row)[1] == (r.order[1])(row));
        assert(is_event_of(log, q.by@, all_terms(q)[m], row_of(log, i)));
        assert(there(field_of(log, field, row)));
        lemma_held_key(log, field, row);
    }
}

// ---- the order of the events ----
/// Each event has a place in an order of the events.
pub proof fn lemma_place_of(log: Log, rank: Seq<int>, i: int)
    requires
        is_rank(log, rank),
        0 <= i < log.events.len(),
    ensures
        rank.contains(i),
        0 <= rank.index_of(i) < rank.len(),
        rank[rank.index_of(i)] == i,
{
    let n = log.events.len() as int;
    let all = vstd::set_lib::set_int_range(0, n);
    vstd::set_lib::lemma_int_range(0, n);
    rank.unique_seq_to_set();
    assert(rank.to_set().subset_of(all)) by {
        assert forall|j: int| #[trigger] rank.to_set().contains(j) implies all.contains(j) by {
            let a = choose|a: int| 0 <= a < rank.len() && rank[a] == j;
            assert(0 <= rank[a] < log.events.len());
        }
    }
    vstd::set_lib::lemma_subset_equality(rank.to_set(), all);
    assert(all.contains(i));
    assert(rank.to_set().contains(i));
}

/// All events sorted so.
spec fn sorted_events(log: Log, broken: Seq<Entry>) -> Seq<int> {
    sorted(Seq::new(log.events.len(), |i: int| i), ranked_by(log, broken))
}

/// That keeps time and tiebreaker, and none stands after a later one.
proof fn lemma_sorted_events(log: Log, broken: Seq<Entry>)
    ensures
        is_rank(log, sorted_events(log, broken)),
        forall|a: int, b: int|
            0 <= a < b < sorted_events(log, broken).len() ==> !(ranked_by(log, broken)(
                #[trigger] sorted_events(log, broken)[a],
                #[trigger] sorted_events(log, broken)[b],
            ) is After),
{
    hide(places);
    let n = log.events.len();
    let items = Seq::new(n, |i: int| i);
    let by = ranked_by(log, broken);
    let of = |i: int| i;
    lemma_ranked_by(log, broken);
    assert forall|i: int, j: int| 0 <= i < j < items.len() implies of(#[trigger] items[i]) != of(
        #[trigger] items[j],
    ) by {}
    lemma_sorted_order(items, by, of);
    let rank = sorted(items, by);
    assert(rank == sorted_events(log, broken));
    assert forall|a: int| 0 <= a < rank.len() implies 0 <= #[trigger] rank[a]
        < log.events.len() by {
        assert(items.contains(sorted(items, by)[a]));
    }
    assert(rank.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < rank.len() && 0 <= b < rank.len() && a != b implies rank[a] != rank[b] by {
            if a < b {
                assert(of(sorted(items, by)[a]) != of(sorted(items, by)[b]));
            } else {
                assert(of(sorted(items, by)[b]) != of(sorted(items, by)[a]));
            }
        }
    }
    assert forall|a: int, b: int| 0 <= a < b < rank.len() implies !(by(
        #[trigger] rank[a],
        #[trigger] rank[b],
    ) is After) by {
        assert(!(by(sorted(items, by)[a], sorted(items, by)[b]) is After));
    }
    assert forall|a: int, b: int| 0 <= a < b < rank.len() implies !comes_before(
        log,
        #[trigger] rank[b],
        #[trigger] rank[a],
    ) by {
        assert(!(by(rank[a], rank[b]) is After));
        if comes_before(log, rank[b], rank[a]) {
            lemma_before(log, rank[b], rank[a]);
            assert(by(rank[b], rank[a]) is Before);
            assert(by(rank[a], rank[b]) == turned(by(rank[b], rank[a])));
        }
    }
}

/// Such an order.
pub proof fn lemma_rank(log: Log, q: Sequence, s: SequenceOf, r: Readings, x: Search) -> (rank: Seq<
    int,
>)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        is_told(log, q, s.ties),
        is_ranked(x),
    ensures
        is_rank(log, rank),
        stands_as(log, x, rank),
{
    let rank = sorted_events(log, x.broken);
    lemma_sorted_events(log, x.broken);
    assert forall|a: Entry, b: Entry|
        #![trigger all_of(x).contains(a), all_of(x).contains(b)]
        all_of(x).contains(a) && all_of(x).contains(b) && turn(x.broken, a.who) < turn(
            x.broken,
            b.who,
        ) implies at_of(log, rank, a) < at_of(log, rank, b) by {
        lemma_rank_stands(log, q, s, r, x, a, b);
    }
    rank
}

/// In it a row with a lower turn than another stands first.
proof fn lemma_rank_stands(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    a: Entry,
    b: Entry,
)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        is_told(log, q, s.ties),
        is_ranked(x),
        all_of(x).contains(a),
        all_of(x).contains(b),
        turn(x.broken, a.who) < turn(x.broken, b.who),
    ensures
        at_of(log, sorted_events(log, x.broken), a) < at_of(log, sorted_events(log, x.broken), b),
{
    hide(places);
    let rank = sorted_events(log, x.broken);
    let by = ranked_by(log, x.broken);
    lemma_sorted_events(log, x.broken);
    lemma_ranked_by(log, x.broken);
    lemma_search_row(log, q, s, r, x, a);
    lemma_search_row(log, q, s, r, x, b);
    let (i, j) = (event_of(log, a), event_of(log, b));
    lemma_place_of(log, rank, i);
    lemma_place_of(log, rank, j);
    lemma_not_after(log, q, s, r, x, a, b);
    assert(a.who != b.who);
    assert(i != j);
    assert(by(i, j) is Before);
    assert(by(j, i) == turned(by(i, j)));
    let (m, k) = (rank.index_of(i), rank.index_of(j));
    if k < m {
        assert(!(by(rank[k], rank[m]) is After));
    }
}

/// A row with a lower turn than another does not stand after it by the order.
proof fn lemma_not_after(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    a: Entry,
    b: Entry,
)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        is_told(log, q, s.ties),
        is_ranked(x),
        all_of(x).contains(a),
        all_of(x).contains(b),
        turn(x.broken, a.who) < turn(x.broken, b.who),
    ensures
        !(places(x.seq.order, a.place, b.place, x.seq.order.len()) is After),
        !(places(
            both(),
            place_in(log, event_of(log, a)),
            place_in(log, event_of(log, b)),
            2,
        ) is After),
{
    let all = all_of(x);
    let i = choose|i: int| 0 <= i < all.len() && all[i] == a;
    let j = choose|j: int| 0 <= j < all.len() && all[j] == b;
    let (order, n) = (x.seq.order, x.seq.order.len());
    assert(places(order, all[j].place, all[i].place, n) is Before ==> turn(x.broken, all[j].who)
        < turn(x.broken, all[i].who));
    lemma_places_order(order, a.place, b.place, b.place, n);
    lemma_read_place(log, q, s, r, x, a, b);
}

/// How two rows of a search stand is how their events stand in that order.
pub proof fn lemma_stands(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    a: Entry,
    b: Entry,
)
    requires
        is_set(log, q, s, r, x, rank),
        all_of(x).contains(a),
        all_of(x).contains(b),
    ensures
        stands(x, x.seq.ties, a, b) == numbers(at_of(log, rank, a), at_of(log, rank, b)),
{
    let (order, n) = (x.seq.order, x.seq.order.len());
    let (m, k) = (turn(x.broken, a.who), turn(x.broken, b.who));
    lemma_search_row(log, q, s, r, x, a);
    lemma_search_row(log, q, s, r, x, b);
    let (i, j) = (event_of(log, a), event_of(log, b));
    lemma_places_order(order, a.place, b.place, b.place, n);
    assert(x.seq.ties is Pick || x.seq.ties is Apart);
    if a.who == b.who {
        if i < j {
            assert(log.events[i].behind != log.events[j].behind);
        } else if j < i {
            assert(log.events[j].behind != log.events[i].behind);
        }
        assert(a.place == b.place);
    } else {
        assert(m != k) by {
            let all = all_of(x);
            let g = choose|g: int| 0 <= g < all.len() && all[g] == a;
            let h = choose|h: int| 0 <= h < all.len() && all[h] == b;
            assert(turn(x.broken, all[g].who) == turn(x.broken, all[h].who) ==> all[g].who
                == all[h].who);
        }
        assert(all_of(x).contains(a) && all_of(x).contains(b));
        if m < k {
            lemma_not_after(log, q, s, r, x, a, b);
        } else {
            lemma_not_after(log, q, s, r, x, b, a);
        }
        if places(order, a.place, b.place, n) is Tied && x.seq.ties is Apart {
            lemma_read_place(log, q, s, r, x, a, b);
            lemma_read_place(log, q, s, r, x, b, a);
            lemma_before(log, i, j);
            lemma_before(log, j, i);
            assert(is_one_moment(log, i, j));
            assert(is_one_moment(log, j, i));
            assert(is_read_at_all(log, q, i) && is_read_at_all(log, q, j));
            assert(i != j);
            assert(has_ties(log, q)) by {
                if i < j {
                    assert(is_read_at_all(log, q, i) && is_read_at_all(log, q, j));
                } else {
                    assert(is_read_at_all(log, q, j) && is_read_at_all(log, q, i));
                }
            }
        }
    }
}

} // verus!
