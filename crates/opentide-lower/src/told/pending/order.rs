//! The one order of all rows of a waiting sequence, as the engine breaks the
//! ties, and the ends of an occurrence in it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::told::lemma_is_order;
#[cfg(verus_keep_ghost)]
use crate::told::pending::read::{
    lemma_all_read, lemma_flatten_has, lemma_in_either, lemma_places_turn, lemma_rearranged_has,
    lemma_same_row, lemma_sorted_apart, read_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::pending::{
    Readings, all_of, is_ranked, is_search, is_waiting, reads, rearranged, rows_agree,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::chained;
#[cfg(verus_keep_ghost)]
use crate::told::windowed::values_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Site, is_order, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::sorted;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{By, places};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, before, by_event, end_of, once_each, stands, turn,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::stood::lemma_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Text, key, lemma_one_is_settled, lemma_one_is_the_same_key, turned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::StepTies;
use vstd::prelude::*;

verus! {

// ---- the one order of all rows ----
/// Each different row once, as the engine broke the ties.
pub open spec fn ties_broken(e: Env, site: Site, order: Seq<By>, all: Seq<Entry>) -> Seq<Entry> {
    sorted(
        shuffled(e, site, sorted(once_each(all), by_event(e.came))),
        |a: Entry, b: Entry| places(order, a.place, b.place, order.len()),
    )
}

/// The same items in another order, mapped, are the same ones mapped.
pub(crate) proof fn lemma_map_multiset<A, B>(a: Seq<A>, b: Seq<A>, f: spec_fn(A) -> B)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.map_values(f).to_multiset() == b.map_values(f).to_multiset(),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;

    assert(a.len() == a.to_multiset().len() && b.len() == b.to_multiset().len());
    if a.len() == 0 {
        assert(a.map_values(f) =~= b.map_values(f));
    } else {
        let x = a.last();
        assert(a.contains(x)) by {
            assert(a[a.len() - 1] == x);
        }
        assert(b.to_multiset().count(x) > 0);
        let j = choose|j: int| 0 <= j < b.len() && b[j] == x;
        let (less, other) = (a.drop_last(), b.remove(j));
        assert(less =~= a.remove(a.len() - 1));
        assert(less.to_multiset() == a.to_multiset().remove(x));
        assert(other.to_multiset() == b.to_multiset().remove(x));
        lemma_map_multiset(less, other, f);
        let (ma, mb) = (a.map_values(f), b.map_values(f));
        assert(ma =~= less.map_values(f).push(f(x)));
        assert(other.map_values(f) =~= mb.remove(j));
        assert(mb[j] == f(x));
        assert(mb.remove(j).to_multiset() == mb.to_multiset().remove(f(x)));
        assert(ma.to_multiset() == less.map_values(f).to_multiset().insert(f(x)));
        assert(mb.contains(f(x)));
        assert(mb.to_multiset().count(f(x)) > 0);
        assert(ma.to_multiset() =~= mb.to_multiset());
    }
}

/// Two orders of as many items are the same numbers.
pub(crate) proof fn lemma_orders_bag(a: Seq<int>, b: Seq<int>, n: nat)
    requires
        is_order(a, n),
        is_order(b, n),
    ensures
        a.to_multiset() == b.to_multiset(),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    lemma_is_order(a, n);
    lemma_is_order(b, n);
    a.lemma_multiset_has_no_duplicates();
    b.lemma_multiset_has_no_duplicates();
    assert(a.to_multiset() =~= b.to_multiset()) by {
        assert forall|i: int| #[trigger] a.to_multiset().count(i) == b.to_multiset().count(i) by {
            vstd::seq_lib::to_multiset_contains(a, i);
            vstd::seq_lib::to_multiset_contains(b, i);
            assert(a.contains(i) <==> b.contains(i));
        }
    }
}

/// The order that the engine picks has each item as often as it stood.
pub(crate) proof fn lemma_shuffled_multiset<T>(e: Env, site: Site, items: Seq<T>)
    ensures
        shuffled(e, site, items).to_multiset() == items.to_multiset(),
{
    let n = items.len();
    let order = picked(e, site, n);
    let ids = Seq::new(n, |i: int| i);
    assert(is_order(ids, n));
    assert(is_order(order, n));
    lemma_orders_bag(order, ids, n);
    let at = |i: int| items[i];
    lemma_map_multiset(order, ids, at);
    assert(ids.map_values(at) =~= items);
    assert(shuffled(e, site, items) =~= order.map_values(at));
}

/// So one that held nothing twice holds nothing twice, and the same items.
proof fn lemma_shuffled_apart<T>(e: Env, site: Site, items: Seq<T>)
    requires
        items.no_duplicates(),
    ensures
        shuffled(e, site, items).no_duplicates(),
        forall|x: T| #[trigger] shuffled(e, site, items).contains(x) <==> items.contains(x),
{
    broadcast use vstd::multiset::group_multiset_axioms;

    let out = shuffled(e, site, items);
    lemma_shuffled_multiset(e, site, items);
    items.lemma_multiset_has_no_duplicates();
    assert forall|x: T| out.to_multiset().contains(x) implies out.to_multiset().count(x) == 1 by {}
    out.lemma_multiset_has_no_duplicates_conv();
    assert forall|x: T| #[trigger] out.contains(x) <==> items.contains(x) by {
        vstd::seq_lib::to_multiset_contains(out, x);
        vstd::seq_lib::to_multiset_contains(items, x);
    }
}

/// What `once_each` keeps is of the rows, no two the same row.
proof fn lemma_once_each(rows: Seq<Entry>)
    ensures
        forall|i: int|
            0 <= i < once_each(rows).len() ==> rows.contains(#[trigger] once_each(rows)[i]),
        forall|i: int, j: int|
            0 <= i < j < once_each(rows).len() ==> (#[trigger] once_each(rows)[i]).who != (
            #[trigger] once_each(rows)[j]).who,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let (front, last) = (rows.drop_last(), rows.last());
        lemma_once_each(front);
        let before = once_each(front);
        let out = once_each(rows);
        let known = exists|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == last.who;
        assert(out == if known {
            before
        } else {
            before.push(last)
        });
        assert forall|i: int| 0 <= i < out.len() implies rows.contains(#[trigger] out[i]) by {
            if i < before.len() {
                assert(front.contains(before[i]));
                let g = choose|g: int| 0 <= g < front.len() && front[g] == before[i];
                assert(rows[g] == out[i]);
            } else {
                assert(rows[rows.len() - 1] == out[i]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < out.len() implies (#[trigger] out[i]).who != (
        #[trigger] out[j]).who by {
            if j < before.len() {
                assert(out[i] == before[i] && out[j] == before[j]);
            } else {
                assert(out[i] == before[i] && out[j] == last);
            }
        }
    }
}

/// Each row has one of the same kept.
proof fn lemma_once_each_has(rows: Seq<Entry>, g: int)
    requires
        0 <= g < rows.len(),
    ensures
        exists|i: int|
            0 <= i < once_each(rows).len() && (#[trigger] once_each(rows)[i]).who == rows[g].who,
    decreases rows.len(),
{
    let (front, last) = (rows.drop_last(), rows.last());
    let before = once_each(front);
    let out = once_each(rows);
    let known = exists|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == last.who;
    assert(out == if known {
        before
    } else {
        before.push(last)
    });
    if g < front.len() {
        assert(front[g] == rows[g]);
        lemma_once_each_has(front, g);
        let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == front[g].who;
        assert(out[i] == before[i]);
    } else if known {
        let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == last.who;
        assert(out[i] == before[i]);
    } else {
        assert(out[before.len() as int] == last);
    }
}

/// How events order rows is an order.
proof fn lemma_by_event(came: Seq<Text>)
    ensures
        forall|a: Entry, b: Entry| #[trigger] by_event(came)(b, a) == turned(by_event(came)(a, b)),
        forall|a: Entry, b: Entry, c: Entry|
            !(#[trigger] by_event(came)(a, b) is After) && !(#[trigger] by_event(came)(
                b,
                c,
            ) is After) ==> !(by_event(came)(a, c) is After),
{
}

/// The rows as the ties are broken: no row twice, only rows that were there,
/// and none before one that it stands after.
proof fn lemma_broken(e: Env, site: Site, x: Search, all: Seq<Entry>)
    ensures
        ties_broken(e, site, x.seq.order, all).no_duplicates(),
        forall|b: Entry| #[trigger]
            ties_broken(e, site, x.seq.order, all).contains(b) <==> once_each(all).contains(b),
        forall|i: int, j: int|
            0 <= i < j < ties_broken(e, site, x.seq.order, all).len() ==> !(places(
                x.seq.order,
                (#[trigger] ties_broken(e, site, x.seq.order, all)[i]).place,
                (#[trigger] ties_broken(e, site, x.seq.order, all)[j]).place,
                x.seq.order.len(),
            ) is After),
{
    let order = x.seq.order;
    let once = once_each(all);
    lemma_once_each(all);
    assert(once.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < once.len() && 0 <= j < once.len() && i != j implies once[i] != once[j] by {
            if i < j {
                assert(once[i].who != once[j].who);
            } else {
                assert(once[j].who != once[i].who);
            }
        }
    }
    lemma_by_event(e.came);
    lemma_sorted_apart(once, by_event(e.came));
    let first = sorted(once, by_event(e.came));
    lemma_shuffled_apart(e, site, first);
    let mixed = shuffled(e, site, first);
    let by = |a: Entry, b: Entry| places(order, a.place, b.place, order.len());
    lemma_places_turn(x);
    assert forall|a: Entry, b: Entry| #[trigger] by(b, a) == turned(by(a, b)) by {
        assert(places(order, b.place, a.place, order.len()) == turned(
            places(order, a.place, b.place, order.len()),
        ));
    }
    assert forall|a: Entry, b: Entry, c: Entry|
        !(#[trigger] by(a, b) is After) && !(#[trigger] by(b, c) is After) implies !(by(
        a,
        c,
    ) is After) by {
        assert(chained(
            places(order, a.place, b.place, order.len()),
            places(order, b.place, c.place, order.len()),
            places(order, a.place, c.place, order.len()),
        ));
    }
    lemma_sorted_apart(mixed, by);
    let out = sorted(mixed, by);
    assert(ties_broken(e, site, order, all) == out);
    assert forall|i: int, j: int| 0 <= i < j < out.len() implies !(places(
        order,
        (#[trigger] out[i]).place,
        (#[trigger] out[j]).place,
        order.len(),
    ) is After) by {
        assert(!(by(out[i], out[j]) is After));
    }
}

/// Where each row stands once, its turn is its place among them.
proof fn lemma_turn(broken: Seq<Entry>, k: int)
    requires
        0 <= k < broken.len(),
        forall|i: int, j: int|
            0 <= i < j < broken.len() ==> (#[trigger] broken[i]).who != (#[trigger] broken[j]).who,
    ensures
        turn(broken, broken[k].who) == k,
    decreases broken.len(),
{
    if k < broken.len() - 1 {
        let less = broken.drop_last();
        assert(broken[k].who != broken[broken.len() - 1].who);
        assert forall|i: int, j: int| 0 <= i < j < less.len() implies (#[trigger] less[i]).who != (
        #[trigger] less[j]).who by {
            assert(less[i] == broken[i] && less[j] == broken[j]);
        }
        lemma_turn(less, k);
    }
}

/// The rows of a search are those of the tables as they were before the engine
/// picked an order for each.
proof fn lemma_same_rows(x: Search, tables: Seq<Seq<Entry>>, row: Entry)
    requires
        tables.len() == x.tables.len(),
        forall|n: int| 0 <= n < tables.len() ==> rearranged(x.tables[n], #[trigger] tables[n]),
    ensures
        all_of(x).contains(row) <==> (tables.flatten() + x.until).contains(row),
{
    lemma_in_either(x.tables.flatten(), x.until, row);
    lemma_in_either(tables.flatten(), x.until, row);
    lemma_flatten_has(x.tables, row);
    lemma_flatten_has(tables, row);
    assert forall|n: int| 0 <= n < tables.len() implies (#[trigger] x.tables[n]).contains(row)
        == tables[n].contains(row) by {
        lemma_rearranged_has(x.tables[n], tables[n], row);
    }
    if x.tables.flatten().contains(row) {
        let n = choose|n: int| 0 <= n < x.tables.len() && (#[trigger] x.tables[n]).contains(row);
        assert(tables[n].contains(row));
    }
    if tables.flatten().contains(row) {
        let n = choose|n: int| 0 <= n < tables.len() && (#[trigger] tables[n]).contains(row);
        assert(x.tables[n].contains(row));
    }
}

/// Where a row of the search stands among the rows as the ties are broken.
proof fn lemma_stands_at(
    x: Search,
    s: SequenceOf,
    r: Readings,
    e: Env,
    site: Site,
    tables: Seq<Seq<Entry>>,
    a: Entry,
) -> (k: int)
    requires
        is_search(x, s, r),
        rows_agree(x),
        tables.len() == x.tables.len(),
        forall|n: int| 0 <= n < tables.len() ==> rearranged(x.tables[n], #[trigger] tables[n]),
        x.broken == ties_broken(e, site, x.seq.order, tables.flatten() + x.until),
        all_of(x).contains(a),
    ensures
        0 <= k < x.broken.len(),
        turn(x.broken, a.who) == k,
        x.broken[k].who == a.who,
        x.broken[k].place == a.place,
{
    let all = tables.flatten() + x.until;
    let once = once_each(all);
    let broken = x.broken;
    lemma_once_each(all);
    lemma_broken(e, site, x, all);
    lemma_same_rows(x, tables, a);
    let g = choose|g: int| 0 <= g < all.len() && all[g] == a;
    lemma_once_each_has(all, g);
    let h = choose|h: int| 0 <= h < once.len() && (#[trigger] once[h]).who == all[g].who;
    assert(once.contains(once[h]));
    assert(broken.contains(once[h]));
    let k = choose|k: int| 0 <= k < broken.len() && broken[k] == once[h];
    assert forall|i: int, j: int| 0 <= i < j < broken.len() implies (#[trigger] broken[i]).who != (
    #[trigger] broken[j]).who by {
        assert(broken.contains(broken[i]) && broken.contains(broken[j]));
        let p = choose|p: int| 0 <= p < once.len() && once[p] == broken[i];
        let q = choose|q: int| 0 <= q < once.len() && once[q] == broken[j];
        assert(broken[i] != broken[j]);
        if p < q {
            assert(once[p].who != once[q].who);
        } else {
            assert(once[q].who != once[p].who);
        }
    }
    lemma_turn(broken, k);
    assert(all.contains(once[h]));
    lemma_same_rows(x, tables, once[h]);
    lemma_same_row(x, s, r, once[h], a);
    k
}

/// The ties as the engine breaks them make one order of the rows that keeps
/// `order`.
pub proof fn lemma_ranked(
    x: Search,
    s: SequenceOf,
    r: Readings,
    e: Env,
    site: Site,
    tables: Seq<Seq<Entry>>,
)
    requires
        is_search(x, s, r),
        rows_agree(x),
        tables.len() == x.tables.len(),
        forall|n: int| 0 <= n < tables.len() ==> rearranged(x.tables[n], #[trigger] tables[n]),
        x.broken == ties_broken(e, site, x.seq.order, tables.flatten() + x.until),
    ensures
        is_ranked(x),
{
    let all = all_of(x);
    let order = x.seq.order;
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() implies {
        &&& turn(x.broken, (#[trigger] all[i]).who) == turn(x.broken, (#[trigger] all[j]).who)
            ==> all[i].who == all[j].who
        &&& places(order, all[i].place, all[j].place, order.len()) is Before ==> turn(
            x.broken,
            all[i].who,
        ) < turn(x.broken, all[j].who)
    } by {
        assert(all.contains(all[i]) && all.contains(all[j]));
        let a = lemma_stands_at(x, s, r, e, site, tables, all[i]);
        let b = lemma_stands_at(x, s, r, e, site, tables, all[j]);
        lemma_places_turn(x);
        let (p, q) = (all[i].place, all[j].place);
        assert(places(order, q, p, order.len()) == turned(places(order, p, q, order.len())));
        if places(order, p, q, order.len()) is Before && a >= b {
            if a == b {
                assert(p == q);
                assert(places(order, p, p, order.len()) == turned(
                    places(order, p, p, order.len()),
                ));
            } else {
                lemma_broken(e, site, x, tables.flatten() + x.until);
                assert(!(places(
                    order,
                    x.broken[b].place,
                    x.broken[a].place,
                    order.len(),
                ) is After));
            }
        }
    }
}

// ---- the first and the last row of an occurrence ----
/// Places that are tied are the same.
proof fn lemma_tied_places(order: Seq<By>, a: Seq<Key>, b: Seq<Key>, n: nat)
    requires
        places(order, a, b, n) is Tied,
        n <= order.len(),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_tied_places(order, a, b, i as nat);
        lemma_keys(a[i], b[i]);
    }
}

/// Each row is before the next one.
pub open spec fn each_before(x: Search, found: Found) -> bool {
    forall|i: int, j: int|
        #![trigger found[i], found[j]]
        0 <= i && j == i + 1 && j < found.len() ==> before(x, x.seq.ties, found[i], found[j])
}

/// Then each is before every later one.
proof fn lemma_each_earlier(x: Search, found: Found, i: int, j: int)
    requires
        each_before(x, found),
        !x.seq.reuse,
        !(x.seq.ties is Together),
        0 <= i < j < found.len(),
    ensures
        stands(x, x.seq.ties, found[i], found[j]) is Before,
    decreases j - i,
{
    let h = j - 1;
    assert(before(x, x.seq.ties, found[h], found[j]));
    if i < j - 1 {
        lemma_each_earlier(x, found, i, j - 1);
        lemma_places_turn(x);
        let order = x.seq.order;
        assert(chained(
            places(order, found[i].place, found[j - 1].place, order.len()),
            places(order, found[j - 1].place, found[j].place, order.len()),
            places(order, found[i].place, found[j].place, order.len()),
        ));
    }
}

/// How a later row stands to an earlier one, under any way to treat ties.
proof fn lemma_later(x: Search, ties: StepTies, a: Entry, b: Entry)
    requires
        stands(x, x.seq.ties, a, b) is Before,
        !(x.seq.ties is Together),
    ensures
        !(stands(x, ties, b, a) is Before),
        ties is Pick || !(x.seq.ties is Pick) ==> stands(x, ties, b, a) is After,
        !(stands(x, ties, b, a) is After) ==> places(
            x.seq.order,
            a.place,
            b.place,
            x.seq.order.len(),
        ) is Tied,
{
    lemma_places_turn(x);
    let order = x.seq.order;
    assert(places(order, b.place, a.place, order.len()) == turned(
        places(order, a.place, b.place, order.len()),
    ));
}

/// Rows at one place stand alike to any other.
proof fn lemma_same_place(x: Search, ties: StepTies, a: Entry, b: Entry, other: Entry)
    requires
        !(ties is Pick),
        a.place == b.place,
    ensures
        stands(x, ties, other, a) == stands(x, ties, other, b),
{
}

/// Without its last row, each row of an occurrence is still before the next.
proof fn lemma_front_before(x: Search, found: Found)
    requires
        each_before(x, found),
        found.len() > 0,
    ensures
        each_before(x, found.drop_last()),
{
    let front = found.drop_last();
    assert forall|i: int, j: int| 0 <= i && j == i + 1 && j < front.len() implies before(
        x,
        x.seq.ties,
        #[trigger] front[i],
        #[trigger] front[j],
    ) by {
        assert(front[i] == found[i] && front[j] == found[j]);
    }
}

/// Where each row of an occurrence is before the next, its first row is the
/// first of them under every way to treat ties.
proof fn lemma_first_end(x: Search, found: Found, ties: StepTies)
    requires
        !x.seq.reuse,
        !(x.seq.ties is Together),
        found.len() > 0,
        each_before(x, found),
    ensures
        end_of(x, ties, found, false) == found[0],
    decreases found.len(),
{
    let n = found.len();
    if n > 1 {
        let front = found.drop_last();
        lemma_front_before(x, found);
        lemma_first_end(x, front, ties);
        assert(front[0] == found[0]);
        lemma_each_earlier(x, found, 0, n - 1);
        lemma_later(x, ties, found[0], found.last());
    }
}

/// Its last row is the last of them where the ties are broken as the rows were
/// taken, and otherwise one at the same place.
proof fn lemma_last_end(x: Search, found: Found, ties: StepTies)
    requires
        !x.seq.reuse,
        !(x.seq.ties is Together),
        found.len() > 0,
        each_before(x, found),
        forall|i: int|
            0 <= i < found.len() ==> (#[trigger] found[i]).place.len() == x.seq.order.len(),
    ensures
        ties is Pick || !(x.seq.ties is Pick) ==> end_of(x, ties, found, true) == found.last(),
        found.contains(end_of(x, ties, found, true)),
        end_of(x, ties, found, true).place == found.last().place,
    decreases found.len(),
{
    let n = found.len();
    let last = found.last();
    assert(found[n - 1] == last);
    if n == 1 {
        assert(found[0] == last);
    } else {
        let front = found.drop_last();
        lemma_front_before(x, found);
        assert forall|i: int| 0 <= i < front.len() implies (#[trigger] front[i]).place.len()
            == x.seq.order.len() by {
            assert(front[i] == found[i]);
        }
        lemma_last_end(x, front, ties);
        let best = end_of(x, ties, front, true);
        let g = choose|g: int| 0 <= g < front.len() && front[g] == best;
        assert(found[g] == best);
        let near_last = found[n - 2];
        assert(front.last() == near_last);
        lemma_each_earlier(x, found, n - 2, n - 1);
        lemma_later(x, ties, near_last, last);
        if !(ties is Pick) {
            lemma_same_place(x, ties, best, near_last, last);
        }
        assert(end_of(x, ties, found, true) == if stands(x, ties, last, best) is After {
            last
        } else {
            best
        });
        if !(stands(x, ties, last, best) is After) {
            let order = x.seq.order;
            lemma_tied_places(order, near_last.place, last.place, order.len());
            assert(near_last.place =~= last.place);
        }
    }
}

/// Where each row of an occurrence is before the next, its first and last rows
/// are its ends; a step that does not break ties as the rows were taken has a
/// last row at the same place.
pub proof fn lemma_ends(x: Search, s: SequenceOf, r: Readings, found: Found, ties: StepTies)
    requires
        is_waiting(s),
        reads(s, r, x.at.of),
        is_search(x, s, r),
        found.len() > 0,
        each_before(x, found),
        forall|i: int| 0 <= i < found.len() ==> all_of(x).contains(#[trigger] found[i]),
    ensures
        end_of(x, ties, found, false) == found[0],
        ties is Pick || !(x.seq.ties is Pick) ==> end_of(x, ties, found, true) == found.last(),
        found.contains(end_of(x, ties, found, true)),
        end_of(x, ties, found, true).place == found.last().place,
        key(end_of(x, ties, found, true).at) == key(found.last().at),
        found.last().at is Time ==> end_of(x, ties, found, true).at == found.last().at,
{
    assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i]).place.len()
        == x.seq.order.len() by {
        lemma_all_read(x, s, r, found[i]);
        assert(r.order.len() == s.order.len());
    }
    lemma_first_end(x, found, ties);
    lemma_last_end(x, found, ties);
    let best = end_of(x, ties, found, true);
    let g = choose|g: int| 0 <= g < found.len() && found[g] == best;
    lemma_all_read(x, s, r, found[g]);
    assert(found[found.len() - 1] == found.last());
    lemma_all_read(x, s, r, found.last());
    lemma_same_time(r, best, found.last());
}

/// Rows at the same place have the same time, as keys; a time is that very one.
proof fn lemma_same_time(r: Readings, a: Entry, b: Entry)
    requires
        read_of(r, a),
        read_of(r, b),
        a.place == b.place,
        r.order.len() > 0,
    ensures
        key(a.at) == key(b.at),
        b.at is Time ==> a.at == b.at,
{
    let (va, vb) = (values_of(r.order, a.tuple.row)[0], values_of(r.order, b.tuple.row)[0]);
    assert(a.place[0] == key(va) && b.place[0] == key(vb));
    lemma_one_is_the_same_key(va);
    lemma_one_is_the_same_key(vb);
    lemma_one_is_settled(va);
}

} // verus!
