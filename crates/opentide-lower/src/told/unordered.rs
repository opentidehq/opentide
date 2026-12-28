//! What a `sequence` finds whose steps stand in any order, one occurrence for each key: a row of
//! each step, all of one key, and different rows unless `reuse` is on. A row may have several keys,
//! one for each value of a list. How ties are treated then says nothing.
//!
//! An occurrence is spoken of as its key and the numbers of its rows, one in the table of each step.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Env, Fate, Run, Scope, Stop, Table, Tuple, behind, each, is_order, picked, shuffled,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    KeyedBy, RowKey, as_keys, choices, different_keys, keys_of, lacks, place_of, product, read_all,
    row_keys,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::sequence::{
    Entry, Found, Search, SequenceOf, Shared, Slot, allowed, cut_off, end_of, entries, every,
    extends, fits, has_settled, none_forbidden, one_per_key, output, rows_of, sequence, slots, who,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Record, Text, Value, key, lemma_one_is_the_same_key, one, with,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{ListKey, MissingKey, PickKind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::sequences::{
    Reading, end_time, is_bare, is_covered, joined, keys_match, lemma_all_pass, lemma_each_row_is,
    lemma_one_passes, lemma_one_per_key, occurrence, one_of_each, reads_steps, rows_at, times_at,
};
#[cfg(verus_keep_ghost)]
use super::windowed::{gathered, values_of};
#[cfg(verus_keep_ghost)]
use super::{lemma_each, lemma_is_order};

verus! {

/// Whether a sequence is one of those that are spoken of here.
pub open spec fn is_loose(s: SequenceOf) -> bool {
    &&& s.steps.len() > 0
    &&& s.times.len() == s.steps.len()
    &&& forall|n: int| 0 <= n < s.steps.len() ==> s.times[n] == 1 && is_bare(#[trigger] s.steps[n])
    &&& !s.in_order
    &&& s.within is None
    &&& s.until is None
    &&& !s.settled
    &&& s.pick is One
    &&& !(s.ties is Pick)
    &&& !(s.missing is Alone)
    &&& s.order.len() == 1
}

/// Whether a key's part may be this, for a value of its term.
pub open spec fn is_part(list: ListKey, v: Value, k: Key) -> bool {
    exists|c: int| 0 <= c < choices(v, list).len() && key(#[trigger] choices(v, list)[c]) == k
}

/// Whether a row whose key terms have these values has this key.
pub open spec fn is_key(
    missing: MissingKey,
    list: ListKey,
    values: Seq<Value>,
    k: Seq<Key>,
) -> bool {
    &&& k.len() == values.len()
    &&& forall|j: int| 0 <= j < k.len() ==> #[trigger] is_part(list, values[j], k[j])
    &&& missing is Drop ==> forall|j: int| 0 <= j < k.len() ==> !(#[trigger] k[j] is Missing)
}

/// Whether the row `i` of the step `n` is read under this key.
pub open spec fn row_has(s: SequenceOf, r: Reading, n: int, i: int, k: Seq<Key>) -> bool {
    &&& 0 <= i < s.steps[n].table.len()
    &&& is_key(s.missing, s.list, values_of(r.keys[n], s.steps[n].table[i].row), k)
}

/// An occurrence: its key, and its row of each step.
pub ghost struct Drawn {
    /// The values that the rows share.
    pub key: Seq<Key>,
    /// The number of the row of each step.
    pub at: Seq<int>,
}

/// Whether a row of each step stands together under one key.
pub open spec fn together(s: SequenceOf, r: Reading, d: Drawn) -> bool {
    &&& d.at.len() == s.steps.len()
    &&& forall|n: int| 0 <= n < d.at.len() ==> row_has(s, r, n, #[trigger] d.at[n], d.key)
    &&& !s.reuse ==> forall|m: int, n: int|
        0 <= m < n < d.at.len() ==> who(s.steps[m].table[#[trigger] d.at[m]]) != who(
            s.steps[n].table[#[trigger] d.at[n]],
        )
}

/// A row of a step as the sequence reads it, under one of its keys.
pub open spec fn entry(s: SequenceOf, r: Reading, n: int, i: int, k: Seq<Key>) -> Entry {
    let t = s.steps[n].table[i];
    Entry {
        tuple: t,
        nth: i as nat,
        who: who(t),
        key: Shared::Is(k),
        at: one((r.time)(t.row)),
        place: seq![key((r.time)(t.row))],
    }
}

/// Whether an entry is a row of a step under one of its keys.
spec fn is_entry(s: SequenceOf, r: Reading, n: int, e: Entry) -> bool {
    e.key matches Shared::Is(k) && row_has(s, r, n, e.nth as int, k) && e == entry(
        s,
        r,
        n,
        e.nth as int,
        k,
    )
}

/// The entries of an occurrence.
pub open spec fn entries_of(s: SequenceOf, r: Reading, d: Drawn) -> Found {
    Seq::new(d.at.len(), |n: int| entry(s, r, n, d.at[n], d.key))
}

/// What lists hold, one after the other.
proof fn lemma_gathered_has<T>(n: nat, of: spec_fn(int) -> Seq<T>, x: T)
    ensures
        gathered(n, of).contains(x) <==> exists|g: int| 0 <= g < n && #[trigger] of(g).contains(x),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_gathered_has(m, of, x);
        let (a, b) = (gathered(m, of), of(n - 1));
        assert(gathered(n, of) == a + b);
        if a.contains(x) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
            assert((a + b)[i] == x);
        }
        if b.contains(x) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
            assert((a + b)[a.len() + i] == x);
        }
        if (a + b).contains(x) {
            let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == x;
            if i < a.len() {
                assert(a[i] == x);
            } else {
                assert(b[i - a.len()] == x);
            }
        }
    }
}

/// The same of a list of lists.
proof fn lemma_flat_has<T>(of: Seq<Seq<T>>, x: T)
    ensures
        of.flatten().contains(x) <==> exists|g: int|
            0 <= g < of.len() && (#[trigger] of[g]).contains(x),
    decreases of.len(),
{
    if of.len() > 0 {
        let (a, rest) = (of.first(), of.drop_first());
        let b = rest.flatten();
        lemma_flat_has(rest, x);
        assert(of.flatten() == a + b);
        if a.contains(x) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
            assert((a + b)[i] == x);
            assert(of[0].contains(x));
        }
        if b.contains(x) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
            assert((a + b)[a.len() + i] == x);
            let g = choose|g: int| 0 <= g < rest.len() && (#[trigger] rest[g]).contains(x);
            assert(of[g + 1].contains(x));
        }
        if (a + b).contains(x) {
            let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == x;
            if i < a.len() {
                assert(a[i] == x);
            } else {
                assert(b[i - a.len()] == x);
            }
        }
        if exists|g: int| 0 <= g < of.len() && (#[trigger] of[g]).contains(x) {
            let g = choose|g: int| 0 <= g < of.len() && (#[trigger] of[g]).contains(x);
            if g > 0 {
                assert(rest[g - 1].contains(x));
            }
        }
    }
}

/// What is kept of a list is in it and passes.
pub proof fn lemma_filter_has<T>(of: Seq<T>, p: spec_fn(T) -> bool, x: T)
    ensures
        of.filter(p).contains(x) <==> of.contains(x) && p(x),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_filter_has(less, p, x);
        let kept = less.filter(p);
        if of.contains(x) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
            if i < less.len() {
                assert(less[i] == x);
            }
        }
        if less.contains(x) {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == x;
            assert(of[i] == x);
        }
        if p(of.last()) {
            assert(kept.push(of.last())[kept.len() as int] == of.last());
            if kept.contains(x) {
                let i = choose|i: int| 0 <= i < kept.len() && kept[i] == x;
                assert(kept.push(of.last())[i] == x);
            }
        }
        assert(of[of.len() - 1] == of.last());
    }
}

/// The ways to take one value of every column hold each way.
pub proof fn lemma_product_has(columns: Seq<Seq<Value>>, w: Seq<Value>)
    ensures
        product(columns).contains(w) <==> w.len() == columns.len() && forall|j: int|
            0 <= j < w.len() ==> columns[j].contains(#[trigger] w[j]),
    decreases columns.len(),
{
    if columns.len() == 0 {
        let none = Seq::<Value>::empty();
        assert(product(columns)[0] == none);
        if w.len() == 0 {
            assert(w =~= none);
        }
    } else {
        let less = columns.drop_last();
        let last = columns.last();
        let fronts = product(less);
        let add = |front: Seq<Value>| last.map_values(|v: Value| front.push(v));
        let nested = fronts.map_values(add);
        if product(columns).contains(w) {
            lemma_flat_has(nested, w);
            let g = choose|g: int| 0 <= g < nested.len() && (#[trigger] nested[g]).contains(w);
            let front = fronts[g];
            let h = choose|h: int| 0 <= h < nested[g].len() && nested[g][h] == w;
            assert(w == front.push(last[h]));
            assert(fronts.contains(front));
            lemma_product_has(less, front);
            assert forall|j: int| 0 <= j < w.len() implies columns[j].contains(#[trigger] w[j]) by {
                if j < front.len() {
                    assert(less[j].contains(front[j]));
                } else {
                    assert(last[h] == w[j]);
                }
            }
        }
        if w.len() == columns.len() && forall|j: int|
            0 <= j < w.len() ==> columns[j].contains(#[trigger] w[j]) {
            let front = w.drop_last();
            assert forall|j: int| 0 <= j < front.len() implies less[j].contains(
                #[trigger] front[j],
            ) by {
                assert(columns[j].contains(w[j]));
            }
            lemma_product_has(less, front);
            let g = choose|g: int| 0 <= g < fronts.len() && fronts[g] == front;
            assert(columns[w.len() - 1].contains(w[w.len() - 1]));
            let h = choose|h: int| 0 <= h < last.len() && last[h] == w.last();
            assert(front.push(w.last()) =~= w);
            assert(nested[g][h] == w);
            assert(nested[g].contains(w));
            lemma_flat_has(nested, w);
        }
    }
}

/// The different keys are keys that stood there, and each that stood there is one of them.
proof fn lemma_different_keys(all: Seq<Seq<Value>>)
    ensures
        forall|i: int|
            0 <= i < different_keys(all).len() ==> all.contains(#[trigger] different_keys(all)[i]),
        forall|g: int|
            0 <= g < all.len() ==> exists|i: int|
                0 <= i < different_keys(all).len() && as_keys(#[trigger] different_keys(all)[i])
                    == as_keys(#[trigger] all[g]),
    decreases all.len(),
{
    if all.len() > 0 {
        let less = all.drop_last();
        let before = different_keys(less);
        let made = different_keys(all);
        lemma_different_keys(less);
        assert forall|i: int| 0 <= i < made.len() implies all.contains(#[trigger] made[i]) by {
            if i < before.len() {
                assert(made[i] == before[i]);
                assert(less.contains(before[i]));
                let g = choose|g: int| 0 <= g < less.len() && less[g] == before[i];
                assert(all[g] == made[i]);
            } else {
                assert(all[all.len() - 1] == made[i]);
            }
        }
        assert forall|g: int| 0 <= g < all.len() implies exists|i: int|
            0 <= i < made.len() && as_keys(#[trigger] made[i]) == as_keys(#[trigger] all[g]) by {
            if g < less.len() {
                assert(less[g] == all[g]);
                let i = choose|i: int|
                    0 <= i < before.len() && as_keys(#[trigger] before[i]) == as_keys(less[g]);
                assert(made[i] == before[i]);
            } else if made.len() == before.len() {
                let i = choose|i: int|
                    0 <= i < before.len() && as_keys(#[trigger] before[i]) == as_keys(all.last());
                assert(made[i] == before[i]);
            } else {
                assert(made[before.len() as int] == all[g]);
            }
        }
    }
}

/// What is taken of a key's term is no list of one.
proof fn lemma_one_stays(v: Value)
    ensures
        one(v) matches Value::List(items) ==> items.len() != 1,
        key(one(v)) is Missing <==> one(v) is Missing,
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_stays(items[0]);
        }
    }
}

/// A part of a key is missing where the value taken is.
pub proof fn lemma_choice_missing(v: Value, list: ListKey, c: int)
    requires
        0 <= c < choices(v, list).len(),
    ensures
        key(choices(v, list)[c]) is Missing <==> choices(v, list)[c] is Missing,
{
    lemma_one_stays(v);
    if let Value::List(items) = one(v) {
        if (list is Each || list is Every) && items.len() > 0 {
            lemma_one_stays(items[c]);
        }
    }
}

/// The keys of a row are what [`is_key`] says.
pub proof fn lemma_keys_are(by: KeyedBy, values: Seq<Value>)
    requires
        !(by.missing is Alone),
    ensures
        forall|i: int|
            0 <= i < keys_of(by, values).len() ==> #[trigger] keys_of(by, values)[i] is Some
                && is_key(by.missing, by.list, values, as_keys(keys_of(by, values)[i]->0)),
        forall|k: Seq<Key>| #[trigger]
            is_key(by.missing, by.list, values, k) ==> exists|i: int|
                0 <= i < keys_of(by, values).len() && as_keys(
                    (#[trigger] keys_of(by, values)[i])->0,
                ) == k,
{
    let columns = values.map_values(|v: Value| choices(v, by.list));
    let ways = product(columns);
    let found = if by.list is Every {
        ways
    } else {
        different_keys(ways)
    };
    let stays = |k: Seq<Value>| !lacks(k);
    let kept = if by.missing is Drop {
        found.filter(stays)
    } else {
        found
    };
    let made = keys_of(by, values);
    lemma_different_keys(ways);
    assert(made =~= kept.map_values(|k: Seq<Value>| Some(k)));
    assert forall|i: int| 0 <= i < made.len() implies #[trigger] made[i] is Some && is_key(
        by.missing,
        by.list,
        values,
        as_keys(made[i]->0),
    ) by {
        let w = kept[i];
        assert(made[i] == Some(w));
        assert(kept.contains(w));
        if by.missing is Drop {
            lemma_filter_has(found, stays, w);
        }
        assert(found.contains(w));
        assert(ways.contains(w));
        lemma_product_has(columns, w);
        let k = as_keys(w);
        assert forall|j: int| 0 <= j < k.len() implies #[trigger] is_part(
            by.list,
            values[j],
            k[j],
        ) by {
            assert(columns[j].contains(w[j]));
            let c = choose|c: int| 0 <= c < columns[j].len() && columns[j][c] == w[j];
            assert(key(choices(values[j], by.list)[c]) == k[j]);
        }
        if by.missing is Drop {
            assert(!lacks(w));
            assert forall|j: int| 0 <= j < k.len() implies !(#[trigger] k[j] is Missing) by {
                assert(columns[j].contains(w[j]));
                let c = choose|c: int| 0 <= c < columns[j].len() && columns[j][c] == w[j];
                lemma_choice_missing(values[j], by.list, c);
                assert(!(w[j] is Missing));
            }
        }
    }
    assert forall|k: Seq<Key>| #[trigger] is_key(by.missing, by.list, values, k) implies exists|
        i: int,
    |
        0 <= i < made.len() && as_keys((#[trigger] made[i])->0) == k by {
        lemma_key_is_there(by, values, k);
    }
}

/// A key that [`is_key`] allows is one of the row's.
proof fn lemma_key_is_there(by: KeyedBy, values: Seq<Value>, k: Seq<Key>)
    requires
        !(by.missing is Alone),
        is_key(by.missing, by.list, values, k),
    ensures
        exists|i: int|
            0 <= i < keys_of(by, values).len() && as_keys((#[trigger] keys_of(by, values)[i])->0)
                == k,
{
    let columns = values.map_values(|v: Value| choices(v, by.list));
    let ways = product(columns);
    let found = if by.list is Every {
        ways
    } else {
        different_keys(ways)
    };
    let stays = |k: Seq<Value>| !lacks(k);
    let kept = if by.missing is Drop {
        found.filter(stays)
    } else {
        found
    };
    let made = keys_of(by, values);
    assert(made =~= kept.map_values(|k: Seq<Value>| Some(k)));
    let which = |j: int|
        choose|c: int|
            0 <= c < choices(values[j], by.list).len() && key(
                #[trigger] choices(values[j], by.list)[c],
            ) == k[j];
    let w = Seq::new(k.len(), |j: int| choices(values[j], by.list)[which(j)]);
    assert forall|j: int| 0 <= j < w.len() implies columns[j].contains(#[trigger] w[j]) && key(w[j])
        == k[j] by {
        assert(is_part(by.list, values[j], k[j]));
        assert(columns[j][which(j)] == w[j]);
    }
    assert(as_keys(w) =~= k);
    lemma_product_has(columns, w);
    lemma_different_keys(ways);
    let g = choose|g: int| 0 <= g < ways.len() && ways[g] == w;
    let h = if by.list is Every {
        g
    } else {
        choose|h: int| 0 <= h < found.len() && as_keys(#[trigger] found[h]) == as_keys(ways[g])
    };
    let v = found[h];
    assert(as_keys(v) == k);
    assert(found.contains(v));
    if by.missing is Drop {
        assert(!lacks(v)) by {
            assert forall|j: int| 0 <= j < v.len() implies !(#[trigger] v[j] is Missing) by {
                assert(as_keys(v)[j] == key(v[j]));
                assert(!(k[j] is Missing));
            }
        }
        lemma_filter_has(found, stays, v);
    }
    assert(kept.contains(v));
    let i = choose|i: int| 0 <= i < kept.len() && kept[i] == v;
    assert(made[i] == Some(v));
}

/// The terms of a step's key read their values, and the order's term the time.
proof fn lemma_terms_read(s: SequenceOf, r: Reading, n: int, at: Scope)
    requires
        s.order.len() == 1,
        reads_steps(s, r),
        0 <= n < s.steps.len(),
    ensures
        read_all(s.steps[n].by, at) == Ok::<Seq<Value>, Stop>(values_of(r.keys[n], at.row)),
        place_of(s.order, at) == Ok::<Seq<Key>, Stop>(seq![key((r.time)(at.row))]),
{
    let by = s.steps[n].by;
    assert(r.keys[n].len() == by.len());
    let f = |i: int| (by[i])(at.part(i as nat));
    assert forall|i: int| 0 <= i < by.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        (r.keys[n][i])(at.row),
    ) by {
        let here = at.part(i as nat);
        assert((by[i])(here) == Ok::<Value, Stop>((r.keys[n][i])(here.row)));
    }
    lemma_each(by.len(), f);
    opentide_semantics::lineage::each_same(by.len(), f, |i: int| (by[i])(at.part(i as nat)));
    let found = each(by.len(), f)->Ok_0;
    assert(found =~= values_of(r.keys[n], at.row)) by {
        assert forall|i: int| 0 <= i < by.len() implies #[trigger] found[i] == values_of(
            r.keys[n],
            at.row,
        )[i] by {
            assert(f(i) == Ok::<Value, Stop>(found[i]));
        }
    }
    let terms = s.order.map_values(|b: opentide_semantics::keys::By| b.term);
    let g = |i: int| (terms[i])(at.part(i as nat));
    assert forall|i: int| 0 <= i < 1 implies #[trigger] g(i) == Ok::<Value, Stop>(
        (r.time)(at.row),
    ) by {
        let here = at.part(i as nat);
        assert((s.order[0].term)(here) == Ok::<Value, Stop>((r.time)(here.row)));
    }
    lemma_each(1, g);
    opentide_semantics::lineage::each_same(1, g, |i: int| (terms[i])(at.part(i as nat)));
    let placed = each(1, g)->Ok_0;
    assert(g(0) == Ok::<Value, Stop>(placed[0]));
    assert(as_keys(placed) =~= seq![key((r.time)(at.row))]);
}

/// The entries of a row: one under each of its keys.
spec fn row_entries(s: SequenceOf, r: Reading, n: int) -> spec_fn(int) -> Seq<Entry> {
    |i: int|
        keys_of(
            KeyedBy { terms: s.steps[n].by, missing: s.missing, list: s.list },
            values_of(r.keys[n], s.steps[n].table[i].row),
        ).map_values(|k: RowKey| entry(s, r, n, i, as_keys(k->0)))
}

/// The rows of a step that are read.
spec fn step_entries(s: SequenceOf, r: Reading, n: int) -> Seq<Entry> {
    gathered(s.steps[n].table.len(), row_entries(s, r, n))
}

/// The entries of a step are its rows, each under its keys.
proof fn lemma_step_holds(s: SequenceOf, r: Reading, n: int)
    requires
        is_loose(s),
        0 <= n < s.steps.len(),
    ensures
        forall|e: Entry| #[trigger] step_entries(s, r, n).contains(e) <==> is_entry(s, r, n, e),
{
    let table = s.steps[n].table;
    let keyed = KeyedBy { terms: s.steps[n].by, missing: s.missing, list: s.list };
    let of = row_entries(s, r, n);
    assert forall|e: Entry| #[trigger]
        step_entries(s, r, n).contains(e) <==> is_entry(s, r, n, e) by {
        lemma_gathered_has(table.len(), of, e);
        if step_entries(s, r, n).contains(e) {
            let i = choose|i: int| 0 <= i < table.len() && #[trigger] of(i).contains(e);
            let values = values_of(r.keys[n], table[i].row);
            let k = choose|k: int| 0 <= k < of(i).len() && #[trigger] of(i)[k] == e;
            lemma_keys_are(keyed, values);
            assert(keys_of(keyed, values)[k] is Some);
            assert(e == entry(s, r, n, i, as_keys(keys_of(keyed, values)[k]->0)));
        }
        if is_entry(s, r, n, e) {
            let i = e.nth as int;
            let values = values_of(r.keys[n], table[i].row);
            let want = e.key->Is_0;
            lemma_keys_are(keyed, values);
            assert(is_key(keyed.missing, keyed.list, values, want));
            let k = choose|k: int|
                0 <= k < keys_of(keyed, values).len() && as_keys(
                    (#[trigger] keys_of(keyed, values)[k])->0,
                ) == want;
            assert(of(i)[k] == e);
            assert(of(i).contains(e));
        }
    }
}

/// The sequence reads them, and never stops.
proof fn lemma_step_entries(s: SequenceOf, r: Reading, n: int, at: Scope)
    requires
        is_loose(s),
        reads_steps(s, r),
        0 <= n < s.steps.len(),
    ensures
        entries(s, s.steps[n].table, s.steps[n].by, at) == Ok::<Seq<Entry>, Stop>(
            step_entries(s, r, n),
        ),
{
    let table = s.steps[n].table;
    let by = s.steps[n].by;
    let keyed = KeyedBy { terms: by, missing: s.missing, list: s.list };
    let of = row_entries(s, r, n);
    assert forall|here: Scope| #[trigger]
        row_keys(keyed, here) == Ok::<Seq<RowKey>, Stop>(
            keys_of(keyed, values_of(r.keys[n], here.row)),
        ) by {
        lemma_terms_read(s, r, n, here);
    }
    assert forall|here: Scope| #[trigger]
        place_of(s.order, here) == Ok::<Seq<Key>, Stop>(seq![key((r.time)(here.row))]) by {
        lemma_terms_read(s, r, n, here);
    }
    assert forall|i: int, k: int|
        0 <= i < table.len() && 0 <= k < keys_of(
            keyed,
            values_of(r.keys[n], table[i].row),
        ).len() implies #[trigger] keys_of(
        keyed,
        values_of(r.keys[n], table[i].row),
    )[k] is Some by {
        lemma_keys_are(keyed, values_of(r.keys[n], table[i].row));
    }
    broadcast use lemma_each_row_is;

    assert(entries(s, table, by, at) == Ok::<Seq<Entry>, Stop>(gathered(table.len(), of)));
}

/// All the slots are wanted, one for each step.
proof fn lemma_slots(s: SequenceOf, n: nat)
    requires
        is_loose(s),
        n <= s.steps.len(),
    ensures
        slots(s, n) == Seq::new(n, |i: int| Slot { step: i, forbid: false }),
    decreases n,
{
    if n == 0 {
        assert(slots(s, n) =~= Seq::new(n, |i: int| Slot { step: i, forbid: false }));
    } else {
        lemma_slots(s, (n - 1) as nat);
        assert(is_bare(s.steps[n - 1]));
        assert(s.times[n - 1] == 1);
        assert(slots(s, n) =~= Seq::new(n, |i: int| Slot { step: i, forbid: false }));
    }
}

/// What the occurrences are searched in.
spec fn is_search(x: Search, s: SequenceOf, r: Reading) -> bool {
    &&& x.seq == s
    &&& x.slots == Seq::new(s.steps.len(), |i: int| Slot { step: i, forbid: false })
    &&& x.wanted == Seq::new(s.steps.len(), |i: int| i)
    &&& x.tables == Seq::new(s.steps.len(), |n: int| step_entries(s, r, n))
}

/// Nothing is forbidden, so that nothing forbidden is there.
proof fn lemma_none_forbidden(x: Search, s: SequenceOf, r: Reading, found: Found, n: nat)
    requires
        is_search(x, s, r),
        n <= s.steps.len(),
    ensures
        none_forbidden(x, found, n) == Ok::<bool, Stop>(true),
    decreases n,
{
    if n > 0 {
        lemma_none_forbidden(x, s, r, found, (n - 1) as nat);
        assert(!x.slots[n - 1].forbid);
    }
}

/// Whether `f` goes on from its first `m` rows, each an entry of its step that extends those before.
spec fn goes_on(x: Search, m: int, f: Found) -> bool {
    &&& f.len() == x.wanted.len()
    &&& forall|i: int|
        m <= i < f.len() ==> x.tables[i].contains(#[trigger] f[i]) && extends(x, f.take(i), f[i])
}

/// Whether these are all that go on from some rows.
spec fn all_from(x: Search, found: Found, all: Seq<Found>) -> bool {
    forall|f: Found| #[trigger]
        all.contains(f) <==> goes_on(x, found.len() as int, f) && f.take(found.len() as int)
            == found
}

/// What goes on from some rows with the row `i` of the next step.
spec fn with_row(x: Search, found: Found) -> spec_fn(int) -> Seq<Found> {
    let rows = x.tables[found.len() as int];
    |i: int|
        if !extends(x, found, rows[i]) {
            Seq::empty()
        } else {
            every(x, found.push(rows[i]))->Ok_0
        }
}

/// From a row of each step on, there is that alone.
proof fn lemma_every_whole(x: Search, s: SequenceOf, r: Reading, found: Found)
    requires
        is_loose(s),
        is_search(x, s, r),
        found.len() == s.steps.len(),
    ensures
        every(x, found) == Ok::<Seq<Found>, Stop>(seq![found]),
        all_from(x, found, seq![found]),
{
    lemma_none_forbidden(x, s, r, found, s.steps.len());
    assert(!cut_off(x, found));
    assert(has_settled(x, found));
    assert(allowed(x, found) == Ok::<bool, Stop>(true));
    let all = seq![found];
    assert forall|f: Found| #[trigger]
        all.contains(f) <==> goes_on(x, found.len() as int, f) && f.take(found.len() as int)
            == found by {
        assert(all[0] == found);
        if f.len() == found.len() {
            assert(f.take(found.len() as int) =~= f);
        }
    }
}

/// From fewer on, there is what goes on with each row of the next step.
proof fn lemma_every_unfold(x: Search, s: SequenceOf, r: Reading, found: Found)
    requires
        is_loose(s),
        is_search(x, s, r),
        found.len() < s.steps.len(),
        forall|i: int|
            0 <= i < x.tables[found.len() as int].len() ==> every(
                x,
                found.push(#[trigger] x.tables[found.len() as int][i]),
            ) is Ok,
    ensures
        every(x, found) == Ok::<Seq<Found>, Stop>(
            gathered(x.tables[found.len() as int].len(), with_row(x, found)),
        ),
{
    let m = found.len() as int;
    assert(x.slots[x.wanted[m]].step == m);
    assert(is_bare(s.steps[m]));
    broadcast use lemma_each_row_is;

    let of = with_row(x, found);
    assert(every(x, found) == Ok::<Seq<Found>, Stop>(gathered(x.tables[m].len(), of)));
}

/// Those are all that go on from fewer rows.
proof fn lemma_every_goes(x: Search, found: Found, f: Found)
    requires
        found.len() < x.wanted.len(),
        forall|i: int|
            0 <= i < x.tables[found.len() as int].len() ==> ({
                let grown = found.push(#[trigger] x.tables[found.len() as int][i]);
                all_from(x, grown, every(x, grown)->Ok_0)
            }),
    ensures
        gathered(x.tables[found.len() as int].len(), with_row(x, found)).contains(f) <==> goes_on(
            x,
            found.len() as int,
            f,
        ) && f.take(found.len() as int) == found,
{
    hide(every);
    hide(extends);
    let m = found.len() as int;
    let rows = x.tables[m];
    let of = with_row(x, found);
    let all = gathered(rows.len(), of);
    lemma_gathered_has(rows.len(), of, f);
    if all.contains(f) {
        let i = choose|i: int| 0 <= i < rows.len() && #[trigger] of(i).contains(f);
        let grown = found.push(rows[i]);
        assert(extends(x, found, rows[i]));
        assert(all_from(x, grown, every(x, grown)->Ok_0));
        assert((every(x, grown)->Ok_0).contains(f));
        assert(f[m] == f.take(m + 1)[m]);
        assert(f.take(m) =~= f.take(m + 1).take(m));
        assert(grown.take(m) =~= found);
        assert(rows.contains(rows[i]));
    }
    if goes_on(x, m, f) && f.take(m) == found {
        assert(rows.contains(f[m]));
        let i = choose|i: int| 0 <= i < rows.len() && rows[i] == f[m];
        let grown = found.push(rows[i]);
        assert(f.take(m + 1) =~= grown);
        assert(all_from(x, grown, every(x, grown)->Ok_0));
        assert((every(x, grown)->Ok_0).contains(f));
        assert(of(i).contains(f));
    }
}

/// All that is found from some rows on.
proof fn lemma_every(x: Search, s: SequenceOf, r: Reading, found: Found)
    requires
        is_loose(s),
        is_search(x, s, r),
        found.len() <= s.steps.len(),
    ensures
        every(x, found) is Ok,
        all_from(x, found, every(x, found)->Ok_0),
    decreases s.steps.len() - found.len(),
{
    hide(every);
    hide(extends);
    let m = found.len() as int;
    if m == s.steps.len() {
        lemma_every_whole(x, s, r, found);
    } else {
        let rows = x.tables[m];
        assert forall|i: int| 0 <= i < rows.len() implies every(
            x,
            found.push(#[trigger] rows[i]),
        ) is Ok && all_from(x, found.push(rows[i]), every(x, found.push(rows[i]))->Ok_0) by {
            lemma_every(x, s, r, found.push(rows[i]));
        }
        lemma_every_unfold(x, s, r, found);
        assert forall|f: Found| #[trigger]
            (every(x, found)->Ok_0).contains(f) <==> goes_on(x, m, f) && f.take(m) == found by {
            lemma_every_goes(x, found, f);
        }
    }
}

/// A row extends others when it has their key and is none of them, unless `reuse` is on.
proof fn lemma_extends(x: Search, s: SequenceOf, r: Reading, found: Found, row: Entry)
    requires
        is_loose(s),
        is_search(x, s, r),
        found.len() < s.steps.len(),
    ensures
        extends(x, found, row) <==> forall|i: int|
            0 <= i < found.len() ==> (#[trigger] found[i]).key == row.key && (found[i].who
                == row.who ==> s.reuse),
{
    let n = found.len() as int;
    assert(is_bare(s.steps[n]));
    assert forall|i: int| 0 <= i < n implies x.slots[#[trigger] x.wanted[i]].step == i by {}
    if forall|i: int|
        0 <= i < found.len() ==> (#[trigger] found[i]).key == row.key && (found[i].who == row.who
            ==> s.reuse) {
        assert(extends(x, found, row));
    }
}

/// What is found as a whole is an occurrence.
proof fn lemma_whole(x: Search, s: SequenceOf, r: Reading, f: Found) -> (d: Drawn)
    requires
        is_loose(s),
        is_search(x, s, r),
        goes_on(x, 0, f),
    ensures
        together(s, r, d),
        f == entries_of(s, r, d),
{
    let d = Drawn { key: f[0].key->Is_0, at: Seq::new(f.len(), |n: int| f[n].nth as int) };
    assert forall|n: int| 0 <= n < f.len() implies is_entry(s, r, n, #[trigger] f[n]) && f[n].key
        == f[0].key by {
        assert(x.tables[n].contains(f[n]));
        lemma_step_holds(s, r, n);
        lemma_extends(x, s, r, f.take(n), f[n]);
        if n > 0 {
            assert(f.take(n)[0] == f[0]);
        }
    }
    assert(f[0].key is Is);
    assert forall|n: int| 0 <= n < f.len() implies #[trigger] f[n] == entry(
        s,
        r,
        n,
        d.at[n],
        d.key,
    ) by {
        assert(is_entry(s, r, n, f[n]));
    }
    assert forall|n: int| 0 <= n < d.at.len() implies row_has(
        s,
        r,
        n,
        #[trigger] d.at[n],
        d.key,
    ) by {
        assert(is_entry(s, r, n, f[n]));
    }
    if !s.reuse {
        assert forall|m: int, n: int| 0 <= m < n < d.at.len() implies who(
            s.steps[m].table[#[trigger] d.at[m]],
        ) != who(s.steps[n].table[#[trigger] d.at[n]]) by {
            assert(goes_on(x, 0, f) && extends(x, f.take(n), f[n]));
            lemma_extends(x, s, r, f.take(n), f[n]);
            assert(f.take(n)[m] == f[m]);
            assert(f[m] == entry(s, r, m, d.at[m], d.key));
            assert(f[n] == entry(s, r, n, d.at[n], d.key));
        }
    }
    assert(f =~= entries_of(s, r, d));
    d
}

/// An occurrence is found.
proof fn lemma_is_found(x: Search, s: SequenceOf, r: Reading, d: Drawn)
    requires
        is_loose(s),
        is_search(x, s, r),
        together(s, r, d),
    ensures
        goes_on(x, 0, entries_of(s, r, d)),
{
    let f = entries_of(s, r, d);
    assert forall|n: int| 0 <= n < f.len() implies x.tables[n].contains(#[trigger] f[n]) && extends(
        x,
        f.take(n),
        f[n],
    ) by {
        lemma_step_holds(s, r, n);
        assert(row_has(s, r, n, d.at[n], d.key));
        assert(is_entry(s, r, n, f[n]));
        let before = f.take(n);
        assert forall|i: int| 0 <= i < before.len() implies (#[trigger] before[i]).key == f[n].key
            && (before[i].who == f[n].who ==> s.reuse) by {
            assert(before[i] == entry(s, r, i, d.at[i], d.key));
        }
        lemma_extends(x, s, r, before, f[n]);
    }
}

/// The output row of an occurrence has the columns of its first `n` rows.
proof fn lemma_output(x: Search, s: SequenceOf, r: Reading, d: Drawn, n: nat)
    requires
        is_search(x, s, r),
        d.at.len() == s.steps.len(),
        n <= s.steps.len(),
    ensures
        output(x, entries_of(s, r, d), n) == joined(s, d.at, n),
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_output(x, s, r, d, k as nat);
        let found = entries_of(s, r, d);
        let p = |i: int| x.slots[x.wanted[i]].step == n - 1;
        assert forall|i: int| 0 <= i < found.len() implies (#[trigger] p(i) <==> i == k) by {
            assert(x.wanted[i] == i);
        }
        lemma_one_passes(found.len(), p, k);
        let of_step = Seq::new(found.len(), |i: int| i).filter(p).map_values(
            |i: int| found[i].tuple.row,
        );
        assert(of_step =~= seq![s.steps[k].table[d.at[k]].row]);
    }
}

/// The time of the first row of an occurrence, or of the last.
proof fn lemma_end(x: Search, s: SequenceOf, r: Reading, d: Drawn, latest: bool)
    requires
        is_loose(s),
        x.seq == s,
        d.at.len() > 0,
    ensures
        end_of(x, s.ties, entries_of(s, r, d), latest).at == end_time(
            s,
            times_at(s, r, d.at),
            latest,
        ),
        end_of(x, s.ties, entries_of(s, r, d), latest).place == seq![
            key(end_time(s, times_at(s, r, d.at), latest)),
        ],
    decreases d.at.len(),
{
    let f = entries_of(s, r, d);
    let times = times_at(s, r, d.at);
    let n = d.at.len() - 1;
    lemma_one_is_the_same_key((r.time)(s.steps[n].table[d.at[n]].row));
    if d.at.len() > 1 {
        let less = Drawn { key: d.key, at: d.at.drop_last() };
        lemma_end(x, s, r, less, latest);
        assert(f.drop_last() =~= entries_of(s, r, less));
        assert(times.drop_last() =~= times_at(s, r, less.at));
    }
}

/// The row of an occurrence.
proof fn lemma_row_of(x: Search, s: SequenceOf, r: Reading, d: Drawn)
    requires
        is_loose(s),
        is_search(x, s, r),
        d.at.len() == s.steps.len(),
    ensures
        rows_of(x, seq![entries_of(s, r, d)], s.steps.len())[0] == occurrence(s, r, d.at),
{
    let f = entries_of(s, r, d);
    lemma_output(x, s, r, d, s.steps.len());
    lemma_end(x, s, r, d, false);
    lemma_end(x, s, r, d, true);
    assert(f.map_values(|e: Entry| e.at) =~= times_at(s, r, d.at));
    assert(f.map_values(|e: Entry| e.tuple) =~= rows_at(s, d.at));
}

/// The order that the engine picks holds what the list holds.
proof fn lemma_shuffled_has<T>(e: Env, site: opentide_semantics::env::Site, items: Seq<T>, x: T)
    ensures
        shuffled(e, site, items).contains(x) <==> items.contains(x),
{
    let n = items.len();
    let order = picked(e, site, n);
    assert(is_order(Seq::new(n, |i: int| i), n));
    assert(is_order(order, n));
    lemma_is_order(order, n);
    let out = shuffled(e, site, items);
    if out.contains(x) {
        let i = choose|i: int| 0 <= i < out.len() && out[i] == x;
        assert(items[order[i]] == x);
    }
    if items.contains(x) {
        let g = choose|g: int| 0 <= g < items.len() && items[g] == x;
        assert(order.contains(g));
        let i = choose|i: int| 0 <= i < order.len() && order[i] == g;
        assert(out[i] == x);
    }
}

/// Whether these are occurrences of a sequence: one for each key that has any.
pub open spec fn draws(s: SequenceOf, r: Reading, all: Seq<Drawn>) -> bool {
    &&& forall|i: int| 0 <= i < all.len() ==> together(s, r, #[trigger] all[i])
    &&& forall|i: int, j: int|
        0 <= i < j < all.len() ==> (#[trigger] all[i]).key != (#[trigger] all[j]).key
    &&& forall|d: Drawn| #[trigger]
        together(s, r, d) ==> exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]).key == d.key
}

/// One of each key of all that is found are occurrences, one for each key.
proof fn lemma_drawn(
    x: Search,
    s: SequenceOf,
    r: Reading,
    all: Seq<Found>,
    made: Seq<Found>,
) -> (of: Seq<Drawn>)
    requires
        is_loose(s),
        is_search(x, s, r),
        forall|f: Found| #[trigger] all.contains(f) <==> goes_on(x, 0, f),
        one_of_each(all, made),
    ensures
        draws(s, r, of),
        made == of.map_values(|d: Drawn| entries_of(s, r, d)),
{
    let is_of = |f: Found, d: Drawn| together(s, r, d) && f == entries_of(s, r, d);
    let of = Seq::new(made.len(), |i: int| choose|d: Drawn| #[trigger] is_of(made[i], d));
    assert forall|i: int| 0 <= i < made.len() implies is_of(made[i], #[trigger] of[i]) by {
        assert(all.contains(made[i]));
        let d = lemma_whole(x, s, r, made[i]);
        assert(is_of(made[i], d));
    }
    assert forall|i: int| 0 <= i < of.len() implies together(s, r, #[trigger] of[i]) by {
        assert(is_of(made[i], of[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < of.len() implies (#[trigger] of[i]).key != (
    #[trigger] of[j]).key by {
        assert(is_of(made[i], of[i]) && is_of(made[j], of[j]));
        assert(!keys_match(made, i, made, j));
    }
    assert forall|d: Drawn| #[trigger] together(s, r, d) implies exists|i: int|
        0 <= i < of.len() && (#[trigger] of[i]).key == d.key by {
        let f = entries_of(s, r, d);
        lemma_is_found(x, s, r, d);
        assert(all.contains(f));
        let g = choose|g: int| 0 <= g < all.len() && all[g] == f;
        assert(is_covered(made, all, g));
        let i = choose|i: int| 0 <= i < made.len() && #[trigger] keys_match(made, i, all, g);
        assert(is_of(made[i], of[i]));
        assert(of[i].key == d.key);
    }
    assert(made =~= of.map_values(|d: Drawn| entries_of(s, r, d))) by {
        assert forall|i: int| 0 <= i < made.len() implies made[i] == entries_of(
            s,
            r,
            #[trigger] of[i],
        ) by {
            assert(is_of(made[i], of[i]));
        }
    }
    of
}

/// What a sequence in any order gives: it never stops, and there is a list of its occurrences, one
/// for each key, with a row for each. Which one of a key, and in which order they come, is the
/// engine's to pick.
pub proof fn lemma_loose_sequence(e: Env, s: SequenceOf, r: Reading, run: Run, scope: Scope) -> (of:
    Seq<Drawn>)
    requires
        is_loose(s),
        reads_steps(s, r),
    ensures
        draws(s, r, of),
        sequence(e, s, run, scope) == Ok::<Table, Stop>(
            of.map_values(|d: Drawn| occurrence(s, r, d.at)),
        ),
        exists|x: Search|
            x.seq == s && sequence(e, s, run, scope) == Ok::<Table, Stop>(
                rows_of(x, of.map_values(|d: Drawn| entries_of(s, r, d)), s.steps.len()),
            ),
{
    let n = s.steps.len();
    let tables = lemma_tables(s, r, scope);
    let x = lemma_search(e, s, r, run, scope, tables);
    lemma_every(x, s, r, Seq::empty());
    let all = every(x, Seq::empty())->Ok_0;
    assert forall|f: Found| #[trigger] all.contains(f) <==> goes_on(x, 0, f) by {
        assert(f.take(0) =~= Seq::<Entry>::empty());
    }
    let site = scope.site.at(opentide_semantics::env::Crumb::Part(4));
    let mixed = shuffled(e, site, all);
    assert forall|f: Found| #[trigger] mixed.contains(f) <==> goes_on(x, 0, f) by {
        lemma_shuffled_has(e, site, all, f);
    }
    let made = one_per_key(mixed);
    lemma_one_per_key(mixed);
    let of = lemma_drawn(x, s, r, mixed, made);
    let rows = rows_of(x, made, n);
    assert forall|k: int| 0 <= k < of.len() implies rows[k] == occurrence(
        s,
        r,
        (#[trigger] of[k]).at,
    ) by {
        lemma_row_of(x, s, r, of[k]);
        assert(together(s, r, of[k]));
        assert(made[k] == entries_of(s, r, of[k]));
        assert(rows[k] == rows_of(x, seq![made[k]], n)[0]);
    }
    assert(rows =~= of.map_values(|d: Drawn| occurrence(s, r, d.at)));
    assert(made =~= of.map_values(|d: Drawn| entries_of(s, r, d)));
    assert(x.seq == s);
    assert(sequence(e, s, run, scope) == Ok::<Table, Stop>(rows_of(x, made, n)));
    of
}

/// The entries of all steps.
proof fn lemma_tables(s: SequenceOf, r: Reading, scope: Scope) -> (tables: Seq<Seq<Entry>>)
    requires
        is_loose(s),
        reads_steps(s, r),
    ensures
        tables == Seq::new(s.steps.len(), |i: int| step_entries(s, r, i)),
        each(
            s.steps.len(),
            |i: int| entries(s, s.steps[i].table, s.steps[i].by, scope.part(0).part(i as nat)),
        ) == Ok::<Seq<Seq<Entry>>, Stop>(tables),
{
    let n = s.steps.len();
    let read = |i: int| entries(s, s.steps[i].table, s.steps[i].by, scope.part(0).part(i as nat));
    assert forall|i: int| 0 <= i < n implies #[trigger] read(i) == Ok::<Seq<Entry>, Stop>(
        step_entries(s, r, i),
    ) by {
        lemma_step_entries(s, r, i, scope.part(0).part(i as nat));
    }
    lemma_each(n, read);
    let tables = each(n, read)->Ok_0;
    assert(tables =~= Seq::new(n, |i: int| step_entries(s, r, i))) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] tables[i] == step_entries(s, r, i) by {
            assert(read(i) == Ok::<Seq<Entry>, Stop>(tables[i]));
        }
    }
    tables
}

/// The search that the definition makes of such a sequence.
proof fn lemma_search(
    e: Env,
    s: SequenceOf,
    r: Reading,
    run: Run,
    scope: Scope,
    tables: Seq<Seq<Entry>>,
) -> (x: Search)
    requires
        is_loose(s),
        tables == Seq::new(s.steps.len(), |i: int| step_entries(s, r, i)),
        each(
            s.steps.len(),
            |i: int| entries(s, s.steps[i].table, s.steps[i].by, scope.part(0).part(i as nat)),
        ) == Ok::<Seq<Seq<Entry>>, Stop>(tables),
    ensures
        is_search(x, s, r),
        sequence(e, s, run, scope) == match every(x, Seq::empty()) {
            Err(stop) => Err::<Table, Stop>(stop),
            Ok(found) => Ok(
                rows_of(
                    x,
                    one_per_key(
                        shuffled(e, scope.site.at(opentide_semantics::env::Crumb::Part(4)), found),
                    ),
                    s.steps.len(),
                ),
            ),
        },
{
    let n = s.steps.len();
    reveal(sequence);
    lemma_slots(s, n);
    let all_slots = slots(s, n);
    let p = |i: int| !all_slots[i].forbid;
    assert forall|i: int| 0 <= i < all_slots.len() implies #[trigger] p(i) by {}
    lemma_all_pass(all_slots.len(), p);
    let until = Seq::<Entry>::empty();
    let by_place = |a: Entry, b: Entry|
        opentide_semantics::keys::places(s.order, a.place, b.place, s.order.len());
    let broken = opentide_semantics::function::sorted(
        shuffled(
            e,
            scope.site.at(opentide_semantics::env::Crumb::Part(2)),
            opentide_semantics::function::sorted(
                opentide_semantics::sequence::once_each(tables.flatten() + until),
                opentide_semantics::sequence::by_event(e.came),
            ),
        ),
        by_place,
    );
    let x = Search {
        seq: s,
        slots: all_slots,
        wanted: Seq::new(all_slots.len(), |i: int| i).filter(p),
        tables,
        until,
        broken,
        run,
        at: scope.part(3),
    };
    broadcast use opentide_semantics::lineage::each_same;

    assert(sequence(e, s, run, scope) == match every(x, Seq::empty()) {
        Err(stop) => Err::<Table, Stop>(stop),
        Ok(found) => Ok(
            rows_of(
                x,
                one_per_key(
                    shuffled(e, scope.site.at(opentide_semantics::env::Crumb::Part(4)), found),
                ),
                n,
            ),
        ),
    });
    x
}

} // verus!
