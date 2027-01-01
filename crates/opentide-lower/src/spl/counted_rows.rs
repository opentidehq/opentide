//! The rows of a group as the module has them and as Splunk does.
//!
//! What is proved: where each key term of a `group` has the texts of its field ([`textual`]), a
//! row is in a group as often as Splunk has it there ([`lemma_times`]); so the rows of a group
//! are the [`members`] of the meaning ([`lemma_same_members`]), in the table's order, and in any
//! other order of the table they are the same rows ([`lemma_members_bag`]). What an aggregate
//! reads of them is the same values then ([`lemma_flat_bag`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Table as Tuples, is_order};
use opentide_semantics::function::present;
use opentide_semantics::keys::{as_keys, choices, lacks, product};
use opentide_semantics::value::{Key, Record, Text, Value, key, listed, one};
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

use super::meaning::stages::statistics::{members, texts_in, times_in, values_of};
use super::meaning::terms::text_of;
use crate::told::arranged::arranged;
use crate::told::pending::order::{lemma_map_multiset, lemma_orders_bag};
use crate::told::repeated::{copies, pieces, rows_of, times_of, ways, ways_of};
use crate::told::unordered::lemma_product_has;

verus! {

// ---- One list after another
/// What each item gives, one after another.
pub open spec fn flat<A, B>(rows: Seq<A>, q: spec_fn(A) -> Seq<B>) -> Seq<B>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        flat(rows.drop_last(), q) + q(rows.last())
    }
}

/// Of two lists it is that of the first, and then that of the second.
pub proof fn lemma_flat_add<A, B>(a: Seq<A>, b: Seq<A>, q: spec_fn(A) -> Seq<B>)
    ensures
        flat(a + b, q) == flat(a, q) + flat(b, q),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(flat(a, q) + flat(b, q) =~= flat(a, q));
    } else {
        lemma_flat_add(a, b.drop_last(), q);
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(flat(a, q) + flat(b.drop_last(), q) + q(b.last()) =~= flat(a, q) + (flat(
            b.drop_last(),
            q,
        ) + q(b.last())));
    }
}

/// Of one item it is what that gives.
pub proof fn lemma_flat_one<A, B>(x: A, q: spec_fn(A) -> Seq<B>)
    ensures
        flat(seq![x], q) == q(x),
{
    reveal_with_fuel(flat, 2);
    assert(seq![x].drop_last() =~= Seq::empty());
    assert(Seq::<B>::empty() + q(x) =~= q(x));
}

/// Functions that agree on the items give the same.
pub proof fn lemma_flat_same<A, B>(rows: Seq<A>, p: spec_fn(A) -> Seq<B>, q: spec_fn(A) -> Seq<B>)
    requires
        forall|i: int| 0 <= i < rows.len() ==> p(#[trigger] rows[i]) == q(rows[i]),
    ensures
        flat(rows, p) == flat(rows, q),
    decreases rows.len(),
{
    if rows.len() > 0 {
        let front = rows.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies p(#[trigger] front[i]) == q(
            front[i],
        ) by {
            assert(front[i] == rows[i]);
        }
        lemma_flat_same(front, p, q);
        assert(rows[rows.len() - 1] == rows.last());
    }
}

/// What the items of what the items give give.
pub proof fn lemma_flat_flat<A, B, C>(
    rows: Seq<A>,
    p: spec_fn(A) -> Seq<B>,
    q: spec_fn(B) -> Seq<C>,
)
    ensures
        flat(flat(rows, p), q) == flat(rows, |a: A| flat(p(a), q)),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_flat_flat(rows.drop_last(), p, q);
        lemma_flat_add(flat(rows.drop_last(), p), p(rows.last()), q);
    }
}

/// Each item given another name first.
pub proof fn lemma_flat_mapped<A, B, C>(rows: Seq<A>, f: spec_fn(A) -> B, q: spec_fn(B) -> Seq<C>)
    ensures
        flat(rows.map_values(f), q) == flat(rows, |a: A| q(f(a))),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_flat_mapped(rows.drop_last(), f, q);
        assert(rows.map_values(f).drop_last() =~= rows.drop_last().map_values(f));
    }
}

/// What is there of all is what is there of each.
pub proof fn lemma_flat_present<A>(rows: Seq<A>, q: spec_fn(A) -> Seq<Value>)
    ensures
        present(flat(rows, q)) == flat(rows, |a: A| present(q(a))),
    decreases rows.len(),
{
    let there = |v: Value| !(v is Missing);
    if rows.len() == 0 {
        reveal(Seq::filter);
        assert(present(Seq::empty()) =~= Seq::empty());
    } else {
        lemma_flat_present(rows.drop_last(), q);
        Seq::filter_distributes_over_add(flat(rows.drop_last(), q), q(rows.last()), there);
        super::cells::lemma_same_filter(flat(rows, q), there, |v: Value| !(v is Missing));
    }
}

/// The items of a list without one of them, and then that one, give the same.
proof fn lemma_flat_remove<A, B>(rows: Seq<A>, j: int, q: spec_fn(A) -> Seq<B>)
    requires
        0 <= j < rows.len(),
    ensures
        flat(rows, q).to_multiset() == flat(rows.remove(j), q).to_multiset().add(
            q(rows[j]).to_multiset(),
        ),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let (a, b) = (rows.take(j), rows.skip(j + 1));
    let one_row = seq![rows[j]];
    assert(rows =~= a + one_row + b);
    assert(rows.remove(j) =~= a + b);
    lemma_flat_add(a + one_row, b, q);
    lemma_flat_add(a, one_row, q);
    lemma_flat_one(rows[j], q);
    lemma_flat_add(a, b, q);
    let (x, y, z) = (flat(a, q), q(rows[j]), flat(b, q));
    vstd::seq_lib::lemma_multiset_commutative(x + y, z);
    vstd::seq_lib::lemma_multiset_commutative(x, y);
    vstd::seq_lib::lemma_multiset_commutative(x, z);
    assert(x.to_multiset().add(y.to_multiset()).add(z.to_multiset()) =~= x.to_multiset().add(
        z.to_multiset(),
    ).add(y.to_multiset()));
}

/// The same items in another order give the same values in another order.
pub proof fn lemma_flat_bag<A, B>(a: Seq<A>, b: Seq<A>, q: spec_fn(A) -> Seq<B>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        flat(a, q).to_multiset() == flat(b, q).to_multiset(),
    decreases a.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;
    broadcast use vstd::multiset::group_multiset_axioms;

    assert(a.len() == a.to_multiset().len() && b.len() == b.to_multiset().len());
    if a.len() > 0 {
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
        lemma_flat_bag(less, other, q);
        lemma_flat_remove(a, a.len() - 1, q);
        lemma_flat_remove(b, j, q);
    } else {
        assert(a =~= b);
    }
}

// ---- The texts of a field
/// A text as a value.
pub open spec fn a_text() -> spec_fn(Text) -> Value {
    |t: Text| Value::Str(t)
}

/// Whether a value has the texts of another one, each where that has a value: what a key and an
/// aggregate that goes by texts read of a field.
pub open spec fn textual(v: Value, u: Value) -> bool {
    &&& u matches Value::List(items) ==> items.len() > 1
    &&& present(pieces(true, u)) == texts_in(values_of(v)).map_values(a_text())
}

/// The ways to take one value of it as a key.
proof fn lemma_choices(v: Value, u: Value)
    requires
        textual(v, u),
    ensures
        choices(u, ListKey::Every) == pieces(true, u),
{
    match u {
        Value::List(items) => {
            assert(choices(u, ListKey::Every) =~= pieces(true, u));
        },
        _ => {
            assert(choices(u, ListKey::Every) =~= pieces(true, u));
        },
    }
}

// ---- How often a row has a key
/// How many of some values are this text.
spec fn times_text(items: Seq<Value>, t: Text) -> nat
    decreases items.len(),
{
    if items.len() == 0 {
        0
    } else {
        times_text(items.drop_last(), t) + if key(items.last()) == Key::Str(t) {
            1nat
        } else {
            0
        }
    }
}

/// What is missing is no text.
proof fn lemma_times_present(items: Seq<Value>, t: Text)
    ensures
        times_text(present(items), t) == times_text(items, t),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        lemma_times_present(items.drop_last(), t);
        let before = present(items.drop_last());
        if !(items.last() is Missing) {
            assert(present(items) == before.push(items.last()));
            assert(before.push(items.last()).drop_last() =~= before);
        }
    }
}

/// Of texts it is how many of the values have this one.
proof fn lemma_times_texts(items: Seq<Value>, t: Text)
    ensures
        times_text(texts_in(items).map_values(a_text()), t) == items.filter(
            |x: Value| text_of(x) == Some(t),
        ).len(),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let front = items.drop_last();
        let x = items.last();
        lemma_times_texts(front, t);
        let before = texts_in(front).map_values(a_text());
        if text_of(x) is Some {
            let s = text_of(x)->0;
            assert(texts_in(items) =~= texts_in(front).push(s));
            assert(texts_in(items).map_values(a_text()) =~= before.push(Value::Str(s)));
            assert(before.push(Value::Str(s)).drop_last() =~= before);
        } else {
            assert(texts_in(items) =~= texts_in(front));
        }
    } else {
        assert(texts_in(items) =~= Seq::empty());
    }
}

/// How many ways there are is the product.
proof fn lemma_times_product(columns: Seq<Seq<Value>>, k: Seq<Text>)
    requires
        columns.len() == k.len(),
        columns.len() > 0,
    ensures
        times_of(product(columns), k.map_values(|t: Text| Key::Str(t))) == times_of(
            product(columns.drop_last()),
            k.drop_last().map_values(|t: Text| Key::Str(t)),
        ) * times_text(columns.last(), k.last()),
{
    let last = columns.last();
    let fronts = product(columns.drop_last());
    let g = |front: Seq<Value>| last.map_values(|v: Value| front.push(v));
    lemma_flattened(fronts, g);
    assert forall|i: int| 0 <= i < fronts.len() implies (#[trigger] fronts[i]).len() == k.len()
        - 1 by {
        lemma_product_has(columns.drop_last(), fronts[i]);
        assert(fronts.contains(fronts[i]));
    }
    lemma_times_fronts(fronts, last, k);
}

/// Lists one after another, as [`flat`] has them.
proof fn lemma_flattened<A, B>(of: Seq<A>, g: spec_fn(A) -> Seq<B>)
    ensures
        of.map_values(g).flatten() == flat(of, g),
    decreases of.len(),
{
    let all = of.map_values(g);
    if of.len() == 0 {
        assert(all =~= Seq::empty());
        assert(all.flatten() =~= Seq::empty());
    } else {
        lemma_flattened(of.drop_last(), g);
        assert(all.drop_last() =~= of.drop_last().map_values(g));
        assert(all =~= all.drop_last().push(g(of.last())));
        all.drop_last().lemma_flatten_push(g(of.last()));
    }
}

/// How often a key is among two lists.
proof fn lemma_times_add(a: Seq<Seq<Value>>, b: Seq<Seq<Value>>, k: Seq<Key>)
    ensures
        times_of(a + b, k) == times_of(a, k) + times_of(b, k),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_times_add(a, b.drop_last(), k);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// One front, with each last value.
proof fn lemma_times_lasts(front: Seq<Value>, last: Seq<Value>, k: Seq<Text>)
    requires
        k.len() > 0,
        front.len() == k.len() - 1,
    ensures
        times_of(last.map_values(|v: Value| front.push(v)), k.map_values(|t: Text| Key::Str(t)))
            == if as_keys(front) == k.drop_last().map_values(|t: Text| Key::Str(t)) {
            times_text(last, k.last())
        } else {
            0
        },
    decreases last.len(),
{
    let all = last.map_values(|v: Value| front.push(v));
    let ks = k.map_values(|t: Text| Key::Str(t));
    let ks_front = k.drop_last().map_values(|t: Text| Key::Str(t));
    if last.len() > 0 {
        lemma_times_lasts(front, last.drop_last(), k);
        assert(all.drop_last() =~= last.drop_last().map_values(|v: Value| front.push(v)));
        let x = front.push(last.last());
        assert(all.last() == x);
        assert(as_keys(x) =~= as_keys(front).push(key(last.last())));
        assert(ks =~= ks_front.push(Key::Str(k.last())));
        if as_keys(x) == ks {
            assert(as_keys(front) =~= as_keys(x).drop_last());
            assert(ks_front =~= ks.drop_last());
            assert(as_keys(x).last() == ks.last());
        }
    }
}

/// Each front, with each last value.
proof fn lemma_times_fronts(fronts: Seq<Seq<Value>>, last: Seq<Value>, k: Seq<Text>)
    requires
        k.len() > 0,
    ensures
        (forall|i: int| 0 <= i < fronts.len() ==> (#[trigger] fronts[i]).len() == k.len() - 1)
            ==> times_of(
            flat(fronts, |front: Seq<Value>| last.map_values(|v: Value| front.push(v))),
            k.map_values(|t: Text| Key::Str(t)),
        ) == times_of(fronts, k.drop_last().map_values(|t: Text| Key::Str(t))) * times_text(
            last,
            k.last(),
        ),
    decreases fronts.len(),
{
    let g = |front: Seq<Value>| last.map_values(|v: Value| front.push(v));
    let ks = k.map_values(|t: Text| Key::Str(t));
    let ks_front = k.drop_last().map_values(|t: Text| Key::Str(t));
    let n = times_text(last, k.last());
    if fronts.len() > 0 && forall|i: int|
        0 <= i < fronts.len() ==> (#[trigger] fronts[i]).len() == k.len() - 1 {
        let rest = fronts.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).len() == k.len()
            - 1 by {
            assert(rest[i] == fronts[i]);
        }
        lemma_times_fronts(rest, last, k);
        lemma_times_add(flat(rest, g), g(fronts.last()), ks);
        assert(fronts[fronts.len() - 1] == fronts.last());
        lemma_times_lasts(fronts.last(), last, k);
        let m = times_of(rest, ks_front);
        assert((m + 1) * n == m * n + n) by (nonlinear_arith);
        assert((m + 0) * n == m * n);
    } else {
        assert(0 * n == 0);
    }
}

/// A key that lacks a value is not one of texts, so what is left has it as often.
proof fn lemma_times_left(of: Seq<Seq<Value>>, k: Seq<Text>)
    ensures
        times_of(of.filter(|w: Seq<Value>| !lacks(w)), k.map_values(|t: Text| Key::Str(t)))
            == times_of(of, k.map_values(|t: Text| Key::Str(t))),
    decreases of.len(),
{
    reveal(Seq::filter);
    let ks = k.map_values(|t: Text| Key::Str(t));
    let left = |w: Seq<Value>| !lacks(w);
    if of.len() > 0 {
        lemma_times_left(of.drop_last(), k);
        let before = of.drop_last().filter(left);
        let w = of.last();
        if lacks(w) {
            let i = choose|i: int| 0 <= i < w.len() && (#[trigger] w[i]) is Missing;
            if as_keys(w) == ks {
                assert(as_keys(w)[i] is Missing);
                assert(as_keys(w).len() == ks.len());
                assert(ks[i] == Key::Str(k[i]));
            }
        } else {
            assert(of.filter(left) == before.push(w));
            assert(before.push(w).drop_last() =~= before);
        }
    }
}

/// Whether the key terms of a row have the texts of its fields.
pub open spec fn all_textual(cells: Seq<Value>, values: Seq<Value>) -> bool {
    &&& values.len() == cells.len()
    &&& forall|i: int| 0 <= i < cells.len() ==> textual(#[trigger] cells[i], values[i])
}

/// The ways of all but the last field, and how often those of the last one.
proof fn lemma_times_ways(cells: Seq<Value>, values: Seq<Value>, k: Seq<Text>)
    requires
        all_textual(cells, values),
        k.len() == cells.len(),
    ensures
        times_of(
            product(values.map_values(|v: Value| choices(v, ListKey::Every))),
            k.map_values(|t: Text| Key::Str(t)),
        ) == times_in(cells, k, false),
    decreases k.len(),
{
    let columns = values.map_values(|v: Value| choices(v, ListKey::Every));
    let ks = k.map_values(|t: Text| Key::Str(t));
    if k.len() == 0 {
        let none = Seq::<Value>::empty();
        assert(columns =~= Seq::empty());
        assert(product(columns) == seq![none]);
        reveal_with_fuel(times_of, 2);
        assert(as_keys(none) =~= ks);
        assert(seq![none].last() == none);
        assert(seq![none].drop_last() =~= Seq::empty());
    } else {
        let n = k.len() - 1;
        let (front, before) = (cells.drop_last(), values.drop_last());
        assert(all_textual(front, before)) by {
            assert forall|i: int| 0 <= i < front.len() implies textual(
                #[trigger] front[i],
                before[i],
            ) by {
                assert(front[i] == cells[i]);
            }
        }
        lemma_times_ways(front, before, k.drop_last());
        lemma_times_product(columns, k);
        assert(columns.drop_last() =~= before.map_values(|v: Value| choices(v, ListKey::Every)));
        assert(columns.last() == choices(values.last(), ListKey::Every));
        assert(textual(cells[n], values[n]));
        lemma_choices(cells.last(), values.last());
        let col = pieces(true, values.last());
        lemma_times_present(col, k.last());
        lemma_times_texts(values_of(cells.last()), k.last());
    }
}

/// How often a row has a key.
pub proof fn lemma_times(cells: Seq<Value>, values: Seq<Value>, k: Seq<Text>)
    requires
        all_textual(cells, values),
        k.len() == cells.len(),
    ensures
        times_of(ways(values), k.map_values(|t: Text| Key::Str(t))) == times_in(cells, k, false),
{
    lemma_times_ways(cells, values, k);
    lemma_times_left(product(values.map_values(|v: Value| choices(v, ListKey::Every))), k);
}

/// Whether a key is so many texts.
pub open spec fn is_texts(n: nat) -> spec_fn(Seq<Value>) -> bool {
    |k: Seq<Value>| k.len() == n && forall|i: int| 0 <= i < k.len() ==> (#[trigger] k[i]) is Str
}

/// A key that a row has is so many texts.
pub proof fn lemma_ways_texts(cells: Seq<Value>, values: Seq<Value>)
    requires
        all_textual(cells, values),
    ensures
        forall|j: int|
            0 <= j < ways(values).len() ==> is_texts(cells.len())(#[trigger] ways(values)[j]),
{
    let columns = values.map_values(|v: Value| choices(v, ListKey::Every));
    let all = product(columns);
    assert forall|j: int| 0 <= j < ways(values).len() implies is_texts(cells.len())(
        #[trigger] ways(values)[j],
    ) by {
        let w = ways(values)[j];
        lemma_filtered_in(all, |k: Seq<Value>| !lacks(k), j);
        lemma_product_has(columns, w);
        assert forall|i: int| 0 <= i < w.len() implies (#[trigger] w[i]) is Str by {
            assert(columns[i].contains(w[i]));
            assert(textual(cells[i], values[i]));
            lemma_choices(cells[i], values[i]);
            assert(!(w[i] is Missing));
            let col = pieces(true, values[i]);
            assert(columns[i] == col);
            let c = choose|c: int| 0 <= c < col.len() && col[c] == w[i];
            lemma_there(col, c);
            let there = present(col);
            let d = choose|d: int| 0 <= d < there.len() && there[d] == w[i];
            assert(there[d] is Str);
        }
    }
}

/// What a filter keeps was there, and is kept.
pub(in crate::spl) proof fn lemma_filtered_in<A>(items: Seq<A>, keep: spec_fn(A) -> bool, k: int)
    requires
        0 <= k < items.filter(keep).len(),
    ensures
        items.contains(items.filter(keep)[k]),
        keep(items.filter(keep)[k]),
    decreases items.len(),
{
    reveal(Seq::filter);
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert(items[items.len() - 1] == x);
        if k < front.filter(keep).len() {
            lemma_filtered_in(front, keep, k);
            let j = choose|j: int| 0 <= j < front.len() && front[j] == front.filter(keep)[k];
            assert(items[j] == front[j]);
        }
    }
}

/// What is not missing is among what is there.
proof fn lemma_there(items: Seq<Value>, k: int)
    requires
        0 <= k < items.len(),
        !(items[k] is Missing),
    ensures
        present(items).contains(items[k]),
    decreases items.len(),
{
    reveal(Seq::filter);
    let before = present(items.drop_last());
    if k < items.len() - 1 {
        lemma_there(items.drop_last(), k);
        let j = choose|j: int| 0 <= j < before.len() && before[j] == items.drop_last()[k];
        assert(present(items)[j] == items[k]);
    } else {
        assert(present(items) == before.push(items[k]));
        assert(present(items)[before.len() as int] == items[k]);
    }
}

// ---- The rows of a group
/// The rows of a table, one by one.
pub open spec fn rows_in_turn(table: Tuples) -> Seq<Record> {
    Seq::new(table.len(), |i: int| table[i].row)
}

/// The rows of a key, as Splunk has them of the same table.
pub proof fn lemma_same_members(
    table: Tuples,
    values: spec_fn(Record) -> Seq<Value>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
    n: nat,
)
    requires
        n <= table.len(),
        forall|i: int|
            0 <= i < table.len() ==> all_textual(
                cells((#[trigger] table[i]).row),
                values(table[i].row),
            ) && cells(table[i].row).len() == k.len(),
    ensures
        rows_of(ways_of(table, values), n, k.map_values(|t: Text| Key::Str(t))).map_values(
            |i: int| table[i].row,
        ) == members(rows_in_turn(table).take(n as int), cells, k, false),
    decreases n,
{
    let ks = k.map_values(|t: Text| Key::Str(t));
    let row = |i: int| table[i].row;
    let all = rows_in_turn(table).take(n as int);
    if n == 0 {
        assert(rows_of(ways_of(table, values), n, ks).map_values(row) =~= Seq::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_same_members(table, values, cells, k, m);
        assert(all.drop_last() =~= rows_in_turn(table).take(m as int));
        let last = table[m as int].row;
        assert(all.last() == last);
        lemma_times(cells(last), values(last), k);
        let before = rows_of(ways_of(table, values), m, ks);
        let times = times_of(ways_of(table, values)(m as int), ks);
        assert((before + copies(times, m as int)).map_values(row) =~= before.map_values(row)
            + Seq::new(times, |i: int| last));
        assert(Seq::new(times, |i: int| last) =~= Seq::new(
            times_in(cells(all.last()), k, false),
            |i: int| all.last(),
        ));
    }
}

/// The rows of a table in one order or another have the same members of a group.
pub proof fn lemma_members_bag(
    a: Seq<Record>,
    b: Seq<Record>,
    cells: spec_fn(Record) -> Seq<Value>,
    k: Seq<Text>,
)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        members(a, cells, k, false).to_multiset() == members(b, cells, k, false).to_multiset(),
{
    let q = |row: Record| Seq::new(times_in(cells(row), k, false), |i: int| row);
    lemma_members_flat(a, cells, k);
    lemma_members_flat(b, cells, k);
    lemma_flat_bag(a, b, q);
}

/// The members, as [`flat`] has them.
proof fn lemma_members_flat(rows: Seq<Record>, cells: spec_fn(Record) -> Seq<Value>, k: Seq<Text>)
    ensures
        members(rows, cells, k, false) == flat(
            rows,
            |row: Record| Seq::new(times_in(cells(row), k, false), |i: int| row),
        ),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_members_flat(rows.drop_last(), cells, k);
        assert(Seq::new(times_in(cells(rows.last()), k, false), |i: int| rows.last()) =~= (|
            row: Record,
        |
            Seq::new(times_in(cells(row), k, false), |i: int| row))(rows.last()));
    }
}

/// Of no key all rows are.
pub proof fn lemma_no_key_members(rows: Seq<Record>, cells: spec_fn(Record) -> Seq<Value>)
    ensures
        members(rows, cells, Seq::empty(), false) == rows,
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_no_key_members(rows.drop_last(), cells);
        assert(rows.drop_last() + Seq::new(1nat, |i: int| rows.last()) =~= rows);
    } else {
        assert(rows =~= Seq::empty());
    }
}

/// A table in an order has the rows of the table.
pub proof fn lemma_arranged_bag(table: Tuples, found: Seq<int>)
    requires
        is_order(found, table.len()),
    ensures
        arranged(table, found).to_multiset() == rows_in_turn(table).to_multiset(),
{
    let n = table.len();
    let ids = Seq::new(n, |i: int| i);
    assert(is_order(ids, n));
    lemma_orders_bag(found, ids, n);
    let at = |i: int| table[i].row;
    lemma_map_multiset(found, ids, at);
    assert(ids.map_values(at) =~= rows_in_turn(table));
}

} // verus!
