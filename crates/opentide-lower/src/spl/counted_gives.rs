//! What an aggregate says of the values that it reads, and what Splunk's gives of them.
//!
//! What is proved: `count`, `distinct` and `set` of the values of some rows, in whatever order
//! the engine reads them, are Splunk's `count`, `dc` and `values` of the same rows in any order
//! of theirs ([`lemma_counted`], [`lemma_distinct`], [`lemma_set_of`], [`lemma_gives_bag`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{aggregated, percentile_at};
use opentide_semantics::env::Env;
use opentide_semantics::function::{different, present};
use opentide_semantics::module as means;
use opentide_semantics::number::fraction;
use opentide_semantics::value::{Record, Text, Value, key, keys, listed, one, texts};
use opentide_semantics::words::Method;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::stages::statistics::{amount, unblanked};

use super::counted_ends::{by_time, lemma_time_bag};
use super::counted_range::lemma_range_bag;
use super::counted_rows::{a_text, flat, lemma_flat_bag};
use super::counted_spreads::{is_spread, lemma_same_spread};
use super::counted_sums::{
    is_ready, lemma_filter_bag, lemma_numbers_bag, lemma_numbers_in, lemma_outer_bag,
    lemma_ready_items, lemma_same_total, lemma_sum_bag,
};
use super::meaning::Layout;
use super::meaning::stages::Searched;
use super::meaning::stages::rows::texts_held;
use super::meaning::stages::statistics::{
    Asked, Function, Of, exact_until, gives, held_in, in_size, is_set, numbers_in, outer, read_of,
    same_number, spread_over, texts_in, values_of,
};
use super::meaning::terms::text_of;
use crate::told::repeated::{goes_up, is_of, up};

verus! {

// ---- What is there
/// The same values in another order, those that are missing left out of both.
pub proof fn lemma_present_bag(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        present(a).to_multiset() == present(b).to_multiset(),
{
    lemma_as_flat(a);
    lemma_as_flat(b);
    lemma_flat_bag(a, b, alone_there());
}

/// A value alone, where it is there.
spec fn alone_there() -> spec_fn(Value) -> Seq<Value> {
    |v: Value|
        if v is Missing {
            Seq::empty()
        } else {
            seq![v]
        }
}

proof fn lemma_as_flat(a: Seq<Value>)
    ensures
        present(a) == flat(a, alone_there()),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        lemma_as_flat(a.drop_last());
        let before = present(a.drop_last());
        if a.last() is Missing {
            assert(before + Seq::<Value>::empty() =~= before);
        } else {
            assert(before + seq![a.last()] =~= before.push(a.last()));
        }
    } else {
        assert(present(a) =~= Seq::empty());
    }
}

/// The items of one list are those of the other.
pub(in crate::spl) proof fn lemma_same_items<T>(a: Seq<T>, b: Seq<T>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.len() == b.len(),
        forall|x: T| #[trigger] a.contains(x) <==> b.contains(x),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert forall|x: T| #[trigger] a.contains(x) <==> b.contains(x) by {
        vstd::seq_lib::to_multiset_contains(a, x);
        vstd::seq_lib::to_multiset_contains(b, x);
    }
    assert(a.len() == a.to_multiset().len());
    assert(b.len() == b.to_multiset().len());
}

// ---- count
/// `count` is how many are there.
pub proof fn lemma_counted(e: Env, a: means::Aggregate, items: Seq<Value>, v: Value)
    requires
        a.agg is Count,
        is_of(e, a, items, v),
    ensures
        v == Value::Int(present(items).len() as int),
{
    let every = choose|every: Seq<Value>|
        #![trigger present(every)]
        every.to_multiset() == items.to_multiset() && (a.order is Some ==> goes_up(every)) && v
            == aggregated(e, a, every, present(every));
    lemma_present_bag(every, items);
    lemma_same_items(present(every), present(items));
}

// ---- Texts, each once
/// Whether some values are texts.
spec fn are_texts(items: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < items.len() ==> (#[trigger] items[i]) is Str
}

/// The texts that they are.
spec fn as_texts(items: Seq<Value>) -> Seq<Text> {
    items.map_values(|v: Value| v->Str_0)
}

/// Texts, each once: those that there are, and in order where they were.
proof fn lemma_different_texts(items: Seq<Value>)
    requires
        are_texts(items),
    ensures
        are_texts(different(items)),
        different(items).len() <= items.len(),
        items.len() > 0 ==> different(items).len() > 0,
        forall|v: Value| #[trigger] different(items).contains(v) <==> items.contains(v),
        forall|i: int, j: int|
            0 <= i < j < different(items).len() ==> (#[trigger] different(items)[i]) != (
            #[trigger] different(items)[j]),
        goes_up(items) ==> goes_up(different(items)),
    decreases items.len(),
{
    let out = different(items);
    if items.len() > 0 {
        let (front, x) = (items.drop_last(), items.last());
        assert(x == items[items.len() - 1]);
        assert(are_texts(front)) by {
            assert forall|i: int| 0 <= i < front.len() implies (#[trigger] front[i]) is Str by {
                assert(front[i] == items[i]);
            }
        }
        lemma_different_texts(front);
        let before = different(front);
        lemma_among(before, x);
        assert forall|v: Value| items.contains(v) <==> front.contains(v) || v == x by {
            if items.contains(v) {
                let i = choose|i: int| 0 <= i < items.len() && items[i] == v;
                if i < front.len() {
                    assert(front[i] == v);
                }
            }
            if front.contains(v) {
                let i = choose|i: int| 0 <= i < front.len() && front[i] == v;
                assert(items[i] == v);
            }
        }
        if before.contains(x) {
            assert(out == before);
        } else {
            assert(out == before.push(x));
            assert forall|v: Value| #[trigger]
                out.contains(v) <==> before.contains(v) || v == x by {
                if before.contains(v) {
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == v;
                    assert(out[i] == v);
                }
                assert(out[before.len() as int] == x);
            }
            assert forall|i: int, j: int| 0 <= i < j < out.len() implies (#[trigger] out[i]) != (
            #[trigger] out[j]) by {
                assert(before.contains(before[i]));
            }
        }
        if goes_up(items) {
            assert(goes_up(front)) by {
                assert forall|i: int, j: int| 0 <= i < j < front.len() implies up(
                    #[trigger] front[i],
                    #[trigger] front[j],
                ) by {
                    assert(front[i] == items[i] && front[j] == items[j]);
                }
            }
            if !before.contains(x) {
                assert forall|i: int, j: int| 0 <= i < j < out.len() implies up(
                    #[trigger] out[i],
                    #[trigger] out[j],
                ) by {
                    assert(out[i] == before[i]);
                    if j < before.len() {
                        assert(out[j] == before[j]);
                    } else {
                        assert(before.contains(before[i]));
                        let k = choose|k: int| 0 <= k < front.len() && front[k] == before[i];
                        assert(items[k] == out[i] && items[items.len() - 1] == out[j]);
                    }
                }
            }
        }
    }
}

/// A text is among some where one has its key.
proof fn lemma_among(before: Seq<Value>, x: Value)
    requires
        are_texts(before),
        x is Str,
    ensures
        opentide_semantics::test::has_key(before, x) <==> before.contains(x),
{
    if before.contains(x) {
        let i = choose|i: int| 0 <= i < before.len() && before[i] == x;
        assert(key(before[i]) == key(x));
    }
    if opentide_semantics::test::has_key(before, x) {
        let i = choose|i: int| 0 <= i < before.len() && key(#[trigger] before[i]) == key(x);
        assert(before[i] is Str);
        assert(before[i] == x);
    }
}

/// What there is of texts is those texts.
proof fn lemma_present_texts(every: Seq<Value>, items: Seq<Value>, ts: Seq<Text>)
    requires
        every.to_multiset() == items.to_multiset(),
        present(items).to_multiset() == ts.map_values(a_text()).to_multiset(),
    ensures
        are_texts(present(every)),
        present(every).len() == ts.len(),
        forall|t: Text| #[trigger] present(every).contains(Value::Str(t)) <==> ts.contains(t),
{
    let read = present(every);
    let all = ts.map_values(a_text());
    lemma_present_bag(every, items);
    lemma_same_items(read, all);
    assert forall|i: int| 0 <= i < read.len() implies (#[trigger] read[i]) is Str by {
        assert(read.contains(read[i]));
        let j = choose|j: int| 0 <= j < all.len() && all[j] == read[i];
        assert(all[j] == Value::Str(ts[j]));
    }
    assert forall|t: Text| #[trigger] read.contains(Value::Str(t)) <==> ts.contains(t) by {
        if ts.contains(t) {
            let j = choose|j: int| 0 <= j < ts.len() && ts[j] == t;
            assert(all[j] == Value::Str(t));
        }
        if all.contains(Value::Str(t)) {
            let j = choose|j: int| 0 <= j < all.len() && all[j] == Value::Str(t);
            assert(ts[j] == t);
        }
    }
}

// ---- dc
/// `distinct` of texts is how many texts there are.
pub proof fn lemma_distinct(e: Env, a: means::Aggregate, items: Seq<Value>, ts: Seq<Text>, v: Value)
    requires
        a.agg is Distinct,
        is_of(e, a, items, v),
        present(items).to_multiset() == ts.map_values(a_text()).to_multiset(),
    ensures
        v == Value::Int(ts.to_set().len() as int),
{
    let every = choose|every: Seq<Value>|
        #![trigger present(every)]
        every.to_multiset() == items.to_multiset() && (a.order is Some ==> goes_up(every)) && v
            == aggregated(e, a, every, present(every));
    lemma_present_texts(every, items, ts);
    lemma_most(present(every), ts);
}

// ---- values
/// Whether a value is some texts as a column holds them: none, one or several, no more than
/// `most`.
pub open spec fn some_texts(v: Value, most: nat) -> bool {
    v is Missing || (v matches Value::List(items) && 0 < items.len() <= most && forall|i: int|
        0 <= i < items.len() ==> (#[trigger] items[i]) is Str)
}

/// `set` of texts, in the order of the texts, is Splunk's `values`.
#[verifier::spinoff_prover]
pub proof fn lemma_set_of(
    e: Env,
    a: means::Aggregate,
    items: Seq<Value>,
    held: Seq<Value>,
    v: Value,
)
    requires
        a.agg is Distincts,
        a.order is Some,
        a.max is None,
        a.empty == Some(Value::Missing),
        is_of(e, a, items, v),
        present(items).to_multiset() == texts_in(held).map_values(a_text()).to_multiset(),
    ensures
        is_set(held, one(v)),
        some_texts(v, texts_in(held).to_set().len()),
{
    let ts = texts_in(held);
    let every = choose|every: Seq<Value>|
        #![trigger present(every)]
        every.to_multiset() == items.to_multiset() && (a.order is Some ==> goes_up(every)) && v
            == aggregated(e, a, every, present(every));
    lemma_present_texts(every, items, ts);
    let read = present(every);
    lemma_goes_up_there(every);
    lemma_different_texts(read);
    let once = different(read);
    lemma_most(read, ts);
    if ts.len() == 0 {
        assert(once.len() == 0);
        assert(v == Value::Missing);
    } else {
        assert(v == Value::List(once));
        lemma_set_texts(once, ts, held);
    }
}

/// No more than there are texts.
proof fn lemma_most(read: Seq<Value>, ts: Seq<Text>)
    requires
        are_texts(read),
        forall|t: Text| #[trigger] read.contains(Value::Str(t)) <==> ts.contains(t),
    ensures
        different(read).len() == ts.to_set().len(),
{
    lemma_different_texts(read);
    let once = different(read);
    let of = as_texts(once);
    assert(of.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < of.len() && 0 <= j < of.len() && i != j implies of[i]
            != of[j] by {
            assert(once[i] is Str && once[j] is Str);
            if i < j {
                assert(once[i] != once[j]);
            } else {
                assert(once[j] != once[i]);
            }
        }
    }
    of.unique_seq_to_set();
    assert forall|t: Text| of.contains(t) <==> ts.contains(t) by {
        if of.contains(t) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == t;
            assert(once[i] is Str);
            assert(once[i] == Value::Str(t));
            assert(once.contains(Value::Str(t)));
        }
        if ts.contains(t) {
            assert(read.contains(Value::Str(t)));
            assert(once.contains(Value::Str(t)));
            let i = choose|i: int| 0 <= i < once.len() && once[i] == Value::Str(t);
            assert(of[i] == t);
        }
    }
    assert(of.to_set() =~= ts.to_set());
}

/// What is there of values that go up goes up.
proof fn lemma_goes_up_there(every: Seq<Value>)
    requires
        goes_up(every),
    ensures
        goes_up(present(every)),
    decreases every.len(),
{
    reveal(Seq::filter);
    if every.len() > 0 {
        let (front, x) = (every.drop_last(), every.last());
        assert(goes_up(front)) by {
            assert forall|i: int, j: int| 0 <= i < j < front.len() implies up(
                #[trigger] front[i],
                #[trigger] front[j],
            ) by {
                assert(front[i] == every[i] && front[j] == every[j]);
            }
        }
        lemma_goes_up_there(front);
        let before = present(front);
        if !(x is Missing) {
            let out = before.push(x);
            assert(present(every) == out);
            assert forall|i: int, j: int| 0 <= i < j < out.len() implies up(
                #[trigger] out[i],
                #[trigger] out[j],
            ) by {
                assert(out[i] == before[i]);
                if j < before.len() {
                    assert(out[j] == before[j]);
                } else {
                    lemma_was_there(front, i);
                    let k = choose|k: int| 0 <= k < front.len() && front[k] == before[i];
                    assert(every[k] == out[i] && every[every.len() - 1] == out[j]);
                }
            }
        }
    }
}

/// What is there was there.
proof fn lemma_was_there(items: Seq<Value>, k: int)
    requires
        0 <= k < present(items).len(),
    ensures
        items.contains(present(items)[k]),
    decreases items.len(),
{
    reveal(Seq::filter);
    let before = present(items.drop_last());
    if k < before.len() {
        lemma_was_there(items.drop_last(), k);
        let j = choose|j: int| 0 <= j < items.len() - 1 && items.drop_last()[j] == before[k];
        assert(items[j] == before[k]);
    } else {
        assert(items[items.len() - 1] == items.last());
    }
}

/// Texts in order, each once, are the set of them.
proof fn lemma_set_texts(once: Seq<Value>, ts: Seq<Text>, held: Seq<Value>)
    requires
        ts == texts_in(held),
        are_texts(once),
        once.len() > 0,
        ts.len() > 0,
        goes_up(once),
        forall|t: Text| #[trigger] once.contains(Value::Str(t)) <==> ts.contains(t),
        forall|i: int, j: int|
            0 <= i < j < once.len() ==> (#[trigger] once[i]) != (#[trigger] once[j]),
    ensures
        is_set(held, one(Value::List(once))),
{
    let v = one(Value::List(once));
    assert(once[0] is Str);
    super::cells::lemma_one_twice(Value::List(once));
    assert(listed(one(v)) =~= once) by {
        if once.len() == 1 {
            reveal_with_fuel(one, 2);
            assert(v == once[0]);
        }
    }
    let given = texts_held(v);
    assert forall|i: int| 0 <= i < given.len() implies #[trigger] given[i] == Some(
        once[i]->Str_0,
    ) by {
        assert(once[i] is Str);
    }
    assert forall|i: int| 0 <= i < given.len() implies (#[trigger] given[i] matches Some(t)
        && ts.contains(t)) by {
        assert(once[i] is Str);
        assert(once.contains(once[i]));
        assert(once[i] == Value::Str(once[i]->Str_0));
    }
    assert forall|k: int| 0 <= k < ts.len() implies given.contains(Some(#[trigger] ts[k])) by {
        assert(ts.contains(ts[k]));
        assert(once.contains(Value::Str(ts[k])));
        let i = choose|i: int| 0 <= i < once.len() && once[i] == Value::Str(ts[k]);
        assert(given[i] == Some(ts[k]));
    }
    assert forall|i: int, j: int| 0 <= i < j < given.len() implies texts(
        (#[trigger] given[i])->0,
        (#[trigger] given[j])->0,
    ) is Before by {
        let (a, b) = (once[i], once[j]);
        assert(a is Str && b is Str && a != b);
        assert(up(a, b));
        reveal(up);
        opentide_semantics::records::lemma_texts(a->Str_0, b->Str_0);
    }
}

// ---- The same rows in another order
/// The values of some rows, one row after another.
pub(in crate::spl) proof fn lemma_held_flat(s: Searched, cols: Layout, rows: Seq<Record>, of: Of)
    ensures
        held_in(s, cols, rows, of) == flat(
            rows,
            |row: Record| values_of(read_of(s, cols, row, of)),
        ),
    decreases rows.len(),
{
    if rows.len() > 0 {
        lemma_held_flat(s, cols, rows.drop_last(), of);
    }
}

/// Their texts.
proof fn lemma_texts_bag(a: Seq<Value>, b: Seq<Value>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        texts_in(a).to_multiset() == texts_in(b).to_multiset(),
{
    lemma_texts_flat(a);
    lemma_texts_flat(b);
    lemma_flat_bag(a, b, its_text());
}

spec fn its_text() -> spec_fn(Value) -> Seq<Text> {
    |x: Value|
        if text_of(x) is Some {
            seq![text_of(x)->0]
        } else {
            Seq::empty()
        }
}

proof fn lemma_texts_flat(a: Seq<Value>)
    ensures
        texts_in(a) == flat(a, its_text()),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        lemma_texts_flat(a.drop_last());
        assert(texts_in(a) =~= texts_in(a.drop_last()) + its_text()(a.last()));
    } else {
        assert(texts_in(a) =~= Seq::empty());
    }
}

/// Whether an aggregate is one that reads no order of the rows.
pub(in crate::spl) open spec fn is_unordered(f: Function) -> bool {
    f is Count || f is Distinct || f is Values || f is Sum || f is Mean || f is Least
        || f is Greatest || is_spread(f) || by_time(f) || f is Percentile || f is Range
}

/// The values and the texts of the rows in another order.
pub(in crate::spl) proof fn lemma_held_bag(
    s: Searched,
    cols: Layout,
    a: Seq<Record>,
    b: Seq<Record>,
    of: Of,
)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        a.len() == b.len(),
        held_in(s, cols, a, of).to_multiset() == held_in(s, cols, b, of).to_multiset(),
        held_in(s, cols, a, of).len() == held_in(s, cols, b, of).len(),
        texts_in(held_in(s, cols, a, of)).len() == texts_in(held_in(s, cols, b, of)).len(),
        texts_in(held_in(s, cols, a, of)).to_set() == texts_in(held_in(s, cols, b, of)).to_set(),
        forall|t: Text| #[trigger]
            texts_in(held_in(s, cols, a, of)).contains(t) <==> texts_in(
                held_in(s, cols, b, of),
            ).contains(t),
{
    let q = |row: Record| values_of(read_of(s, cols, row, of));
    lemma_held_flat(s, cols, a, of);
    lemma_held_flat(s, cols, b, of);
    lemma_flat_bag(a, b, q);
    let (x, y) = (held_in(s, cols, a, of), held_in(s, cols, b, of));
    lemma_same_items(a, b);
    lemma_same_items(x, y);
    lemma_texts_bag(x, y);
    lemma_same_items(texts_in(x), texts_in(y));
    assert(texts_in(x).to_set() =~= texts_in(y).to_set());
}

/// The set of some texts is that of the same ones.
proof fn lemma_set_bag(x: Seq<Value>, y: Seq<Value>, v: Value)
    requires
        texts_in(x).len() == texts_in(y).len(),
        forall|t: Text| #[trigger] texts_in(x).contains(t) <==> texts_in(y).contains(t),
        is_set(x, v),
    ensures
        is_set(y, v),
{
    let (t, u) = (texts_in(x), texts_in(y));
    let given = texts_held(v);
    if t.len() > 0 {
        assert forall|k: int| 0 <= k < u.len() implies given.contains(Some(#[trigger] u[k])) by {
            assert(texts_in(y).contains(u[k]));
            assert(texts_in(x).contains(u[k]));
            let i = choose|i: int| 0 <= i < t.len() && t[i] == u[k];
            assert(given.contains(Some(t[i])));
        }
    }
}

/// Whether it is proved of some rows does not depend on their order.
pub(in crate::spl) proof fn lemma_ready_bag(
    s: Searched,
    cols: Layout,
    a: Seq<Record>,
    b: Seq<Record>,
    ask: Asked,
)
    requires
        a.to_multiset() == b.to_multiset(),
        is_ready(ask, held_in(s, cols, a, ask.of)),
    ensures
        is_ready(ask, held_in(s, cols, b, ask.of)),
{
    lemma_held_bag(s, cols, a, b, ask.of);
    lemma_ready_items(ask, held_in(s, cols, a, ask.of), held_in(s, cols, b, ask.of));
}

/// A percentile of the numbers of some values is one of them in any order.
#[verifier::spinoff_prover]
proof fn lemma_percentile_bag(x: Seq<Value>, y: Seq<Value>, p: Value, v: Value)
    requires
        x.to_multiset() == y.to_multiset(),
        ({
            let numbers = numbers_in(x.filter(unblanked()), false);
            if numbers.len() == 0 {
                v is Missing
            } else if numbers.len() > exact_until() {
                v is Int || v is Real
            } else {
                exists|sorted: Seq<Value>| #[trigger]
                    in_size(numbers, sorted) && same_number(
                        v,
                        percentile_at(sorted, fraction(p), Method::Linear),
                    )
            }
        }),
    ensures
        ({
            let numbers = numbers_in(y.filter(unblanked()), false);
            if numbers.len() == 0 {
                v is Missing
            } else if numbers.len() > exact_until() {
                v is Int || v is Real
            } else {
                exists|sorted: Seq<Value>| #[trigger]
                    in_size(numbers, sorted) && same_number(
                        v,
                        percentile_at(sorted, fraction(p), Method::Linear),
                    )
            }
        }),
{
    hide(unblanked);
    hide(percentile_at);
    hide(fraction);
    hide(amount);
    hide(numbers_in);
    lemma_filter_bag(x, y, unblanked());
    let (x, y) = (x.filter(unblanked()), y.filter(unblanked()));
    lemma_numbers_bag(x, y);
    let (one, two) = (numbers_in(x, false), numbers_in(y, false));
    lemma_same_items(one, two);
    if 0 < one.len() <= exact_until() {
        let sorted = choose|sorted: Seq<Value>| #[trigger]
            in_size(one, sorted) && same_number(
                v,
                percentile_at(sorted, fraction(p), Method::Linear),
            );
        assert(in_size(two, sorted));
    }
}

/// What it gives of some rows it gives of them in any order.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_gives_bag(
    s: Searched,
    cols: Layout,
    a: Seq<Record>,
    b: Seq<Record>,
    ask: Asked,
    v: Value,
)
    requires
        a.to_multiset() == b.to_multiset(),
        is_unordered(ask.function),
        gives(s, cols, a, false, ask, v),
    ensures
        gives(s, cols, b, false, ask, v),
{
    hide(held_in);
    hide(is_set);
    hide(outer);
    hide(spread_over);
    if by_time(ask.function) {
        lemma_time_bag(s, cols, a, b, ask.of, ask.function is Latest, v);
        return;
    }
    lemma_held_bag(s, cols, a, b, ask.of);
    let (x, y) = (held_in(s, cols, a, ask.of), held_in(s, cols, b, ask.of));
    if ask.function is Values {
        assert(is_set(x, v));
        lemma_set_bag(x, y, v);
    } else if ask.function is Least || ask.function is Greatest {
        lemma_outer_bag(x, y, ask.function is Greatest, v);
    } else if is_spread(ask.function) {
        lemma_numbers_bag(x, y);
        lemma_same_items(numbers_in(x, false), numbers_in(y, false));
        lemma_numbers_in(x);
        match ask.function {
            Function::Deviation(over) => lemma_same_spread(
                numbers_in(x, false),
                numbers_in(y, false),
                over,
            ),
            Function::Variance(over) => lemma_same_spread(
                numbers_in(x, false),
                numbers_in(y, false),
                over,
            ),
            _ => {},
        }
    } else if let Function::Percentile(p) = ask.function {
        lemma_percentile_bag(x, y, p, v);
    } else if ask.function is Range {
        lemma_numbers_bag(x, y);
        lemma_range_bag(numbers_in(x, false), numbers_in(y, false));
        assert(spread_over(numbers_in(x, false), v));
        assert(spread_over(numbers_in(y, false), v));
    } else if ask.function is Sum || ask.function is Mean {
        lemma_numbers_bag(x, y);
        lemma_same_items(numbers_in(x, false), numbers_in(y, false));
        lemma_numbers_in(x);
        lemma_same_total(numbers_in(x, false), numbers_in(y, false));
        lemma_sum_bag(numbers_in(x, false), numbers_in(y, false));
    }
}

} // verus!
