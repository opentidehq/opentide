//! Records whose names stand once: the order in which their values were put
//! in says nothing, so a constant is the same whatever the order of its keys.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::canonical::{by_name, ordered_items, ordered_json, ordered_members};
#[cfg(verus_keep_ghost)]
use crate::form::is_plain;
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::json::{entries, value_of};
#[cfg(verus_keep_ghost)]
use crate::ordered::lemma_by_name;
#[cfg(verus_keep_ghost)]
use crate::still::{lemma_plain_parts, lemma_sorted_has};
#[cfg(verus_keep_ghost)]
use crate::value::{in_order, over, texts, with};
use crate::value::{Order, Record, Text, Value};

verus! {

/// Two texts compare the same way the other way round, and are tied only when
/// they are one.
pub proof fn lemma_texts(a: Text, b: Text)
    ensures
        texts(a, b) is Tied <==> a == b,
        texts(a, b) is After <==> texts(b, a) is Before,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        lemma_texts(a.skip(1), b.skip(1));
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

/// What is before a text is before what that is before.
pub proof fn lemma_texts_go_on(a: Text, b: Text, c: Text)
    requires
        texts(a, b) is Before,
        texts(b, c) is Before,
    ensures
        texts(a, c) is Before,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_texts_go_on(a.skip(1), b.skip(1), c.skip(1));
    }
}

/// Whether no name stands twice.
pub open spec fn names_once(r: Record) -> bool {
    forall|i: int, k: int|
        0 <= i < k < r.len() ==> (#[trigger] r[i]).0 != (#[trigger] r[k]).0
}

/// Whether a record has a value under a name.
pub open spec fn has(r: Record, name: Text, v: Value) -> bool {
    exists|i: int| 0 <= i < r.len() && #[trigger] r[i] == (name, v)
}

/// What a record with one more last has.
proof fn lemma_has_push(r: Record, last: (Text, Value), name: Text, v: Value)
    ensures
        has(r.push(last), name, v) <==> has(r, name, v) || last == (name, v),
{
    let all = r.push(last);
    if has(r, name, v) {
        let i = choose|i: int| 0 <= i < r.len() && #[trigger] r[i] == (name, v);
        assert(all[i] == (name, v));
    }
    if last == (name, v) {
        assert(all[r.len() as int] == (name, v));
    }
    if has(all, name, v) {
        let i = choose|i: int| 0 <= i < all.len() && #[trigger] all[i] == (name, v);
        if i < r.len() {
            assert(r[i] == (name, v));
        }
    }
}

/// A record with one more value, whose name it had not: it has that, and what
/// it had.
proof fn lemma_with(r: Record, name: Text, v: Value)
    requires
        in_order(r),
        forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).0 != name,
    ensures
        in_order(with(r, name, v)),
        forall|n: Text, w: Value| #[trigger]
            has(with(r, name, v), n, w) <==> has(r, n, w) || (n == name && w == v),
    decreases r.len(),
{
    let out = with(r, name, v);
    if r.len() == 0 {
        assert forall|n: Text, w: Value| #[trigger] has(out, n, w) <==> has(r, n, w) || (n == name
            && w == v) by {
            assert(r.push((name, v)) =~= out);
            lemma_has_push(r, (name, v), n, w);
        }
    } else {
        let less = r.drop_last();
        let last = r.last();
        assert(r =~= less.push(last));
        assert(last == r[r.len() - 1]);
        lemma_texts(last.0, name);
        if texts(last.0, name) is Before {
            assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                (#[trigger] out[i]).0,
                (#[trigger] out[k]).0,
            ) is Before by {
                if k == r.len() && i < r.len() - 1 {
                    assert(texts(r[i].0, r[r.len() - 1].0) is Before);
                    lemma_texts_go_on(r[i].0, last.0, name);
                }
            }
            assert forall|n: Text, w: Value| #[trigger] has(out, n, w) <==> has(r, n, w) || (n
                == name && w == v) by {
                lemma_has_push(r, (name, v), n, w);
            }
        } else {
            assert(in_order(less));
            lemma_with(less, name, v);
            let before = with(less, name, v);
            assert(out == before.push(last));
            assert forall|i: int, k: int| 0 <= i < k < out.len() implies texts(
                (#[trigger] out[i]).0,
                (#[trigger] out[k]).0,
            ) is Before by {
                if k == before.len() {
                    let (n, w) = before[i];
                    assert(has(before, n, w));
                    if has(less, n, w) {
                        let q = choose|q: int| 0 <= q < less.len() && #[trigger] less[q] == (n, w);
                        assert(r[q] == less[q]);
                    }
                }
            }
            assert forall|n: Text, w: Value| #[trigger] has(out, n, w) <==> has(r, n, w) || (n
                == name && w == v) by {
                lemma_has_push(before, last, n, w);
                lemma_has_push(less, last, n, w);
            }
        }
    }
}

/// A record made of values whose names stand once has just those, in order.
proof fn lemma_over(of: Record)
    requires
        names_once(of),
    ensures
        in_order(over(Seq::empty(), of)),
        forall|n: Text, w: Value| #[trigger] has(over(Seq::empty(), of), n, w) <==> has(of, n, w),
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        let last = of.last();
        assert(of =~= less.push(last));
        lemma_over(less);
        let had = over(Seq::empty(), less);
        assert forall|i: int| 0 <= i < had.len() implies (#[trigger] had[i]).0 != last.0 by {
            assert(has(had, had[i].0, had[i].1));
            let q = choose|q: int| 0 <= q < less.len() && #[trigger] less[q] == had[i];
            assert(of[q] == less[q] && of[of.len() - 1] == last);
        }
        lemma_with(had, last.0, last.1);
        assert forall|n: Text, w: Value| #[trigger]
            has(over(Seq::empty(), of), n, w) <==> has(of, n, w) by {
            lemma_has_push(less, last, n, w);
        }
    }
}

/// Two records in order that have the same are one.
proof fn lemma_one_record(a: Record, b: Record)
    requires
        in_order(a),
        in_order(b),
        forall|n: Text, w: Value| #[trigger] has(a, n, w) <==> has(b, n, w),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(b[0] == (b[0].0, b[0].1));
            assert(has(b, b[0].0, b[0].1));
            assert(has(a, b[0].0, b[0].1));
        }
        assert(a =~= b);
    } else if b.len() == 0 {
        assert(has(a, a[0].0, a[0].1));
    } else {
        let (x, y) = (a.last(), b.last());
        let (p, q) = (a.drop_last(), b.drop_last());
        assert(a =~= p.push(x) && b =~= q.push(y));
        assert(a[a.len() - 1] == x && b[b.len() - 1] == y);
        assert(x == (x.0, x.1) && y == (y.0, y.1));
        assert(has(a, x.0, x.1) && has(b, y.0, y.1));
        assert(has(b, x.0, x.1) && has(a, y.0, y.1));
        let i = choose|i: int| 0 <= i < b.len() && #[trigger] b[i] == (x.0, x.1);
        let k = choose|k: int| 0 <= k < a.len() && #[trigger] a[k] == (y.0, y.1);
        lemma_texts(x.0, y.0);
        lemma_texts(y.0, x.0);
        if i < b.len() - 1 {
            assert(texts(b[i].0, b[b.len() - 1].0) is Before);
        }
        if k < a.len() - 1 {
            assert(texts(a[k].0, a[a.len() - 1].0) is Before);
        }
        assert(x == y);
        assert forall|n: Text, w: Value| #[trigger] has(p, n, w) <==> has(q, n, w) by {
            lemma_has_push(p, x, n, w);
            lemma_has_push(q, x, n, w);
            assert(has(a, n, w) <==> has(b, n, w));
            lemma_not_last(a, n, w);
            lemma_not_last(b, n, w);
        }
        lemma_one_record(p, q);
    }
}

/// What a record in order has last stands there alone.
proof fn lemma_not_last(r: Record, n: Text, w: Value)
    requires
        in_order(r),
        r.len() > 0,
    ensures
        has(r.drop_last(), n, w) ==> r.last() != (n, w),
{
    if has(r.drop_last(), n, w) {
        let i = choose|i: int|
            0 <= i < r.drop_last().len() && #[trigger] r.drop_last()[i] == (n, w);
        assert(r[i].0 == n);
        assert(texts(r[i].0, r[r.len() - 1].0) is Before);
        lemma_texts(r[i].0, r[r.len() - 1].0);
    }
}

/// A constant is what it was when the members of its objects are ordered.
pub proof fn lemma_same_value(j: Json)
    requires
        is_plain(j),
    ensures
        value_of(ordered_json(j)) == value_of(j),
    decreases j,
{
    lemma_plain_parts(j);
    match j {
        Json::List(of) => {
            let o = ordered_items(j);
            assert forall|i: int| 0 <= i < of.len() implies value_of(#[trigger] o[i]) == value_of(
                of[i],
            ) by {
                lemma_same_value(of[i]);
            }
            assert(value_of(ordered_json(j))->List_0 =~= value_of(j)->List_0);
        },
        Json::Object(of) => {
            let all = ordered_members(j);
            let sorted = by_name(all);
            assert forall|i: int| 0 <= i < of.len() implies value_of((#[trigger] all[i]).1)
                == value_of(of[i].1) by {
                lemma_same_value(of[i].1);
            }
            assert(entries(all) =~= entries(of));
            assert(crate::ordered::once(all));
            lemma_by_name(all);
            lemma_sorted_has(all);
            crate::ordered::lemma_in_order_once(sorted);
            let (a, b) = (entries(sorted), entries(all));
            assert forall|n: Text, w: Value| #[trigger] has(a, n, w) <==> has(b, n, w) by {
                lemma_entry(sorted, all, n, w);
                lemma_entry(all, sorted, n, w);
            }
            assert(names_once(a)) by {
                assert forall|i: int, k: int| 0 <= i < k < a.len() implies (#[trigger] a[i]).0 != (
                #[trigger] a[k]).0 by {
                    assert(sorted[i].0 != sorted[k].0);
                }
            }
            assert(names_once(b)) by {
                assert forall|i: int, k: int| 0 <= i < k < b.len() implies (#[trigger] b[i]).0 != (
                #[trigger] b[k]).0 by {
                    assert(all[i].0 != all[k].0);
                }
            }
            lemma_over(a);
            lemma_over(b);
            lemma_one_record(over(Seq::empty(), a), over(Seq::empty(), b));
        },
        _ => {},
    }
}

/// What the members of an object give is given by others that include them.
proof fn lemma_entry(of: Seq<(Text, Json)>, among: Seq<(Text, Json)>, n: Text, w: Value)
    requires
        forall|m: (Text, Json)| #[trigger] of.contains(m) ==> among.contains(m),
    ensures
        has(entries(of), n, w) ==> has(entries(among), n, w),
{
    if has(entries(of), n, w) {
        let i = choose|i: int| 0 <= i < entries(of).len() && #[trigger] entries(of)[i] == (n, w);
        assert(of.contains(of[i]));
        let k = choose|k: int| 0 <= k < among.len() && among[k] == of[i];
        assert(entries(among)[k] == (n, w));
    }
}

} // verus!
