//! The order of names in the canonical form: RFC 8785's, by the UTF-16 code
//! units of a name.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::canonical::{by_name, by_units, member, placed, utf16};
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::value::numbers;
use crate::value::{Order, Text};

verus! {

/// Two texts of units compare the same way the other way round, and are equal
/// only when they are one.
pub proof fn lemma_units(a: Seq<int>, b: Seq<int>)
    ensures
        by_units(a, b) is Tied <==> a == b,
        by_units(a, b) is After <==> by_units(b, a) is Before,
        by_units(a, b) is Before || by_units(a, b) is Tied || by_units(a, b) is After,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && a[0] == b[0] {
        lemma_units(a.skip(1), b.skip(1));
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    } else if a.len() == 0 && b.len() == 0 {
        assert(a =~= b);
    }
}

/// What is before a text is before what that is before.
pub proof fn lemma_units_go_on(a: Seq<int>, b: Seq<int>, c: Seq<int>)
    requires
        by_units(a, b) is Before,
        by_units(b, c) is Before,
    ensures
        by_units(a, c) is Before,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 && c.len() > 0 && a[0] == b[0] && b[0] == c[0] {
        lemma_units_go_on(a.skip(1), b.skip(1), c.skip(1));
    }
}

/// The units of one character.
pub open spec fn units(c: char) -> Seq<int> {
    let n = c as int;
    if n < 0x10000 {
        seq![n]
    } else {
        seq![0xd800 + (n - 0x10000) / 0x400, 0xdc00 + (n - 0x10000) % 0x400]
    }
}

/// The units of a text are those of its first character and those of the rest.
pub proof fn lemma_utf16(s: Text)
    ensures
        s.len() == 0 ==> utf16(s) == Seq::<int>::empty(),
        s.len() > 0 ==> utf16(s) == units(s[0]) + utf16(s.skip(1)),
{
    let f = |c: char|
        {
            let n = c as int;
            if n < 0x10000 {
                seq![n]
            } else {
                seq![0xd800 + (n - 0x10000) / 0x400, 0xdc00 + (n - 0x10000) % 0x400]
            }
        };
    let all = s.map_values(f);
    if s.len() > 0 {
        assert(all.drop_first() =~= s.skip(1).map_values(f));
        assert(all.first() == units(s[0]));
    }
}

/// Where a character stands in the order: those past 65535 come after the
/// first 55296 and before the others.
pub open spec fn rank(c: char) -> int {
    let n = c as int;
    if n < 0xd800 {
        n
    } else if n < 0x10000 {
        n + 0x110000
    } else {
        n
    }
}

/// Two texts compare by their first characters that differ.
pub proof fn lemma_by_rank(a: Text, b: Text)
    ensures
        a.len() == 0 || b.len() == 0 ==> by_units(utf16(a), utf16(b)) == numbers(
            a.len() as int,
            b.len() as int,
        ),
        a.len() > 0 && b.len() > 0 && a[0] == b[0] ==> by_units(utf16(a), utf16(b)) == by_units(
            utf16(a.skip(1)),
            utf16(b.skip(1)),
        ),
        a.len() > 0 && b.len() > 0 && a[0] != b[0] ==> by_units(utf16(a), utf16(b)) == numbers(
            rank(a[0]),
            rank(b[0]),
        ) && rank(a[0]) != rank(b[0]),
{
    lemma_utf16(a);
    lemma_utf16(b);
    if a.len() > 0 && b.len() > 0 {
        let (x, y) = (utf16(a.skip(1)), utf16(b.skip(1)));
        let (u, v) = (units(a[0]), units(b[0]));
        assert((u + x)[0] == u[0] && (v + y)[0] == v[0]);
        if a[0] == b[0] {
            lemma_same_start(u, x, y);
        } else if u[0] == v[0] {
            assert((u + x).skip(1) =~= seq![u[1]] + x);
            assert((v + y).skip(1) =~= seq![v[1]] + y);
            let (p, q) = (seq![u[1]] + x, seq![v[1]] + y);
            assert(p[0] == u[1] && q[0] == v[1]);
            assert(u[1] != v[1]);
            assert(by_units(p, q) == numbers(u[1], v[1]));
            assert(by_units(u + x, v + y) == by_units(p, q));
        }
    }
}

/// What two texts start with alike says nothing of their order.
proof fn lemma_same_start(u: Seq<int>, x: Seq<int>, y: Seq<int>)
    ensures
        by_units(u + x, u + y) == by_units(x, y),
    decreases u.len(),
{
    if u.len() == 0 {
        assert(u + x =~= x);
        assert(u + y =~= y);
    } else {
        assert((u + x).skip(1) =~= u.skip(1) + x);
        assert((u + y).skip(1) =~= u.skip(1) + y);
        lemma_same_start(u.skip(1), x, y);
    }
}

/// Texts with the same units are one.
pub proof fn lemma_one_text(a: Text, b: Text)
    ensures
        utf16(a) == utf16(b) ==> a == b,
    decreases a.len(),
{
    lemma_units(utf16(a), utf16(b));
    lemma_by_rank(a, b);
    if utf16(a) == utf16(b) {
        if a.len() > 0 && b.len() > 0 {
            lemma_units(utf16(a.skip(1)), utf16(b.skip(1)));
            lemma_one_text(a.skip(1), b.skip(1));
            assert(a =~= seq![a[0]] + a.skip(1));
            assert(b =~= seq![b[0]] + b.skip(1));
        } else {
            assert(a =~= b);
        }
    }
}

/// Whether each name stands before the next, and before all after it.
pub open spec fn in_order(of: Seq<(Text, Json)>) -> bool {
    forall|i: int, k: int|
        0 <= i < k < of.len() ==> by_units(
            utf16((#[trigger] of[i]).0),
            utf16((#[trigger] of[k]).0),
        ) is Before
}

/// Whether no name stands twice.
pub open spec fn once(of: Seq<(Text, Json)>) -> bool {
    forall|i: int, k: int| 0 <= i < k < of.len() ==> (#[trigger] of[i]).0 != (#[trigger] of[k]).0
}

/// One more in its place: the same members, and still in order.
pub proof fn lemma_placed(of: Seq<(Text, Json)>, one: (Text, Json))
    ensures
        placed(of, one).to_multiset() == of.to_multiset().insert(one),
        placed(of, one).len() == of.len() + 1,
        in_order(of) && (forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != one.0)
            ==> in_order(placed(of, one)),
    decreases of.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if of.len() > 0 && by_units(utf16(of.last().0), utf16(one.0)) is After {
        let less = of.drop_last();
        lemma_placed(less, one);
        assert(of =~= less.push(of.last()));
        assert(placed(of, one).to_multiset() =~= of.to_multiset().insert(one));
        if in_order(of) && (forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != one.0) {
            assert(in_order(less));
            let all = placed(of, one);
            assert forall|i: int, k: int| 0 <= i < k < all.len() implies by_units(
                utf16((#[trigger] all[i]).0),
                utf16((#[trigger] all[k]).0),
            ) is Before by {
                let before = placed(less, one);
                if k == all.len() - 1 {
                    assert(all[i] == before[i]);
                    assert(before.to_multiset().count(before[i]) > 0);
                    assert(less.to_multiset().insert(one).count(before[i]) > 0);
                    if before[i] == one {
                        lemma_units(utf16(of.last().0), utf16(one.0));
                    } else {
                        assert(less.to_multiset().count(before[i]) > 0);
                        let q = choose|q: int| 0 <= q < less.len() && less[q] == before[i];
                        assert(of[q] == before[i]);
                    }
                } else {
                    assert(all[i] == before[i] && all[k] == before[k]);
                }
            }
        }
    } else {
        if in_order(of) && (forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 != one.0) {
            let all = of.push(one);
            assert forall|i: int, k: int| 0 <= i < k < all.len() implies by_units(
                utf16((#[trigger] all[i]).0),
                utf16((#[trigger] all[k]).0),
            ) is Before by {
                if k == of.len() {
                    let last = of.last();
                    lemma_units(utf16(last.0), utf16(one.0));
                    lemma_one_text(last.0, one.0);
                    if i < of.len() - 1 {
                        assert(by_units(utf16(of[i].0), utf16(of[of.len() - 1].0)) is Before);
                        lemma_units_go_on(utf16(of[i].0), utf16(last.0), utf16(one.0));
                    }
                }
            }
        }
    }
}

/// Where one more has its place: after those that do not come after it.
pub proof fn lemma_place(of: Seq<(Text, Json)>, one: (Text, Json), i: int)
    requires
        0 <= i <= of.len(),
        forall|k: int|
            i <= k < of.len() ==> by_units(utf16((#[trigger] of[k]).0), utf16(one.0)) is After,
        i > 0 ==> !(by_units(utf16(of[i - 1].0), utf16(one.0)) is After),
    ensures
        placed(of, one) == of.insert(i, one),
    decreases of.len(),
{
    if i < of.len() {
        let less = of.drop_last();
        assert(of.last() == of[of.len() - 1]);
        lemma_place(less, one, i);
        assert(of.insert(i, one) =~= less.insert(i, one).push(of.last()));
    } else {
        assert(of.insert(i, one) =~= of.push(one));
    }
}

/// The members in the order of their names are the same members, in order
/// when no name stands twice.
pub proof fn lemma_by_name(of: Seq<(Text, Json)>)
    ensures
        by_name(of).to_multiset() == of.to_multiset(),
        by_name(of).len() == of.len(),
        once(of) ==> in_order(by_name(of)),
    decreases of.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    if of.len() > 0 {
        let less = of.drop_last();
        lemma_by_name(less);
        lemma_placed(by_name(less), of.last());
        assert(of =~= less.push(of.last()));
        if once(of) {
            assert(once(less));
            assert forall|i: int| 0 <= i < by_name(less).len() implies (#[trigger] by_name(
                less,
            )[i]).0 != of.last().0 by {
                lemma_has(less, i);
                let q = choose|q: int| 0 <= q < less.len() && less[q] == by_name(less)[i];
                assert(of[q] == less[q]);
            }
        }
    }
}

/// Each of them is one of the members.
pub proof fn lemma_has(of: Seq<(Text, Json)>, i: int)
    requires
        by_name(of).to_multiset() == of.to_multiset(),
        0 <= i < by_name(of).len(),
    ensures
        exists|q: int| 0 <= q < of.len() && of[q] == by_name(of)[i],
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert(by_name(of).to_multiset().count(by_name(of)[i]) > 0);
    assert(of.to_multiset().count(by_name(of)[i]) > 0);
    assert(of.contains(by_name(of)[i]));
}

/// Members in order stay as they are.
pub proof fn lemma_still(of: Seq<(Text, Json)>)
    requires
        in_order(of),
    ensures
        by_name(of) == of,
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_still(less);
        if less.len() > 0 {
            assert(by_units(utf16(of[of.len() - 2].0), utf16(of[of.len() - 1].0)) is Before);
        }
        assert(of =~= less.push(of.last()));
    }
}

/// Members in order have no name twice.
pub proof fn lemma_in_order_once(of: Seq<(Text, Json)>)
    requires
        in_order(of),
    ensures
        once(of),
{
    assert forall|i: int, k: int| 0 <= i < k < of.len() implies (#[trigger] of[i]).0 != (
    #[trigger] of[k]).0 by {
        lemma_units(utf16(of[i].0), utf16(of[k].0));
    }
}

/// The member with a name, where no name stands twice.
pub proof fn lemma_member(of: Seq<(Text, Json)>, name: Text)
    ensures
        once(of) ==> forall|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name ==> member(of, name) == Some(of[i].1),
        member(of, name) matches Some(v) ==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name && of[i].1 == v,
        member(of, name) is None ==> forall|i: int|
            0 <= i < of.len() ==> (#[trigger] of[i]).0 != name,
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        lemma_member(less, name);
        assert(once(of) ==> once(less));
        if member(less, name) is Some && of.last().0 != name {
            let i = choose|i: int|
                0 <= i < less.len() && (#[trigger] less[i]).0 == name && less[i].1 == member(
                    less,
                    name,
                )->0;
            assert(of[i] == less[i]);
        }
        assert forall|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name && once(of) implies member(of, name)
            == Some(of[i].1) by {
            if i < less.len() {
                assert(less[i] == of[i]);
            }
        }
        if member(of, name) is None {
            assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]).0 != name by {
                if i < less.len() {
                    assert(less[i] == of[i]);
                }
            }
        }
        assert(of[of.len() - 1] == of.last());
    }
}

} // verus!
