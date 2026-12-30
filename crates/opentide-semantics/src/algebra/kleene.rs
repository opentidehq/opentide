//! Kleene's tables as an algebra: what `all`, `any`, `not` and `settle`
//! (`crate::truth`) give of two parts, of one, of none, of a part more, of two
//! lists joined, of a list of lists, of the same parts in another order, under
//! a `not`, and with a part that settles or decides them.
//!
//! Every proof of a translation ends in a truth value, and each one has so far
//! proved these facts again for its own predicate. A proof cites them here by
//! path (`kleene::lemma_push(..)`), never by glob import: a lane's own
//! `lemma_one` or `lemma_joined` would clash.
//!
//! | Fact | Lemma |
//! | --- | --- |
//! | `all` / `any` of two are the tables | `lemma_two` |
//! | `all` of none is true, `any` of none is false | `lemma_none` |
//! | `all` / `any` of one part is that part | `lemma_one` |
//! | a part more, two lists joined | `lemma_push`, `lemma_concat` |
//! | when each is true, when each is false | `lemma_when` |
//! | `not` twice, `settle` twice | `lemma_twice` |
//! | De Morgan over a list | `lemma_de_morgan` |
//! | commuted, regrouped, a unit, absorption, distribution, De Morgan of two | `lemma_and_or` |
//! | the same parts in another order | `lemma_permuted` |
//! | a list of lists | `lemma_flatten` |
//! | a part that changes nothing | `lemma_without` |
//! | each part settled, or the whole | `lemma_settled_parts` |
//! | each part decided, or the whole | `lemma_decided` |
//! | the `Option<bool>` copy of the tables (`None` for unknown) | `answer`, `of_answer`, `lemma_answer` |
//!
//! Specifications and lemmas only, over `crate::truth`'s own functions: nothing
//! here names a language or a lowering, so that the e-graph of RFC 0040 can cite
//! the same lemmas.

use vstd::prelude::*;

use crate::truth::Truth;
#[cfg(verus_keep_ghost)]
use crate::truth::{all, any, not, settle};

verus! {

/// `all` of two.
pub open spec fn and(a: Truth, b: Truth) -> Truth {
    all(seq![a, b])
}

/// `any` of two.
pub open spec fn or(a: Truth, b: Truth) -> Truth {
    any(seq![a, b])
}

/// `and` as a table.
pub open spec fn and_table(a: Truth, b: Truth) -> Truth {
    if a is False || b is False {
        Truth::False
    } else if a is Unknown || b is Unknown {
        Truth::Unknown
    } else {
        Truth::True
    }
}

/// `or` as a table.
pub open spec fn or_table(a: Truth, b: Truth) -> Truth {
    if a is True || b is True {
        Truth::True
    } else if a is Unknown || b is Unknown {
        Truth::Unknown
    } else {
        Truth::False
    }
}

/// What a test answers in place of an undecided value: `missing`'s rule.
pub open spec fn decided(m: Truth, t: Truth) -> Truth {
    if t is Unknown {
        m
    } else {
        t
    }
}

/// Two parts, read as the tables.
pub proof fn lemma_two(a: Truth, b: Truth)
    ensures
        and(a, b) == and_table(a, b),
        or(a, b) == or_table(a, b),
{
    let s = seq![a, b];
    assert(s[0] == a && s[1] == b);
    assert forall|x: Truth| s.contains(x) <==> (x == a || x == b) by {
        if s.contains(x) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(i == 0 || i == 1);
        }
    }
}

/// `all` of none is true, `any` of none is false.
pub proof fn lemma_none()
    ensures
        all(Seq::<Truth>::empty()) == Truth::True,
        any(Seq::<Truth>::empty()) == Truth::False,
{
}

/// Of one part, each is that part.
pub proof fn lemma_one(t: Truth)
    ensures
        all(seq![t]) == t,
        any(seq![t]) == t,
{
    assert(seq![t][0] == t);
    assert(seq![t].contains(t));
}

/// A part more is `and` / `or` with it.
pub proof fn lemma_push(of: Seq<Truth>, t: Truth)
    ensures
        all(of.push(t)) == and(all(of), t),
        any(of.push(t)) == or(any(of), t),
{
    assert forall|v: Truth| #[trigger] of.push(t).contains(v) == (of.contains(v) || v == t) by {
        if of.push(t).contains(v) {
            let i = choose|i: int| 0 <= i < of.push(t).len() && of.push(t)[i] == v;
            if i < of.len() {
                assert(of[i] == v);
            }
        }
        if of.contains(v) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
            assert(of.push(t)[i] == v);
        }
        if v == t {
            assert(of.push(t)[of.len() as int] == v);
        }
    }
    assert(seq![all(of), t].contains(all(of)));
    assert(seq![all(of), t][1] == t);
    assert(seq![any(of), t].contains(any(of)));
    assert(seq![any(of), t][1] == t);
}

/// Two lists joined are `and` / `or` of the two.
pub proof fn lemma_concat(a: Seq<Truth>, b: Seq<Truth>)
    ensures
        all(a + b) == and(all(a), all(b)),
        any(a + b) == or(any(a), any(b)),
{
    assert forall|v: Truth| #[trigger] (a + b).contains(v) == (a.contains(v) || b.contains(v)) by {
        if (a + b).contains(v) {
            let i = choose|i: int| 0 <= i < (a + b).len() && (a + b)[i] == v;
            if i < a.len() {
                assert(a[i] == v);
            } else {
                assert(b[i - a.len()] == v);
            }
        }
        if a.contains(v) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == v;
            assert((a + b)[i] == v);
        }
        if b.contains(v) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == v;
            assert((a + b)[a.len() + i] == v);
        }
    }
    assert(seq![all(a), all(b)].contains(all(a)));
    assert(seq![all(a), all(b)][1] == all(b));
    assert(seq![any(a), any(b)].contains(any(a)));
    assert(seq![any(a), any(b)][1] == any(b));
}

/// When each is true or false, and only then.
pub proof fn lemma_when(of: Seq<Truth>)
    ensures
        all(of) is True <==> forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is True,
        all(of) is False <==> exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is False,
        any(of) is True <==> exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True,
        any(of) is False <==> forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is False,
{
    if forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is True {
        assert(!of.contains(Truth::False) && !of.contains(Truth::Unknown));
    }
    if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is False {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is False;
        assert(of.contains(of[i]));
    }
    if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True;
        assert(of.contains(of[i]));
    }
    if forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is False {
        assert(!of.contains(Truth::True) && !of.contains(Truth::Unknown));
    }
}

/// `not` twice is nothing, and `settle` twice is `settle`.
pub proof fn lemma_twice(t: Truth)
    ensures
        not(not(t)) == t,
        settle(settle(t)) == settle(t),
        settle(not(settle(t))) == not(settle(t)),
{
}

/// De Morgan, of a list.
pub proof fn lemma_de_morgan(of: Seq<Truth>)
    ensures
        not(all(of)) == any(of.map_values(|t: Truth| not(t))),
        not(any(of)) == all(of.map_values(|t: Truth| not(t))),
{
    let turned = of.map_values(|t: Truth| not(t));
    assert forall|v: Truth| of.contains(v) == turned.contains(#[trigger] not(v)) by {
        if of.contains(v) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
            assert(turned[i] == not(v));
        }
        if turned.contains(not(v)) {
            let i = choose|i: int| 0 <= i < turned.len() && turned[i] == not(v);
            assert(not(of[i]) == not(v));
        }
    }
    assert(turned.contains(not(Truth::True)) == of.contains(Truth::True));
    assert(turned.contains(not(Truth::False)) == of.contains(Truth::False));
    assert(turned.contains(not(Truth::Unknown)) == of.contains(Truth::Unknown));
}

/// The binary tables: commuted, regrouped, said twice, a unit, a part that
/// decides, absorption, distribution and De Morgan.
pub proof fn lemma_and_or(a: Truth, b: Truth, c: Truth)
    ensures
        and(a, b) == and(b, a),
        or(a, b) == or(b, a),
        and(and(a, b), c) == and(a, and(b, c)),
        or(or(a, b), c) == or(a, or(b, c)),
        and(a, a) == a,
        or(a, a) == a,
        and(Truth::True, a) == a,
        or(Truth::False, a) == a,
        and(Truth::False, a) == Truth::False,
        or(Truth::True, a) == Truth::True,
        and(a, or(a, b)) == a,
        or(a, and(a, b)) == a,
        and(a, or(b, c)) == or(and(a, b), and(a, c)),
        or(a, and(b, c)) == and(or(a, b), or(a, c)),
        not(and(a, b)) == or(not(a), not(b)),
        not(or(a, b)) == and(not(a), not(b)),
        and(a, b) is True <==> a is True && b is True,
        or(a, b) is True <==> a is True || b is True,
{
    assert(seq![a, b].contains(a) && seq![a, b][1] == b);
    assert(seq![b, a].contains(b) && seq![b, a][1] == a);
    assert(seq![a, a].contains(a));
    // The rest is the finite tables, read by the solver case by case.
    lemma_cases(a, b, c);
}

/// The 27 cases of three truth values.
proof fn lemma_cases(a: Truth, b: Truth, c: Truth)
    ensures
        and(and(a, b), c) == and(a, and(b, c)),
        or(or(a, b), c) == or(a, or(b, c)),
        and(Truth::True, a) == a,
        or(Truth::False, a) == a,
        and(Truth::False, a) == Truth::False,
        or(Truth::True, a) == Truth::True,
        and(a, or(a, b)) == a,
        or(a, and(a, b)) == a,
        and(a, or(b, c)) == or(and(a, b), and(a, c)),
        or(a, and(b, c)) == and(or(a, b), or(a, c)),
        not(and(a, b)) == or(not(a), not(b)),
        not(or(a, b)) == and(not(a), not(b)),
        and(a, b) is True <==> a is True && b is True,
        or(a, b) is True <==> a is True || b is True,
{
    assert forall|x: Truth, y: Truth| #[trigger]
        and(x, y) == and_table(x, y) && or(x, y) == or_table(x, y) by {
        lemma_two(x, y);
    }
}

/// The same parts in another order give the same.
pub proof fn lemma_permuted(a: Seq<Truth>, b: Seq<Truth>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        all(a) == all(b),
        any(a) == any(b),
{
    a.to_multiset_ensures();
    b.to_multiset_ensures();
    assert forall|v: Truth| a.contains(v) == b.contains(v) by {
        assert(a.contains(v) <==> a.to_multiset().count(v) > 0);
        assert(b.contains(v) <==> b.to_multiset().count(v) > 0);
    }
    crate::truth::lemma_only_which(a, b);
}

/// A list of lists is the list of what each gives.
pub proof fn lemma_flatten(of: Seq<Seq<Truth>>)
    ensures
        all(of.flatten()) == all(of.map_values(|s: Seq<Truth>| all(s))),
        any(of.flatten()) == any(of.map_values(|s: Seq<Truth>| any(s))),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.map_values(|s: Seq<Truth>| all(s)) =~= Seq::<Truth>::empty());
        assert(of.map_values(|s: Seq<Truth>| any(s)) =~= Seq::<Truth>::empty());
    } else {
        let (head, rest) = (of[0], of.drop_first());
        lemma_flatten(rest);
        assert(of.flatten() == head + rest.flatten());
        lemma_concat(head, rest.flatten());
        let alls = of.map_values(|s: Seq<Truth>| all(s));
        let anys = of.map_values(|s: Seq<Truth>| any(s));
        assert(alls =~= seq![all(head)] + rest.map_values(|s: Seq<Truth>| all(s)));
        assert(anys =~= seq![any(head)] + rest.map_values(|s: Seq<Truth>| any(s)));
        lemma_concat(seq![all(head)], rest.map_values(|s: Seq<Truth>| all(s)));
        lemma_concat(seq![any(head)], rest.map_values(|s: Seq<Truth>| any(s)));
        lemma_one(all(head));
        lemma_one(any(head));
    }
}

/// A part that is not true. Named, since two closures are never equal
/// (#5237, "Rules and traps").
pub open spec fn not_true() -> spec_fn(Truth) -> bool {
    |t: Truth| !(t is True)
}

/// A part that is not false. Named, as `not_true` is.
pub open spec fn not_false() -> spec_fn(Truth) -> bool {
    |t: Truth| !(t is False)
}

/// A part that is true changes no `all`, one that is false no `any`.
pub proof fn lemma_without(of: Seq<Truth>)
    ensures
        all(of.filter(not_true())) == all(of),
        any(of.filter(not_false())) == any(of),
{
    broadcast use vstd::seq_lib::group_filter_ensures;

    let a = of.filter(not_true());
    let b = of.filter(not_false());
    assert forall|v: Truth| a.contains(v) == (of.contains(v) && !(v is True)) by {
        if a.contains(v) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == v;
            assert(not_true()(a[i]));
            of.lemma_filter_contains_rev(not_true(), v);
        }
        if of.contains(v) && !(v is True) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
            assert(not_true()(of[i]));
        }
    }
    assert forall|v: Truth| b.contains(v) == (of.contains(v) && !(v is False)) by {
        if b.contains(v) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == v;
            assert(not_false()(b[i]));
            of.lemma_filter_contains_rev(not_false(), v);
        }
        if of.contains(v) && !(v is False) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
            assert(not_false()(of[i]));
        }
    }
}

/// Each part settled, or the whole: the same.
pub proof fn lemma_settled_parts(of: Seq<Truth>)
    ensures
        all(of.map_values(|t: Truth| settle(t))) == settle(all(of)),
        any(of.map_values(|t: Truth| settle(t))) == settle(any(of)),
{
    let s = of.map_values(|t: Truth| settle(t));
    lemma_when(of);
    lemma_when(s);
    if of.contains(Truth::Unknown) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == Truth::Unknown;
        assert(s[i] is False);
    }
    if s.contains(Truth::Unknown) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == Truth::Unknown;
        assert(settle(of[i]) == Truth::Unknown);
    }
    if all(of) is False {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is False;
        assert(s[i] is False);
    }
    if any(of) is True {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True;
        assert(s[i] is True);
    }
    if all(s) is False {
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]) is False;
        assert(!(of[i] is True));
    }
    if any(s) is True {
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]) is True;
        assert(of[i] is True);
    }
}

/// An undecided whole answers as each undecided part would: `m` for every
/// `m`, so that a test of n values is `any` of n one-value tests with no case
/// per `missing`.
pub proof fn lemma_decided(m: Truth, of: Seq<Truth>)
    ensures
        decided(m, any(of)) == any(of.map_values(|t: Truth| decided(m, t))),
        decided(m, all(of)) == all(of.map_values(|t: Truth| decided(m, t))),
{
    let s = of.map_values(|t: Truth| decided(m, t));
    lemma_when(of);
    lemma_when(s);
    if of.contains(Truth::Unknown) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == Truth::Unknown;
        assert(s[i] == m);
        assert(s.contains(m));
    }
    if s.contains(Truth::Unknown) {
        let i = choose|i: int| 0 <= i < s.len() && s[i] == Truth::Unknown;
        assert(of[i] is Unknown && m is Unknown);
        assert(of.contains(of[i]));
    }
    if all(of) is False {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is False;
        assert(s[i] is False);
    }
    if any(of) is True {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True;
        assert(s[i] is True);
    }
    if all(s) is False {
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]) is False;
        assert(of[i] is False || (of[i] is Unknown && m is False));
        assert(of.contains(of[i]));
    }
    if any(s) is True {
        let i = choose|i: int| 0 <= i < s.len() && (#[trigger] s[i]) is True;
        assert(of[i] is True || (of[i] is Unknown && m is True));
        assert(of.contains(of[i]));
    }
}

/// Kleene's tables written with `None` for unknown, as EQL's `and_answer` and
/// YARA-L's `holds_of_none` write them.
pub open spec fn answer(t: Truth) -> Option<bool> {
    match t {
        Truth::True => Some(true),
        Truth::False => Some(false),
        Truth::Unknown => None,
    }
}

/// The truth value of an answer.
pub open spec fn of_answer(a: Option<bool>) -> Truth {
    match a {
        Some(true) => Truth::True,
        Some(false) => Truth::False,
        None => Truth::Unknown,
    }
}

/// The two read each other back.
pub proof fn lemma_answer(t: Truth, a: Option<bool>)
    ensures
        of_answer(answer(t)) == t,
        answer(of_answer(a)) == a,
{
}

} // verus!
