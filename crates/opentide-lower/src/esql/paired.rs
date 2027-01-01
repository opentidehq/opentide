//! `AND` and `OR` beside a boolean column that holds a list. Elasticsearch works an `AND` or
//! an `OR` out two sides at a time, from the left as the query writes them, and gives null
//! where a side holds a list, whatever the other is ([`meaning::folded`]): `b OR n == 1` is null
//! of `b` = `[true, false]` and `n` = 1, and `b OR n == 1 OR s == "x"` is `true` where `s` is
//! `"x"`.
//!
//! The module has the one `any` or `all` that the query writes, with each side in its place. A
//! list says nothing, so beside it the `OR` is null unless another side is `true`. A side
//! before the list, or right after one that the chain starts with, must not make it that
//! ([`hidden`]): it is written `all` of itself and that there is no list. An `AND` is the same
//! with `any`.

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use opentide_esql::reading::Expr;

use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, both_of, folded, folded_to, held_lists};
use super::once::{bound, held};
#[cfg(verus_keep_ghost)]
use super::once::{held_as, holding, lemma_held, premises};
#[cfg(verus_keep_ghost)]
use super::ordered_proof::is_a;
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_element_is;
use super::value::Val;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each_says, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    as_known, comes_to, lemma_all_only, lemma_any_only, lemma_dressed_may, lemma_not_only,
    lemma_settle_exact, lemma_truth_comes, may_be, only,
};
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, tells, worth};
use crate::words::Truth;

verus! {

/// What an `AND` or an `OR` says of what its sides say.
pub(super) open spec fn join(and: bool, ts: Seq<Said>) -> Said {
    if and {
        all(ts)
    } else {
        any(ts)
    }
}

/// Whether the side at `i` stands with a list on its one side or the other before the rest is
/// looked at: a list comes after it, or the chain starts with one and it is the next.
pub(super) open spec fn hidden(lists: Seq<bool>, gone: Seq<bool>, i: int, n: nat) -> bool {
    exists|j: int| #[trigger] hides(lists, gone, j, i, n)
}

/// Whether it is the side at `j`.
pub(super) open spec fn hides(lists: Seq<bool>, gone: Seq<bool>, j: int, i: int, n: nat) -> bool {
    0 <= j < n && !gone[j] && lists[j] && (j > i || (j < i && !lists[i] && alone(gone, j, i)))
}

/// Whether the side at `j` is the one before that at `i` that the engine does not drop.
pub(super) open spec fn alone(gone: Seq<bool>, j: int, i: int) -> bool {
    forall|m: int| 0 <= m < i && m != j ==> #[trigger] gone[m]
}

/// What the first `n` sides say where a hidden one says what gives the others back.
pub(super) open spec fn masked(
    and: bool,
    ts: Seq<Said>,
    lists: Seq<bool>,
    gone: Seq<bool>,
    n: nat,
) -> Seq<Said> {
    Seq::new(
        n,
        |i: int|
            if !gone[i] && hidden(lists, gone, i, n) {
                meaning::said(and)
            } else {
                ts[i]
            },
    )
}

/// What a list with one more has, and a list of two.
proof fn lemma_has(before: Seq<Said>, last: Said, first: Said, two: Seq<Said>)
    requires
        two == seq![first, last],
    ensures
        forall|t: Said| #[trigger]
            before.push(last).contains(t) <==> before.contains(t) || t == last,
        forall|t: Said| #[trigger] two.contains(t) <==> t == first || t == last,
{
    let now = before.push(last);
    assert(two[0] == first && two[1] == last);
    assert forall|t: Said| #[trigger] now.contains(t) <==> before.contains(t) || t == last by {
        if before.contains(t) {
            let i = choose|i: int| 0 <= i < before.len() && before[i] == t;
            assert(now[i] == t);
        }
        assert(now[before.len() as int] == last);
        if now.contains(t) && t != last {
            let i = choose|i: int| 0 <= i < now.len() && now[i] == t;
            assert(before[i] == t);
        }
    }
}

/// One more part of an `AND` is the `AND` of the two.
proof fn lemma_all_push(before: Seq<Said>, last: Said, two: Seq<Said>)
    requires
        two == seq![all(before), last],
    ensures
        all(two) == all(before.push(last)),
{
    lemma_has(before, last, all(before), two);
}

/// The same of an `OR`.
proof fn lemma_any_push(before: Seq<Said>, last: Said, two: Seq<Said>)
    requires
        two == seq![any(before), last],
    ensures
        any(two) == any(before.push(last)),
{
    lemma_has(before, last, any(before), two);
}

/// What two sides say.
proof fn lemma_two(and: bool, a: Said, b: Said)
    ensures
        both_of(and, a, b) == if and {
            if a is False || b is False {
                Said::False
            } else if a is Unknown || b is Unknown {
                Said::Unknown
            } else {
                Said::True
            }
        } else {
            if a is True || b is True {
                Said::True
            } else if a is Unknown || b is Unknown {
                Said::Unknown
            } else {
                Said::False
            }
        },
{
    let two = seq![a, b];
    assert(two[0] == a && two[1] == b);
    assert(forall|t: Said| #[trigger] two.contains(t) ==> t == a || t == b);
    assert(two.contains(a) && two.contains(b));
}

/// A side more beside those before it.
proof fn lemma_join_push(and: bool, before: Seq<Said>, last: Said)
    ensures
        join(and, before.push(last)) == both_of(and, join(and, before), last),
{
    let two = seq![join(and, before), last];
    if and {
        lemma_all_push(before, last, two);
    } else {
        lemma_any_push(before, last, two);
    }
}

/// Where each says what gives the others back, they say that.
proof fn lemma_join_units(and: bool, ts: Seq<Said>)
    requires
        forall|i: int| 0 <= i < ts.len() ==> #[trigger] ts[i] == meaning::said(and),
    ensures
        join(and, ts) == meaning::said(and),
{
}

/// What the engine works out from the left ([`meaning::folded`]) is the `AND` or `OR` of the
/// sides where those that a list hides say nothing.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_masked(
    and: bool,
    ts: Seq<Said>,
    lists: Seq<bool>,
    gone: Seq<bool>,
    n: nat,
)
    requires
        n <= ts.len(),
        n <= lists.len(),
        n <= gone.len(),
        forall|i: int| 0 <= i < n && #[trigger] gone[i] ==> ts[i] == meaning::said(and),
        forall|i: int| 0 <= i < n && !gone[i] && #[trigger] lists[i] ==> ts[i] is Unknown,
    ensures
        join(and, masked(and, ts, lists, gone, n)) == folded(and, ts, lists, gone, n),
        match folded_to(and, ts, lists, gone, n) {
            None => forall|i: int| 0 <= i < n ==> #[trigger] gone[i],
            Some((t, list)) => {
                &&& list ==> t is Unknown
                &&& list == exists|j: int|
                    0 <= j < n && !gone[j] && #[trigger] lists[j] && alone(gone, j, n as int)
                &&& exists|j: int| 0 <= j < n && !#[trigger] gone[j]
            },
        },
    decreases n,
{
    hide(all);
    hide(any);
    let now = masked(and, ts, lists, gone, n);
    if n == 0 {
        lemma_join_units(and, now);
        return;
    }
    let k = n - 1;
    let m = k as nat;
    lemma_masked(and, ts, lists, gone, m);
    let before = masked(and, ts, lists, gone, m);
    let had = folded_to(and, ts, lists, gone, m);
    assert(now =~= now.take(k).push(now[k]));
    lemma_join_push(and, now.take(k), now[k]);
    lemma_two(and, join(and, now.take(k)), now[k]);
    let out = folded_to(and, ts, lists, gone, n);
    if !gone[k] && lists[k] {
        assert forall|i: int| 0 <= i < k implies #[trigger] now.take(k)[i] == meaning::said(
            and,
        ) by {
            if !gone[i] {
                assert(hides(lists, gone, k, i, n));
            }
        }
        lemma_join_units(and, now.take(k));
        assert(!hidden(lists, gone, k, n));
        if had is None {
            assert(alone(gone, k, n as int));
            assert(lists[k]);
        }
    } else {
        assert forall|i: int| 0 <= i < k implies #[trigger] now.take(k)[i] == before[i] by {
            assert forall|j: int|
                hides(lists, gone, j, i, n) == #[trigger] hides(lists, gone, j, i, m) by {}
            if hidden(lists, gone, i, n) {
                let j = choose|j: int| #[trigger] hides(lists, gone, j, i, n);
                assert(hides(lists, gone, j, i, m));
            }
            if hidden(lists, gone, i, m) {
                let j = choose|j: int| #[trigger] hides(lists, gone, j, i, m);
                assert(hides(lists, gone, j, i, n));
            }
        }
        assert(now.take(k) =~= before);
        if !gone[k] {
            assert(hidden(lists, gone, k, n) == (had matches Some((_, true)))) by {
                if hidden(lists, gone, k, n) {
                    let j = choose|j: int| #[trigger] hides(lists, gone, j, k, n);
                    assert(lists[j] && alone(gone, j, k));
                }
                if had matches Some((_, true)) {
                    let j = choose|j: int|
                        0 <= j < k && !gone[j] && #[trigger] lists[j] && alone(gone, j, k);
                    assert(hides(lists, gone, j, k, n));
                }
            }
        }
    }
    lemma_last_alone(lists, gone, k);
}

/// Whether one list alone is left of the first `k + 1` sides.
proof fn lemma_last_alone(lists: Seq<bool>, gone: Seq<bool>, k: int)
    requires
        0 <= k < gone.len(),
        k < lists.len(),
    ensures
        (exists|j: int| 0 <= j < k + 1 && !gone[j] && #[trigger] lists[j] && alone(gone, j, k + 1))
            == if gone[k] {
            exists|j: int| 0 <= j < k && !gone[j] && #[trigger] lists[j] && alone(gone, j, k)
        } else {
            lists[k] && forall|i: int| 0 <= i < k ==> #[trigger] gone[i]
        },
{
    if exists|j: int| 0 <= j < k + 1 && !gone[j] && #[trigger] lists[j] && alone(gone, j, k + 1) {
        let j = choose|j: int|
            0 <= j < k + 1 && !gone[j] && #[trigger] lists[j] && alone(gone, j, k + 1);
        assert(alone(gone, j, k));
        if !gone[k] {
            assert(j == k) by {
                if j != k {
                    assert(gone[k]);
                }
            }
        }
    }
    if gone[k] && exists|j: int|
        0 <= j < k && !gone[j] && #[trigger] lists[j] && alone(gone, j, k) {
        let j = choose|j: int| 0 <= j < k && !gone[j] && #[trigger] lists[j] && alone(gone, j, k);
        assert(alone(gone, j, k + 1));
        assert(lists[j]);
    }
    if !gone[k] && lists[k] && forall|i: int| 0 <= i < k ==> #[trigger] gone[i] {
        assert(alone(gone, k, k + 1));
    }
}

/// Where no side holds a list the chain is as it is written.
pub(super) proof fn lemma_no_lists(
    and: bool,
    ts: Seq<Said>,
    lists: Seq<bool>,
    gone: Seq<bool>,
    n: nat,
)
    requires
        n == ts.len(),
        n <= lists.len(),
        n <= gone.len(),
        forall|i: int| 0 <= i < n ==> !#[trigger] lists[i],
        forall|i: int| 0 <= i < n && #[trigger] gone[i] ==> ts[i] == meaning::said(and),
    ensures
        folded(and, ts, lists, gone, n) == join(and, ts),
{
    lemma_masked(and, ts, lists, gone, n);
    assert forall|i: int| 0 <= i < n implies !hidden(lists, gone, i, n) by {
        if hidden(lists, gone, i, n) {
            let j = choose|j: int| #[trigger] hides(lists, gone, j, i, n);
            assert(!lists[j]);
        }
    }
    assert(masked(and, ts, lists, gone, n) =~= ts);
}

/// What is known of some sides: what each says, and of one that is not gone its value, which
/// is a list only where `parts` has its term.
pub(super) open spec fn parts_known(
    w: World,
    at: Scope,
    read: Seq<Predicate>,
    parts: Seq<Option<Val>>,
    gone: Seq<bool>,
    ts: Seq<Said>,
    vs: Seq<Value>,
    and: bool,
) -> bool {
    &&& ts.len() == read.len()
    &&& vs.len() == read.len()
    &&& forall|i: int| 0 <= i < read.len() ==> stays_truth(w, #[trigger] read[i], at, ts[i])
    &&& forall|i: int| 0 <= i < parts.len() && #[trigger] gone[i] ==> ts[i] == meaning::said(and)
    &&& forall|i: int|
        0 <= i < parts.len() && !gone[i] ==> match #[trigger] parts[i] {
            Some(of) => plainly(of.term.formal()) && stays_worth(w, of.term, at, vs[i])
                && meaning::as_truth(vs[i]) == ts[i] && (vs[i] is List ==> ts[i] is Unknown),
            None => !(vs[i] is List),
        }
}

/// Which sides have their value held: each that is not gone and may be a list, in their order.
spec fn picks(parts: Seq<Option<Val>>, gone: Seq<bool>, from: Seq<usize>, n: int) -> bool {
    &&& forall|c: int|
        0 <= c < from.len() ==> (#[trigger] from[c]) < n && !gone[from[c] as int]
            && parts[from[c] as int] is Some
    &&& forall|c: int, d: int|
        0 <= c < d < from.len() ==> (#[trigger] from[c]) < (#[trigger] from[d])
    &&& forall|i: int|
        0 <= i < n && !gone[i] && (#[trigger] parts[i]) is Some ==> exists|c: int|
            0 <= c < from.len() && #[trigger] from[c] == i
}

/// The first two sides that are not gone among the first `i` of `n`, `n` where there is none.
spec fn leads(gone: Seq<bool>, first: int, second: int, i: int, n: int) -> bool {
    &&& first == n || 0 <= first < i && !gone[first]
    &&& second == n || first < second < i && !gone[second]
    &&& first == n ==> second == n
    &&& forall|m: int|
        0 <= m < i && m != first && m < (if first == n || second == n {
            i
        } else {
            second
        }) ==> #[trigger] gone[m]
}

/// What is known where the names hold the values: what each side says, and each value.
spec fn ready(
    w: World,
    here: Scope,
    read: Seq<Predicate>,
    now: Seq<Val>,
    from: Seq<usize>,
    ts: Seq<Said>,
    vs: Seq<Value>,
) -> bool {
    &&& ts.len() == read.len()
    &&& vs.len() == read.len()
    &&& from.len() == now.len()
    &&& forall|c: int| 0 <= c < from.len() ==> (#[trigger] from[c]) < read.len()
    &&& forall|i: int| 0 <= i < read.len() ==> may_be(w, #[trigger] read[i], here, only(ts[i]))
    &&& forall|c: int|
        0 <= c < now.len() ==> worth(w, (#[trigger] now[c]).term, here, vs[from[c] as int])
            && meaning::as_truth(vs[from[c] as int]) == ts[from[c] as int]
}

/// Whether the lowering tests the value at `j` beside the side at `i`.
spec fn covers(j: int, i: int, first: int, second: int) -> bool {
    j > i || (j == first && i == second)
}

/// What the tests beside the side at `i` say of the first `c` values held: of an `OR` that
/// none hides it, of an `AND` that one does.
spec fn test_truths(
    and: bool,
    from: Seq<usize>,
    lists: Seq<bool>,
    i: int,
    first: int,
    second: int,
    c: nat,
) -> Seq<Said>
    decreases c,
{
    if c == 0 {
        Seq::empty()
    } else {
        let before = test_truths(and, from, lists, i, first, second, (c - 1) as nat);
        let j = from[c - 1] as int;
        if covers(j, i, first, second) {
            before.push(as_known(and == (lists[j] && (j > i || !lists[i]))))
        } else {
            before
        }
    }
}

/// What the tests say together.
proof fn lemma_tests(
    and: bool,
    from: Seq<usize>,
    lists: Seq<bool>,
    i: int,
    first: int,
    second: int,
    c: nat,
)
    requires
        c <= from.len(),
    ensures
        ({
            let of = test_truths(and, from, lists, i, first, second, c);
            let hit = exists|d: int|
                0 <= d < c && covers(#[trigger] from[d] as int, i, first, second)
                    && lists[from[d] as int] && (from[d] > i || !lists[i]);
            &&& forall|k: int|
                0 <= k < of.len() ==> #[trigger] of[k] == meaning::said(!and) || (hit && of[k]
                    == meaning::said(and))
            &&& hit ==> of.contains(meaning::said(and))
        }),
    decreases c,
{
    if c > 0 {
        let m = (c - 1) as nat;
        lemma_tests(and, from, lists, i, first, second, m);
        let before = test_truths(and, from, lists, i, first, second, m);
        let of = test_truths(and, from, lists, i, first, second, c);
        let j = from[c - 1] as int;
        if before.contains(meaning::said(and)) {
            let k = choose|k: int| 0 <= k < before.len() && before[k] == meaning::said(and);
            assert(of[k] == meaning::said(and));
        }
        if covers(j, i, first, second) {
            assert(of[before.len() as int] == as_known(and == (lists[j] && (j > i || !lists[i]))));
        }
        assert forall|k: int| 0 <= k < before.len() implies of[k] == #[trigger] before[k] by {}
    }
}

/// A side with its tests beside it says what it says, or what gives the others back where one
/// of them finds that a list hides it.
proof fn lemma_with_tests(and: bool, t: Said, tests: Seq<Said>, hit: bool)
    requires
        forall|k: int|
            0 <= k < tests.len() ==> #[trigger] tests[k] == meaning::said(!and) || (hit && tests[k]
                == meaning::said(and)),
        hit ==> tests.contains(meaning::said(and)),
    ensures
        join(!and, seq![t] + tests) == if hit {
            meaning::said(and)
        } else {
            t
        },
{
    let whole = seq![t] + tests;
    assert(whole[0] == t);
    assert forall|k: int| 0 <= k < tests.len() implies whole[k + 1] == #[trigger] tests[k] by {}
    assert forall|x: Said| #[trigger] whole.contains(x) implies x == t || x == meaning::said(!and)
        || (hit && x == meaning::said(and)) by {
        let k = choose|k: int| 0 <= k < whole.len() && whole[k] == x;
        if k > 0 {
            assert(tests[k - 1] == x);
        }
    }
    assert(whole.contains(t));
    if hit {
        let k = choose|k: int| 0 <= k < tests.len() && tests[k] == meaning::said(and);
        assert(whole[k + 1] == meaning::said(and));
        assert(whole.contains(meaning::said(and)));
    }
}

/// The lowering tests what hides a side.
proof fn lemma_hit(
    parts: Seq<Option<Val>>,
    gone: Seq<bool>,
    lists: Seq<bool>,
    from: Seq<usize>,
    i: int,
    first: int,
    second: int,
    n: nat,
)
    requires
        picks(parts, gone, from, n as int),
        leads(gone, first, second, n as int, n as int),
        0 <= i < n,
        !gone[i],
        n == parts.len(),
        forall|j: int| 0 <= j < n && !gone[j] && #[trigger] lists[j] ==> parts[j] is Some,
    ensures
        hidden(lists, gone, i, n) == exists|d: int|
            0 <= d < from.len() && covers(#[trigger] from[d] as int, i, first, second)
                && lists[from[d] as int] && (from[d] > i || !lists[i]),
{
    if hidden(lists, gone, i, n) {
        let j = choose|j: int| #[trigger] hides(lists, gone, j, i, n);
        assert(lists[j]);
        assert(parts[j] is Some);
        let d = choose|d: int| 0 <= d < from.len() && #[trigger] from[d] == j;
        if j < i {
            assert(first <= j) by {
                if j < first {
                    assert(gone[j]);
                }
            }
            if first < j {
                assert(gone[first]);
            }
            assert(j == first);
            if i < second {
                assert(gone[i]);
            }
            if second < i {
                assert(gone[second]);
            }
        }
        assert(covers(from[d] as int, i, first, second));
    }
    if exists|d: int|
        0 <= d < from.len() && covers(#[trigger] from[d] as int, i, first, second)
            && lists[from[d] as int] && (from[d] > i || !lists[i]) {
        let d = choose|d: int|
            0 <= d < from.len() && covers(#[trigger] from[d] as int, i, first, second)
                && lists[from[d] as int] && (from[d] > i || !lists[i]);
        let j = from[d] as int;
        if j < i {
            assert(alone(gone, j, i));
        }
        assert(hides(lists, gone, j, i, n));
    }
}

/// Predicates joined, where they stand.
proof fn lemma_join_here(
    w: World,
    here: Scope,
    and: bool,
    r: Predicate,
    of: Seq<Predicate>,
    ts: Seq<Said>,
)
    requires
        ts.len() == of.len(),
        forall|i: int| 0 <= i < of.len() ==> may_be(w, #[trigger] of[i], here, only(ts[i])),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> if and {
                p matches means::Predicate::All(ps) && each_says(of, ps)
            } else {
                p matches means::Predicate::Any(ps) && each_says(of, ps)
            },
    ensures
        may_be(w, r, here, only(join(and, ts))),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        here,
        only(join(and, ts)),
    ) by {
        let ps = if and {
            p->All_0
        } else {
            p->Any_0
        };
        assert forall|i: int| 0 <= i < ps.len() implies comes_to(
            w,
            #[trigger] ps[i],
            here,
            only(ts[i]),
        ) by {
            assert(says(of[i].formal(), ps[i]));
        }
        if and {
            lemma_all_only(w, ps, here, ts);
        } else {
            lemma_any_only(w, ps, here, ts);
        }
    }
}

/// Each side that holds a list and is not gone has its value known.
spec fn listed_sides(parts: Seq<Option<Val>>, gone: Seq<bool>, vs: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < parts.len() && !gone[i] && (#[trigger] parts[i]) is None ==> !(vs[i] is List)
}

/// The side at `i` with its tests says what [`masked`] has of it.
#[verifier::spinoff_prover]
proof fn lemma_side_masked(
    w: World,
    here: Scope,
    and: bool,
    sides: Seq<Option<Val>>,
    gone: Seq<bool>,
    from: Seq<usize>,
    ts: Seq<Said>,
    vs: Seq<Value>,
    i: int,
    first: int,
    second: int,
    n: nat,
    stood: Predicate,
    tests: Seq<Predicate>,
    made: Predicate,
)
    requires
        0 <= i < n,
        n == sides.len(),
        n == gone.len(),
        n == vs.len(),
        n == ts.len(),
        !gone[i],
        picks(sides, gone, from, n as int),
        leads(gone, first, second, n as int, n as int),
        listed_sides(sides, gone, vs),
        may_be(w, stood, here, only(ts[i])),
        ({
            let of = test_truths(and, from, held_lists(vs), i, first, second, from.len());
            &&& of.len() == tests.len()
            &&& forall|k: int|
                0 <= k < tests.len() ==> may_be(w, #[trigger] tests[k], here, only(of[k]))
        }),
        tests.len() == 0 ==> made == stood,
        tests.len() > 0 ==> exists|bare: Predicate| #[trigger]
            dressed(made.formal(), bare.formal()) && sided(bare, stood, tests, and),
    ensures
        may_be(w, made, here, only(masked(and, ts, held_lists(vs), gone, n)[i])),
{
    let lists = held_lists(vs);
    let of = test_truths(and, from, lists, i, first, second, from.len());
    lemma_tests(and, from, lists, i, first, second, from.len());
    lemma_hit(sides, gone, lists, from, i, first, second, n);
    let hit = hidden(lists, gone, i, n);
    lemma_with_tests(and, ts[i], of, hit);
    if tests.len() > 0 {
        let bare = choose|bare: Predicate| #[trigger]
            dressed(made.formal(), bare.formal()) && sided(bare, stood, tests, and);
        let all_of = seq![stood] + tests;
        let said = seq![ts[i]] + of;
        assert forall|k: int| 0 <= k < all_of.len() implies may_be(
            w,
            #[trigger] all_of[k],
            here,
            only(said[k]),
        ) by {
            if k > 0 {
                assert(all_of[k] == tests[k - 1]);
            }
        }
        lemma_join_here(w, here, !and, bare, all_of, said);
        lemma_dressed_may(w, made, bare, here, only(join(!and, said)));
    } else {
        assert(of.len() == 0);
    }
}

/// Whether a predicate is a side with its tests beside it: `all` of them in an `OR` and `any`
/// in an `AND`.
spec fn sided(r: Predicate, side: Predicate, tests: Seq<Predicate>, and: bool) -> bool {
    forall|p: means::Predicate| #[trigger]
        says(r.formal(), p) ==> if !and {
            p matches means::Predicate::All(ps) && each_says(seq![side] + tests, ps)
        } else {
            p matches means::Predicate::Any(ps) && each_says(seq![side] + tests, ps)
        }
}

/// The value that an element holds as a condition.
proof fn lemma_value_says(w: World, here: Scope, now: Term, value: Predicate, v: Value)
    requires
        worth(w, now, here, v),
        forall|p: means::Predicate| #[trigger]
            says(value.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                now.formal(),
                x,
            )),
    ensures
        may_be(w, value, here, only(meaning::as_truth(v))),
{
    let u = meaning::as_truth(v);
    assert(u == opentide_semantics::spelled::as_truth(opentide_semantics::value::one(v)));
    assert forall|p: means::Predicate| #[trigger] says(value.formal(), p) implies comes_to(
        w,
        p,
        here,
        only(u),
    ) by {
        let x = p->Truth_0;
        assert(gives(w, x, here, v));
        lemma_truth_comes(w, x, here, v);
    }
}

/// A list alone is of the type `list`.
proof fn lemma_list_named(v: Value)
    ensures
        is_a(v, "list"@) == (v is List),
{
    reveal_strlit("missing");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("string");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    assert("list"@.len() == 4 && "list"@[0] == 'l');
    assert("bool"@[0] == 'b' && "real"@[0] == 'r' && "time"@[0] == 't');
}

/// What the body says where its values are held is what the whole says.
#[verifier::spinoff_prover]
proof fn lemma_whole(
    w: World,
    at: Scope,
    given: Seq<Val>,
    now: Seq<Val>,
    kept: Seq<(String, Term)>,
    vs: Seq<Value>,
    body: Term,
    whole: Term,
    r: Predicate,
    out: Said,
)
    requires
        vs.len() == given.len(),
        forall|i: int|
            0 <= i < given.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                vs[i],
            ),
        held_as(given, now, kept),
        forall|here: Scope| #[trigger]
            elsewhere(here, at) && (forall|i: int|
                0 <= i < now.len() ==> worth(w, (#[trigger] now[i]).term, here, vs[i])) ==> worth(
                w,
                body,
                here,
                meaning::as_value(out),
            ),
        forall|w: World, at: Scope, values: Seq<Value>, v: Value| #[trigger]
            premises(w, body, kept, at, values, v) ==> stays_worth(w, whole, at, v),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                whole.formal(),
                x,
            )),
    ensures
        stays_truth(w, r, at, out),
{
    let values = lemma_held(w, at, given, now, kept, vs);
    assert forall|k: int| 0 <= k < kept.len() implies (#[trigger] kept[k]).0@.len() > 0 by {
        reveal_strlit("once");
        let i = choose|i: int|
            0 <= i < given.len() && kept[k].0@ == super::once::once_name(i) && kept[k].1.formal()
                == (#[trigger] given[i]).term.formal();
        assert(kept[k].0@ == super::once::once_name(i));
    }
    assert forall|here: Scope|
        #![trigger worth(w, body, here, meaning::as_value(out))]
        elsewhere(here, at) && holding(here, kept, values) implies worth(
        w,
        body,
        here,
        meaning::as_value(out),
    ) by {
        assert forall|i: int| 0 <= i < now.len() implies worth(
            w,
            (#[trigger] now[i]).term,
            here,
            vs[i],
        ) by {}
        assert(elsewhere(here, at));
    }
    assert(premises(w, body, kept, at, values, meaning::as_value(out)));
    super::condition_proof::lemma_stays_truth_of(w, r, whole, at, meaning::as_value(out));
    meaning::lemma_truth_of_value(out);
}

} // verus!

/// Whether a value is a list, or is none where `not`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) ==> may_be(w, r, at, only(as_known(not != (v is List)))),
)]
fn is_list(of: &Term, not: bool) -> Predicate {
    let same = of.again();
    proof_decl! { let ghost read = same; }
    let args = vec![same];
    proof_decl! { let ghost given = args@; }
    let kind = Term::call("type_of", args);
    proof_decl! { let ghost called = kind; }
    let name = Term::text("list");
    proof_decl! { let ghost word = name; }
    let values = vec![name];
    proof_decl! { let ghost words = values@; }
    let is = Predicate::test(kind, Op::Eq(None), values, Truth::False);
    proof_decl! { let ghost test = is; }
    let settled = Predicate::settle(is);
    proof_decl! { let ghost decided = settled; }
    let r = if not {
        Predicate::not(settled)
    } else {
        settled
    };
    proof! {
        assert(given =~= seq![read]);
        assert(words =~= seq![word]);
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) implies may_be(w, r, at, only(as_known(not != (v is List)))) by {
            assert(worth(w, read, at, v));
            lemma_list_named(v);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w, p, at, only(as_known(not != (v is List)))) by {
                let q = if not { *p->Not_0 } else { p };
                assert(says(decided.formal(), q));
                let inner = *q->Settle_0;
                assert(says(test.formal(), inner));
                lemma_element_is(w, at, test, called, read, word, v, "list"@, inner);
                lemma_settle_exact(w, inner, at, v is List);
                assert(q == means::Predicate::Settle(Box::new(inner)));
                if not {
                    lemma_not_only(w, q, at, as_known(v is List));
                    assert(p == means::Predicate::Not(Box::new(q)));
                }
            }
        }
    }
    r
}

/// Some predicates as one `all`, or one `any`.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, ts: Seq<Said>|
            #![trigger may_be(w, r, here, only(join(and, ts)))]
            ts.len() == of@.len() && (forall|i: int| 0 <= i < of@.len() ==> may_be(
                w, #[trigger] of@[i], here, only(ts[i]))) ==> may_be(w, r, here, only(join(and, ts))),
)]
fn joining(of: Vec<Predicate>, and: bool) -> Predicate {
    proof_decl! { let ghost list = of@; }
    let r = if and {
        Predicate::all(of)
    } else {
        Predicate::some_of(of)
    };
    proof! {
        assert forall|w: World, here: Scope, ts: Seq<Said>|
            #![trigger may_be(w, r, here, only(join(and, ts)))]
            ts.len() == list.len() && (forall|i: int| 0 <= i < list.len() ==> may_be(
                w, #[trigger] list[i], here, only(ts[i]))) implies may_be(w, r, here, only(join(and, ts))) by {
            lemma_join_here(w, here, and, r, list, ts);
        }
    }
    r
}

/// The tests beside the side at `i`: whether a value that may hide it is a list.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[verus_spec(r =>
    requires
        now@.len() == from@.len(),
    ensures
        forall|w: World, here: Scope, read: Seq<Predicate>, ts: Seq<Said>, vs: Seq<Value>|
            #![trigger ready(w, here, read, now@, from@, ts, vs)]
            ready(w, here, read, now@, from@, ts, vs) && (own is Some ==> own->0 < from@.len()
                && from@[own->0 as int] == i) && (own is None ==> i < vs.len() && !(vs[i as int] is List)) ==> {
                let of = test_truths(and, from@, held_lists(vs), i as int, first as int, second as int, from@.len());
                &&& of.len() == r@.len()
                &&& forall|k: int| 0 <= k < r@.len() ==> may_be(w, #[trigger] r@[k], here, only(of[k]))
            },
)]
fn beside(
    now: &[Val],
    from: &[usize],
    own: Option<usize>,
    i: usize,
    first: usize,
    second: usize,
    and: bool,
) -> Vec<Predicate> {
    let mut r: Vec<Predicate> = Vec::new();
    let mut c: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            c <= now@.len(),
            now@.len() == from@.len(),
            forall|w: World, here: Scope, read: Seq<Predicate>, ts: Seq<Said>, vs: Seq<Value>|
                #![trigger ready(w, here, read, now@, from@, ts, vs)]
                ready(w, here, read, now@, from@, ts, vs) && (own is Some ==> own->0 < from@.len()
                    && from@[own->0 as int] == i) && (own is None ==> i < vs.len() && !(vs[i as int] is List)) ==> {
                    let of = test_truths(and, from@, held_lists(vs), i as int, first as int, second as int, c as nat);
                    &&& of.len() == r@.len()
                    &&& forall|k: int| 0 <= k < r@.len() ==> may_be(w, #[trigger] r@[k], here, only(of[k]))
                },
        decreases now@.len() - c,
    ))]
    while c < now.len() {
        proof_decl! { let ghost before = r@; }
        let j = from[c];
        if j > i || (j == first && i == second) {
            let list = is_list(&now[c].term, !and);
            proof_decl! { let ghost one = list; }
            let test = match own {
                // Of two lists the later one hides the other, and not the other way round.
                Some(own) if j <= i && own < now.len() => {
                    let other = is_list(&now[own].term, and);
                    proof_decl! { let ghost two = other; }
                    let both = vec![list, other];
                    proof_decl! { let ghost pair = both@; }
                    let test = joining(both, and);
                    proof! {
                        assert(pair =~= seq![one, two]);
                        assert forall|w: World, here: Scope, a: bool, b: bool|
                            #![trigger may_be(w, one, here, only(as_known(a))), may_be(w, two, here, only(as_known(b)))]
                            may_be(w, one, here, only(as_known(a))) && may_be(w, two, here, only(as_known(b)))
                                implies may_be(w, test, here, only(both_of(and, as_known(a), as_known(b)))) by {
                            let ts = seq![as_known(a), as_known(b)];
                            assert(may_be(w, pair[0], here, only(ts[0])) && may_be(w, pair[1], here, only(ts[1])));
                            assert(join(and, ts) == both_of(and, as_known(a), as_known(b)));
                            assert(may_be(w, test, here, only(join(and, ts))));
                        }
                    }
                    test
                }
                _ => list,
            };
            proof_decl! { let ghost made = test; }
            r.push(test);
            proof! {
                assert forall|w: World, here: Scope, read: Seq<Predicate>, ts: Seq<Said>, vs: Seq<Value>|
                    #![trigger ready(w, here, read, now@, from@, ts, vs)]
                    ready(w, here, read, now@, from@, ts, vs) && (own is Some ==> own->0 < from@.len()
                        && from@[own->0 as int] == i) && (own is None ==> i < vs.len() && !(vs[i as int] is List)) implies {
                        let of = test_truths(and, from@, held_lists(vs), i as int, first as int, second as int, (c + 1) as nat);
                        &&& of.len() == r@.len()
                        &&& forall|k: int| 0 <= k < r@.len() ==> may_be(w, #[trigger] r@[k], here, only(of[k]))
                    } by {
                    let lists = held_lists(vs);
                    let was = test_truths(and, from@, lists, i as int, first as int, second as int, c as nat);
                    let u = vs[j as int];
                    assert(worth(w, now@[c as int].term, here, u));
                    assert(lists[j as int] == (u is List));
                    assert(may_be(w, one, here, only(as_known(!and != (u is List)))));
                    if own is Some {
                        let v = vs[i as int];
                        assert(from@[own->0 as int] < read.len());
                        assert(lists[i as int] == (v is List));
                        assert(worth(w, now@[own->0 as int].term, here, v));
                        lemma_two(and, as_known(!and != (u is List)), as_known(and != (v is List)));
                    } else {
                        assert(!lists[i as int]);
                    }
                    assert(may_be(w, made, here, only(as_known(and == (lists[j as int] && (j > i || !lists[i as int]))))));
                    assert forall|k: int| 0 <= k < r@.len() implies may_be(
                        w, #[trigger] r@[k], here,
                        only(was.push(as_known(and == (lists[j as int] && (j > i || !lists[i as int]))))[k])) by {
                        if k < before.len() {
                            assert(r@[k] == before[k]);
                        }
                    }
                }
            }
        }
        c += 1;
    }
    r
}

/// A side with its tests beside it ([`sided`]).
#[verus_spec(r =>
    ensures
        sided(r, side, tests@, and),
)]
fn with_tests(side: Predicate, tests: Vec<Predicate>, and: bool) -> Predicate {
    proof_decl! { let ghost one = side; let ghost others = tests@; }
    let mut of = vec![side];
    let mut tests = tests;
    of.append(&mut tests);
    proof! { assert(of@ =~= seq![one] + others); }
    if and {
        Predicate::some_of(of)
    } else {
        Predicate::all(of)
    }
}

#[verus_verify]
impl Lower<'_> {
    /// The sides of an `AND` or an `OR`, of which some may hold a list: `sides` has the value of
    /// each that may, and `gone` says which the engine drops before a row is read. Each such
    /// value is held once ([`held`]), or a query that nests them would grow with each.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            read@.len() == sides@.len(),
            read@.len() == gone@.len(),
            read@.len() == parts@.len(),
        ensures
            forall|w: World, at: Scope, ts: Seq<Said>, vs: Seq<Value>|
                #![trigger parts_known(w, at, read@, sides@, gone@, ts, vs, and)]
                parts_known(w, at, read@, sides@, gone@, ts, vs, and) ==> stays_truth(
                    w, r, at, folded(and, ts, held_lists(vs), gone@, read@.len())),
    )]
    #[expect(clippy::too_many_lines, reason = "the proof stands between the lines")]
    pub(super) fn together(
        &self,
        expr: &Expr,
        parts: &[Expr],
        read: &[Predicate],
        sides: &[Option<Val>],
        gone: &[bool],
        and: bool,
    ) -> Predicate {
        let n = read.len();
        let mut given: Vec<Val> = Vec::new();
        let mut from: Vec<usize> = Vec::new();
        let mut first = n;
        let mut second = n;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= n,
                n == read@.len(),
                n == sides@.len(),
                n == gone@.len(),
                given@.len() == from@.len(),
                picks(sides@, gone@, from@, i as int),
                leads(gone@, first as int, second as int, i as int, n as int),
                forall|c: int| 0 <= c < given@.len() ==> (#[trigger] given@[c]).term.formal()
                    == sides@[from@[c] as int]->0.term.formal(),
            decreases n - i,
        ))]
        while i < n {
            proof_decl! { let ghost had = from@; let ghost held_before = given@; }
            if !gone[i] {
                if first == n {
                    first = i;
                } else if second == n {
                    second = i;
                }
                if let Some(of) = &sides[i] {
                    given.push(of.again());
                    from.push(i);
                    proof! {
                        assert(from@[had.len() as int] == i);
                        assert(forall|c: int|
                            #![trigger had[c]]
                            #![trigger held_before[c]]
                            0 <= c < had.len() ==> from@[c] == had[c] && given@[c] == held_before[c]);
                        assert forall|j: int| 0 <= j < i + 1 && !gone@[j] && (#[trigger] sides@[j]) is Some implies
                            exists|c: int| 0 <= c < from@.len() && #[trigger] from@[c] == j by {
                            if j < i {
                                let c = choose|c: int| 0 <= c < had.len() && #[trigger] had[c] == j;
                                assert(from@[c] == j);
                            }
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost all_given = given@; }
        let (now, kept) = held(given);
        proof_decl! { let ghost kept_as = kept@; }
        let mut out: Vec<Predicate> = Vec::new();
        let mut c: usize = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= n,
                n == read@.len(),
                n == sides@.len(),
                n == gone@.len(),
                n == parts@.len(),
                now@.len() == from@.len(),
                c <= from@.len(),
                forall|d: int| 0 <= d < c ==> (#[trigger] from@[d]) < i,
                forall|d: int| c <= d < from@.len() ==> (#[trigger] from@[d]) >= i,
                picks(sides@, gone@, from@, n as int),
                leads(gone@, first as int, second as int, n as int, n as int),
                out@.len() == i,
                forall|w: World, here: Scope, ts: Seq<Said>, vs: Seq<Value>|
                    #![trigger ready(w, here, read@, now@, from@, ts, vs)]
                    ready(w, here, read@, now@, from@, ts, vs) && listed_sides(sides@, gone@, vs) ==>
                        forall|k: int| 0 <= k < i ==> may_be(
                            w, #[trigger] out@[k], here,
                            only(masked(and, ts, held_lists(vs), gone@, n as nat)[k])),
            decreases n - i,
        ))]
        while i < n {
            proof_decl! { let ghost before = out@; let ghost at_c = c; }
            let own = if c < from.len() && from[c] == i {
                Some(c)
            } else {
                None
            };
            let at = self.s.place(parts[i].at);
            let side = match own {
                Some(k) => {
                    c += 1;
                    Predicate::truth(now[k].term.again())
                }
                None => read[i].again(),
            };
            proof_decl! { let ghost plain = side; }
            let side = side.at(at, self.s.via());
            proof_decl! { let ghost stood = side; }
            let tests = if gone[i] {
                Vec::new()
            } else {
                beside(&now, &from, own, i, first, second, and)
            };
            proof_decl! { let ghost all_tests = tests@; }
            let side = if tests.is_empty() {
                side
            } else {
                with_tests(side, tests, and).at(at, self.s.via())
            };
            proof_decl! { let ghost made = side; }
            out.push(side);
            proof! {
                assert(own is None && !gone@[i as int] ==> sides@[i as int] is None) by {
                    if own is None && !gone@[i as int] && sides@[i as int] is Some {
                        let d = choose|d: int| 0 <= d < from@.len() && #[trigger] from@[d] == i;
                        assert(d >= at_c);
                        if d > at_c {
                            assert(from@[at_c as int] < from@[d]);
                        }
                    }
                }
                assert forall|w: World, here: Scope, ts: Seq<Said>, vs: Seq<Value>|
                    #![trigger ready(w, here, read@, now@, from@, ts, vs)]
                    ready(w, here, read@, now@, from@, ts, vs) && listed_sides(sides@, gone@, vs) implies
                        forall|k: int| 0 <= k < i + 1 ==> may_be(
                            w, #[trigger] out@[k], here,
                            only(masked(and, ts, held_lists(vs), gone@, n as nat)[k])) by {
                    let lists = held_lists(vs);
                    assert(may_be(w, read@[i as int], here, only(ts[i as int])));
                    if own is Some {
                        lemma_value_says(w, here, now@[at_c as int].term, plain, vs[i as int]);
                    }
                    assert(may_be(w, plain, here, only(ts[i as int])));
                    lemma_dressed_may(w, stood, plain, here, only(ts[i as int]));
                    if !gone@[i as int] {
                        lemma_side_masked(
                            w, here, and, sides@, gone@, from@, ts, vs, i as int, first as int, second as int,
                            n as nat, stood, all_tests, made,
                        );
                    }
                    assert forall|k: int| 0 <= k < i + 1 implies may_be(
                        w, #[trigger] out@[k], here, only(masked(and, ts, lists, gone@, n as nat)[k])) by {
                        if k < i {
                            assert(out@[k] == before[k]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost all_out = out@; }
        let joined = joining(out, and);
        proof_decl! { let ghost bare = joined; }
        let joined = joined.at(self.s.place(expr.at), self.s.via());
        proof_decl! { let ghost stood = joined; }
        let body = Term::bool(joined);
        proof_decl! { let ghost inner = body; }
        let whole = bound(body, kept);
        proof_decl! { let ghost outer = whole; }
        let r = Predicate::truth(whole);
        proof! {
            assert forall|w: World, at: Scope, ts: Seq<Said>, vs: Seq<Value>|
                #![trigger parts_known(w, at, read@, sides@, gone@, ts, vs, and)]
                parts_known(w, at, read@, sides@, gone@, ts, vs, and) implies stays_truth(
                    w, r, at, folded(and, ts, held_lists(vs), gone@, read@.len())) by {
                let out = folded(and, ts, held_lists(vs), gone@, n as nat);
                let values = Seq::new(from@.len(), |c: int| vs[from@[c] as int]);
                let said = masked(and, ts, held_lists(vs), gone@, n as nat);
                let lists = held_lists(vs);
                assert forall|i: int| 0 <= i < n && !gone@[i] && #[trigger] lists[i] implies ts[i] is Unknown by {
                    assert(lists[i] == (vs[i] is List));
                    assert(sides@[i] is Some);
                }
                lemma_masked(and, ts, held_lists(vs), gone@, n as nat);
                assert forall|c: int| 0 <= c < all_given.len() implies plainly((#[trigger] all_given[c]).term.formal())
                    && stays_worth(w, all_given[c].term, at, values[c]) by {
                    let j = from@[c] as int;
                    assert(sides@[j] is Some);
                    assert(stays_worth(w, sides@[j]->0.term, at, vs[j]));
                }
                assert forall|here: Scope| #[trigger]
                    elsewhere(here, at) && (forall|i: int|
                        0 <= i < now@.len() ==> worth(w, (#[trigger] now@[i]).term, here, values[i]))
                    implies worth(w, inner, here, meaning::as_value(out)) by {
                    assert(ready(w, here, read@, now@, from@, ts, vs)) by {
                        assert forall|i: int| 0 <= i < read@.len() implies may_be(w, #[trigger] read@[i], here, only(ts[i])) by {
                            assert(stays_truth(w, read@[i], at, ts[i]));
                        }
                        assert forall|c: int| 0 <= c < now@.len() implies worth(
                            w, (#[trigger] now@[c]).term, here, vs[from@[c] as int])
                            && meaning::as_truth(vs[from@[c] as int]) == ts[from@[c] as int] by {
                            let j = from@[c] as int;
                            assert(sides@[j] is Some);
                            assert(values[c] == vs[j]);
                        }
                    }
                    assert(listed_sides(sides@, gone@, vs));
                    assert(may_be(w, bare, here, only(join(and, said))));
                    lemma_dressed_may(w, stood, bare, here, only(out));
                    super::expr_proof::lemma_as_value_here(w, stood, inner, here, out);
                }
                lemma_whole(w, at, all_given, now@, kept_as, values, inner, outer, r, out);
            }
        }
        r
    }
}
