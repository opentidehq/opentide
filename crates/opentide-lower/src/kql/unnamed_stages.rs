//! Stages over two tables that differ in columns no name says (#5243): the outcomes of one pair
//! up with outcomes of the other, and what they make is again alike for the names written
//! ([`super::unnamed`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each_row};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::meaning::tables::rows::{Rows, exactly, picks, row_by_row, set_value, then};
use super::meaning::tables::{after, at_row, count_of, kept_row, where_at, where_rows};
use super::meaning::{Asked, Tabled, found, test};
use super::staged::{after_stage, after_stages};
use super::tree::{Does, Expr, Stage};
use super::unnamed::{lemma_test, like_for, rows_alike, valued, writes};

verus! {

/// The same stop, or as many rows, alike one by one under the names of `n`.
pub(in crate::kql) open spec fn paired(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    f: Fate<Seq<Record>>,
    g: Fate<Seq<Record>>,
) -> bool {
    match (f, g) {
        (Err(a), Err(b)) => a == b,
        (Ok(x), Ok(y)) => x.len() == y.len() && forall|i: int|
            0 <= i < x.len() ==> rows_alike(#[trigger] x[i], y[i], stored, n),
        _ => false,
    }
}

/// Every outcome of `a` has one of `b` that pairs with it.
pub(in crate::kql) open spec fn rows_pair(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    a: Rows,
    b: Rows,
) -> bool {
    forall|f: Fate<Seq<Record>>| #[trigger]
        a(f) ==> exists|g: Fate<Seq<Record>>| #[trigger] b(g) && paired(stored, n, f, g)
}

/// Two tables that a stage cannot tell apart by the names of `n`.
pub(in crate::kql) open spec fn tables_alike(
    a: Tabled,
    b: Tabled,
    n: vstd::set::Set<Text>,
) -> bool {
    &&& a.stored == b.stored
    &&& a.open == b.open
    &&& a.given == b.given
    &&& forall|name: Text|
        #![trigger n.contains(name)]
        n.contains(name) ==> found(a.columns, name) == found(b.columns, name)
    &&& rows_pair(a.stored, n, a.may, b.may)
    &&& rows_pair(a.stored, n, b.may, a.may)
}

/// The stages that are shown to keep two such tables alike: `where`, `take` of a written count,
/// and `count`.
pub(in crate::kql) open spec fn plain_stage(
    q: Asked,
    t: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
) -> bool {
    match s.is {
        Does::Where(Some(e)) => writes(e, n) && valued(e),
        Does::Take(word, c) => word@ != "sample"@ && count_of(after(q, t), c) is Some,
        Does::Count(_) => true,
        _ => false,
    }
}

proof fn lemma_each_paired(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    k: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < k ==> paired(stored, n, #[trigger] f(i), g(i)),
    ensures
        paired(stored, n, each_row(k, f), each_row(k, g)),
    decreases k,
{
    reveal_with_fuel(each_row, 2);
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_each_paired(stored, n, m, f, g);
        assert(paired(stored, n, f(k - 1), g(k - 1)));
        if let (Ok(done), Ok(other)) = (each_row(m, f), each_row(m, g)) {
            if let (Ok(x), Ok(y)) = (f(k - 1), g(k - 1)) {
                let l = done + x;
                let r = other + y;
                assert forall|i: int| 0 <= i < l.len() implies rows_alike(
                    #[trigger] l[i],
                    r[i],
                    stored,
                    n,
                ) by {
                    if i < done.len() {
                        assert(l[i] == done[i] && r[i] == other[i]);
                    } else {
                        assert(l[i] == x[i - done.len()] && r[i] == y[i - done.len()]);
                    }
                }
            }
        }
    }
}

proof fn lemma_row_by_row(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    k: nat,
    a: spec_fn(int, Fate<Seq<Record>>) -> bool,
    b: spec_fn(int, Fate<Seq<Record>>) -> bool,
)
    requires
        forall|i: int, f: Fate<Seq<Record>>|
            0 <= i < k && #[trigger] a(i, f) ==> exists|g: Fate<Seq<Record>>| #[trigger]
                b(i, g) && paired(stored, n, f, g),
    ensures
        rows_pair(stored, n, row_by_row(k, a), row_by_row(k, b)),
{
    assert forall|f: Fate<Seq<Record>>| #[trigger] row_by_row(k, a)(f) implies exists|
        g: Fate<Seq<Record>>,
    | #[trigger]
        row_by_row(k, b)(g) && paired(stored, n, f, g) by {
        let one = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger] picks(k, a, pick, f);
        let other = |i: int|
            choose|g: Fate<Seq<Record>>| #[trigger] b(i, g) && paired(stored, n, one(i), g);
        assert forall|i: int| 0 <= i < k implies b(i, #[trigger] other(i)) && paired(
            stored,
            n,
            one(i),
            other(i),
        ) by {
            assert(a(i, one(i)));
        }
        assert forall|i: int| 0 <= i < k implies paired(stored, n, #[trigger] one(i), other(i)) by {
            assert(b(i, other(i)));
        }
        lemma_each_paired(stored, n, k, one, other);
        let g = each_row(k, other);
        assert(picks(k, b, other, g));
        assert(row_by_row(k, b)(g));
    }
}

proof fn lemma_then(
    stored: Map<Text, Text>,
    after: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    a: Rows,
    b: Rows,
    s: spec_fn(Seq<Record>) -> Rows,
    t: spec_fn(Seq<Record>) -> Rows,
)
    requires
        rows_pair(stored, n, a, b),
        forall|x: Seq<Record>, y: Seq<Record>|
            paired(stored, n, Ok(x), Ok(y)) ==> #[trigger] rows_pair(after, n, s(x), t(y)),
    ensures
        rows_pair(after, n, then(a, s), then(b, t)),
{
    assert forall|f: Fate<Seq<Record>>| #[trigger] then(a, s)(f) implies exists|
        g: Fate<Seq<Record>>,
    | #[trigger]
        then(b, t)(g) && paired(after, n, f, g) by {
        let h = choose|h: Fate<Seq<Record>>| #[trigger]
            a(h) && match h {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => s(rows)(f),
            };
        let k = choose|k: Fate<Seq<Record>>| #[trigger] b(k) && paired(stored, n, h, k);
        match (h, k) {
            (Ok(x), Ok(y)) => {
                assert(rows_pair(after, n, s(x), t(y)));
                let g = choose|g: Fate<Seq<Record>>| #[trigger] t(y)(g) && paired(after, n, f, g);
                assert(then(b, t)(g));
            },
            _ => {
                assert(then(b, t)(f));
            },
        }
    }
}

proof fn lemma_where(
    q: Asked,
    a: Tabled,
    b: Tabled,
    e: Expr,
    n: vstd::set::Set<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
)
    requires
        tables_alike(a, b, n),
        writes(e, n),
        valued(e),
        paired(a.stored, n, Ok(x), Ok(y)),
    ensures
        rows_pair(a.stored, n, where_rows(q, a, e)(x), where_rows(q, b, e)(y)),
{
    let one = where_at(q, a, e, x);
    let other = where_at(q, b, e, y);
    assert forall|i: int, f: Fate<Seq<Record>>|
        0 <= i < x.len() && #[trigger] one(i, f) implies exists|g: Fate<Seq<Record>>| #[trigger]
        other(i, g) && paired(a.stored, n, f, g) by {
        let l = at_row(q, a, x, i);
        let r = at_row(q, b, y, i);
        assert(rows_alike(x[i], y[i], a.stored, n));
        assert(like_for(l, r, n));
        lemma_test(l, r, e, n);
        let v = choose|v: Fate<Truth>| #[trigger]
            test(l, e)(v) && f == match v {
                Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![x[i]]),
                Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
            };
        let g = match v {
            Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![y[i]]),
            Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
        };
        assert(test(r, e)(v));
        assert(kept_row(test(r, e), y[i], g));
        assert(other(i, g));
    }
    lemma_row_by_row(a.stored, n, x.len(), one, other);
}

pub(in crate::kql) proof fn lemma_stage(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
)
    requires
        tables_alike(a, b, n),
        plain_stage(q, a, s, n),
    ensures
        tables_alike(after_stage(q, a, s), after_stage(q, b, s), n),
        plain_stage(q, b, s, n),
{
    match s.is {
        Does::Where(Some(e)) => {
            let l = where_rows(q, a, e);
            let r = where_rows(q, b, e);
            assert forall|x: Seq<Record>, y: Seq<Record>|
                paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(
                a.stored,
                n,
                l(x),
                r(y),
            ) by {
                lemma_where(q, a, b, e, n, x, y);
            }
            assert forall|x: Seq<Record>, y: Seq<Record>|
                paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(
                a.stored,
                n,
                r(x),
                l(y),
            ) by {
                lemma_where(q, b, a, e, n, x, y);
            }
            lemma_then(a.stored, a.stored, n, a.may, b.may, l, r);
            lemma_then(a.stored, a.stored, n, b.may, a.may, r, l);
        },
        Does::Take(word, c) => {
            assert(after(q, a) == after(q, b));
            let k = count_of(after(q, a), c)->0;
            let cut = |rows: Seq<Record>|
                exactly(
                    Ok(
                        if k <= 0 {
                            Seq::empty()
                        } else if k >= rows.len() {
                            rows
                        } else {
                            rows.take(k)
                        },
                    ),
                );
            assert forall|x: Seq<Record>, y: Seq<Record>|
                paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(
                a.stored,
                n,
                cut(x),
                cut(y),
            ) by {
                let u = if k <= 0 {
                    Seq::empty()
                } else if k >= x.len() {
                    x
                } else {
                    x.take(k)
                };
                let v = if k <= 0 {
                    Seq::empty()
                } else if k >= y.len() {
                    y
                } else {
                    y.take(k)
                };
                assert(paired(a.stored, n, Ok(u), Ok(v)));
                assert(cut(y)(Ok(v)));
            }
            lemma_then(a.stored, a.stored, n, a.may, b.may, cut, cut);
            lemma_then(a.stored, a.stored, n, b.may, a.may, cut, cut);
        },
        Does::Count(name) => {
            let count = |rows: Seq<Record>|
                exactly(
                    Ok(
                        seq![
                            set_value(
                                Map::empty(),
                                Seq::empty(),
                                name@,
                                Value::Int(rows.len() as int),
                            ),
                        ],
                    ),
                );
            assert forall|x: Seq<Record>, y: Seq<Record>|
                paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(
                Map::empty(),
                n,
                count(x),
                count(y),
            ) by {
                let u = seq![
                    set_value(Map::empty(), Seq::empty(), name@, Value::Int(x.len() as int)),
                ];
                assert(paired(Map::empty(), n, Ok(u), Ok(u)));
                assert(count(y)(Ok(u)));
            }
            lemma_then(a.stored, Map::empty(), n, a.may, b.may, count, count);
            lemma_then(a.stored, Map::empty(), n, b.may, a.may, count, count);
        },
        _ => {},
    }
}

/// The same after each of a list of such stages.
pub(in crate::kql) proof fn lemma_stages(
    q: Asked,
    a: Tabled,
    b: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: vstd::set::Set<Text>,
)
    requires
        tables_alike(a, b, n),
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(q, after_stages(q, a, of, i as nat), #[trigger] of[i], n),
    ensures
        tables_alike(after_stages(q, a, of, k), after_stages(q, b, of, k), n),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_stages(q, a, b, of, m, n);
        assert(plain_stage(q, after_stages(q, a, of, m), of[m as int], n));
        lemma_stage(q, after_stages(q, a, of, m), after_stages(q, b, of, m), of[m as int], n);
    }
}

} // verus!
