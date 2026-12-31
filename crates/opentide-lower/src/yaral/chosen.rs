//! The ways to give each event variable a row, one variable after another, and in any order.
//!
//! What is proved: the picks of some variables that pass a test of each variable with those
//! before it are what is left when each variable is added to the picks so far and those that do
//! not pass go at once (`lemma_chosen_step`); and in whatever order the variables come, the
//! picks are the same, as often (`lemma_picks_permuted`). So where a query joins its events in
//! another order than the meaning counts them, the same are chosen.
//!
//! Ghost only.

use opentide_semantics::algebra::seqs::{lemma_filter_flatten, lemma_filter_none};
use opentide_semantics::value::Text;
use vstd::prelude::*;
use vstd::seq_lib::lemma_multiset_commutative;

use super::meaning::stages::events::{Bound, Picks, picks_of};

verus! {

/// What each of some gives, one after the other.
pub(super) open spec fn spread<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>) -> Seq<B> {
    xs.map_values(f).flatten()
}

/// One more gives its own behind the others'.
pub(super) proof fn lemma_spread_push<A, B>(xs: Seq<A>, x: A, f: spec_fn(A) -> Seq<B>)
    ensures
        spread(xs.push(x), f) == spread(xs, f) + f(x),
{
    assert(xs.push(x).map_values(f) =~= xs.map_values(f).push(f(x)));
    xs.map_values(f).lemma_flatten_push(f(x));
}

/// None gives nothing.
pub(super) proof fn lemma_spread_none<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>)
    requires
        xs.len() == 0,
    ensures
        spread(xs, f) == Seq::<B>::empty(),
{
    assert(xs.map_values(f) =~= Seq::empty());
}

/// Two that give the same for each of some.
pub(super) proof fn lemma_spread_same<A, B>(
    xs: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(A) -> Seq<B>,
)
    requires
        forall|i: int| 0 <= i < xs.len() ==> f(#[trigger] xs[i]) == g(xs[i]),
    ensures
        spread(xs, f) == spread(xs, g),
{
    assert(xs.map_values(f) =~= xs.map_values(g));
}

/// Two that give the same as often.
pub(super) proof fn lemma_spread_alike<A, B>(
    xs: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(A) -> Seq<B>,
)
    requires
        forall|i: int|
            0 <= i < xs.len() ==> f(#[trigger] xs[i]).to_multiset() == g(xs[i]).to_multiset(),
    ensures
        spread(xs, f).to_multiset() == spread(xs, g).to_multiset(),
{
    let (a, b) = (xs.map_values(f), xs.map_values(g));
    assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i]).to_multiset()
        == b[i].to_multiset() by {
        assert(f(xs[i]).to_multiset() == g(xs[i]).to_multiset());
    }
    super::matched::lemma_flatten_permuted(a, b);
}

/// Some and others.
pub(super) proof fn lemma_spread_add<A, B>(xs: Seq<A>, ys: Seq<A>, f: spec_fn(A) -> Seq<B>)
    ensures
        spread(xs + ys, f) == spread(xs, f) + spread(ys, f),
    decreases ys.len(),
{
    if ys.len() == 0 {
        lemma_spread_none(ys, f);
        assert(xs + ys =~= xs);
        assert(spread(xs, f) + Seq::<B>::empty() =~= spread(xs, f));
    } else {
        let (less, y) = (ys.drop_last(), ys.last());
        lemma_spread_add(xs, less, f);
        lemma_spread_push(xs + less, y, f);
        lemma_spread_push(less, y, f);
        assert((xs + less).push(y) =~= xs + ys);
        assert(less.push(y) =~= ys);
        assert(spread(xs, f) + spread(less, f) + f(y) =~= spread(xs, f) + (spread(less, f) + f(y)));
    }
}

/// What is left of what each gives.
pub(super) proof fn lemma_spread_filter<A, B>(
    xs: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(B) -> bool,
)
    ensures
        spread(xs, f).filter(g) == spread(xs, |x: A| f(x).filter(g)),
{
    lemma_filter_flatten(xs.map_values(f), g);
    assert(xs.map_values(f).map_values(|s: Seq<B>| s.filter(g)) =~= xs.map_values(
        |x: A| f(x).filter(g),
    ));
}

/// Those that give nothing may go.
pub(super) proof fn lemma_spread_some<A, B>(
    xs: Seq<A>,
    keep: spec_fn(A) -> bool,
    f: spec_fn(A) -> Seq<B>,
)
    requires
        forall|i: int| 0 <= i < xs.len() && !keep(#[trigger] xs[i]) ==> f(xs[i]).len() == 0,
    ensures
        spread(xs.filter(keep), f) == spread(xs, f),
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() > 0 {
        let (less, x) = (xs.drop_last(), xs.last());
        assert forall|i: int| 0 <= i < less.len() && !keep(#[trigger] less[i]) implies f(
            less[i],
        ).len() == 0 by {
            assert(less[i] == xs[i]);
        }
        lemma_spread_some(less, keep, f);
        lemma_spread_push(less, x, f);
        assert(less.push(x) =~= xs);
        assert(xs[xs.len() - 1] == x);
        if keep(x) {
            lemma_spread_push(less.filter(keep), x, f);
        } else {
            assert(f(x) =~= Seq::empty());
            assert(spread(less, f) + f(x) =~= spread(less, f));
        }
    }
}

/// What each of what each gives gives.
pub(super) proof fn lemma_spread_twice<A, B, C>(
    xs: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(B) -> Seq<C>,
)
    ensures
        spread(spread(xs, f), g) == spread(xs, |x: A| spread(f(x), g)),
    decreases xs.len(),
{
    let both = |x: A| spread(f(x), g);
    if xs.len() == 0 {
        lemma_spread_none(xs, f);
        lemma_spread_none(spread(xs, f), g);
        lemma_spread_none(xs, both);
    } else {
        let (less, x) = (xs.drop_last(), xs.last());
        lemma_spread_twice(less, f, g);
        assert(less.push(x) =~= xs);
        lemma_spread_push(less, x, f);
        lemma_spread_push(less, x, both);
        lemma_spread_add(spread(less, f), f(x), g);
    }
}

/// Two parts of what each gives, apart.
pub(super) proof fn lemma_spread_sum<A, B>(
    xs: Seq<A>,
    f: spec_fn(A) -> Seq<B>,
    g: spec_fn(A) -> Seq<B>,
)
    ensures
        spread(xs, |x: A| f(x) + g(x)).to_multiset() == (spread(xs, f) + spread(
            xs,
            g,
        )).to_multiset(),
    decreases xs.len(),
{
    let both = |x: A| f(x) + g(x);
    if xs.len() == 0 {
        lemma_spread_none(xs, f);
        lemma_spread_none(xs, g);
        lemma_spread_none(xs, both);
        assert(Seq::<B>::empty() + Seq::<B>::empty() =~= Seq::<B>::empty());
    } else {
        let (less, x) = (xs.drop_last(), xs.last());
        lemma_spread_sum(less, f, g);
        assert(less.push(x) =~= xs);
        lemma_spread_push(less, x, f);
        lemma_spread_push(less, x, g);
        lemma_spread_push(less, x, both);
        let (a, b) = (spread(less, f), spread(less, g));
        lemma_multiset_commutative(spread(less, both), f(x) + g(x));
        lemma_multiset_commutative(f(x), g(x));
        lemma_multiset_commutative(a, b);
        lemma_multiset_commutative(a, f(x));
        lemma_multiset_commutative(b, g(x));
        lemma_multiset_commutative(a + f(x), b + g(x));
        assert(spread(xs, both).to_multiset() =~= (spread(xs, f) + spread(xs, g)).to_multiset());
    }
}

/// Of two lists, which is gone through first makes no difference to what is given as often.
proof fn lemma_spread_swap<A, B, C>(xs: Seq<A>, ys: Seq<B>, h: spec_fn(A, B) -> Seq<C>)
    ensures
        spread(xs, |x: A| spread(ys, |y: B| h(x, y))).to_multiset() == spread(
            ys,
            |y: B| spread(xs, |x: A| h(x, y)),
        ).to_multiset(),
    decreases xs.len(),
{
    let rows = |x: A| spread(ys, |y: B| h(x, y));
    let columns = |y: B| spread(xs, |x: A| h(x, y));
    if xs.len() == 0 {
        lemma_spread_none(xs, rows);
        assert forall|i: int| 0 <= i < ys.len() implies columns(#[trigger] ys[i]).len() == 0 by {
            lemma_spread_none(xs, |x: A| h(x, ys[i]));
        }
        let no = |y: B| false;
        lemma_filter_none(ys, no);
        lemma_spread_some(ys, no, columns);
        lemma_spread_none(ys.filter(no), columns);
    } else {
        let (less, x) = (xs.drop_last(), xs.last());
        assert(less.push(x) =~= xs);
        lemma_spread_swap(less, ys, h);
        lemma_spread_push(less, x, rows);
        let before = |y: B| spread(less, |x: A| h(x, y));
        let own = |y: B| h(x, y);
        let both = |y: B| before(y) + own(y);
        lemma_spread_sum(ys, before, own);
        assert forall|i: int| 0 <= i < ys.len() implies columns(#[trigger] ys[i]) == both(
            ys[i],
        ) by {
            lemma_spread_push(less, x, |x: A| h(x, ys[i]));
        }
        lemma_spread_same(ys, columns, both);
        assert(rows(x) == spread(ys, own));
        lemma_multiset_commutative(spread(less, rows), rows(x));
        lemma_multiset_commutative(spread(ys, before), spread(ys, own));
    }
}

/// The same as often give the same as often.
pub(super) proof fn lemma_spread_permuted<A, B>(xs: Seq<A>, ys: Seq<A>, f: spec_fn(A) -> Seq<B>)
    requires
        xs.to_multiset() == ys.to_multiset(),
    ensures
        spread(xs, f).to_multiset() == spread(ys, f).to_multiset(),
    decreases xs.len(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    assert(xs.len() == xs.to_multiset().len() && ys.len() == ys.to_multiset().len());
    if xs.len() == 0 {
        lemma_spread_none(xs, f);
        lemma_spread_none(ys, f);
    } else {
        let (less, x) = (xs.drop_last(), xs.last());
        assert(xs.contains(x)) by {
            assert(xs[xs.len() - 1] == x);
        }
        assert(xs.to_multiset().count(x) > 0);
        assert(ys.contains(x));
        let j = choose|j: int| 0 <= j < ys.len() && ys[j] == x;
        let (a, b) = (ys.take(j), ys.skip(j + 1));
        assert(ys =~= a.push(x) + b);
        assert(xs =~= less.push(x));
        lemma_multiset_commutative(a, b);
        lemma_multiset_commutative(a.push(x), b);
        assert(less.to_multiset().insert(x) =~= xs.to_multiset());
        assert(a.push(x).to_multiset() =~= a.to_multiset().insert(x));
        assert(less.to_multiset() =~= (a + b).to_multiset()) by {
            broadcast use vstd::multiset::group_multiset_axioms;

            assert(ys.to_multiset() =~= a.push(x).to_multiset().add(b.to_multiset()));
            assert((a + b).to_multiset() =~= a.to_multiset().add(b.to_multiset()));
            assert(less.push(x).to_multiset() =~= less.to_multiset().insert(x));
            assert forall|v: A| #[trigger]
                less.to_multiset().count(v) == (a + b).to_multiset().count(v) by {
                assert(xs.to_multiset().count(v) == less.to_multiset().insert(x).count(v));
                assert(ys.to_multiset().count(v) == a.to_multiset().insert(x).count(v)
                    + b.to_multiset().count(v));
                assert((a + b).to_multiset().count(v) == a.to_multiset().count(v)
                    + b.to_multiset().count(v));
            }
        }
        lemma_spread_permuted(less, a + b, f);
        lemma_spread_push(less, x, f);
        lemma_spread_add(a, b, f);
        lemma_spread_add(a.push(x), b, f);
        lemma_spread_push(a, x, f);
        lemma_multiset_commutative(spread(less, f), f(x));
        lemma_multiset_commutative(spread(a, f), spread(b, f));
        lemma_multiset_commutative(spread(a, f), f(x));
        lemma_multiset_commutative(spread(a, f) + f(x), spread(b, f));
        assert(spread(xs, f).to_multiset() =~= spread(ys, f).to_multiset());
    }
}

/// A pick with each way to give one more variable a row.
pub(super) open spec fn with_each(var: Text, of: Seq<Bound>) -> spec_fn(Picks) -> Seq<Picks> {
    |p: Picks| of.map_values(|b: Bound| p.insert(var, b))
}

/// Every way to give each variable a row, where none may lack one.
pub(super) open spec fn all_picks(vars: Seq<Text>, of: spec_fn(Text) -> Seq<Bound>) -> Seq<Picks> {
    picks_of(vars, of, Set::empty())
}

/// They are those of the variables before the last, each with every row of the last.
pub(super) proof fn lemma_picks_push(vars: Seq<Text>, var: Text, of: spec_fn(Text) -> Seq<Bound>)
    ensures
        all_picks(vars.push(var), of) == spread(all_picks(vars, of), with_each(var, of(var))),
{
    let all = vars.push(var);
    assert(all.drop_last() =~= vars && all.last() == var);
    let before = all_picks(vars, of);
    let f = |p: Picks|
        of(var).map_values(|b: Bound| p.insert(var, b)) + if Set::<Text>::empty().contains(var) {
            seq![p]
        } else {
            Seq::empty()
        };
    let g = with_each(var, of(var));
    assert forall|i: int| 0 <= i < before.len() implies f(#[trigger] before[i]) == g(before[i]) by {
        assert(f(before[i]) =~= g(before[i]));
    }
    lemma_spread_same(before, f, g);
    assert(all_picks(all, of) == before.map_values(f).flatten());
}

/// Each way gives every one of the variables a row, and no other.
pub(super) proof fn lemma_picks_named(vars: Seq<Text>, of: spec_fn(Text) -> Seq<Bound>, i: int)
    requires
        0 <= i < all_picks(vars, of).len(),
    ensures
        all_picks(vars, of)[i].dom() == vars.to_set(),
        forall|v: Text| #[trigger] vars.contains(v) ==> of(v).contains(all_picks(vars, of)[i][v]),
    decreases vars.len(),
{
    if vars.len() == 0 {
        assert(all_picks(vars, of)[i].dom() =~= vars.to_set());
    } else {
        let (less, var) = (vars.drop_last(), vars.last());
        assert(less.push(var) =~= vars);
        lemma_picks_push(less, var, of);
        let before = all_picks(less, of);
        let f = with_each(var, of(var));
        let (n, k) = lemma_spread_from(before, f, i);
        lemma_picks_named(less, of, n);
        let p = before[n];
        let q = all_picks(vars, of)[i];
        assert(q == p.insert(var, of(var)[k]));
        assert(q.dom() =~= vars.to_set()) by {
            assert forall|v: Text| q.dom().contains(v) == vars.to_set().contains(v) by {
                if vars.contains(v) {
                    let m = choose|m: int| 0 <= m < vars.len() && vars[m] == v;
                    if m < less.len() {
                        assert(less[m] == v);
                    }
                }
                if less.contains(v) {
                    let m = choose|m: int| 0 <= m < less.len() && less[m] == v;
                    assert(vars[m] == v);
                }
                assert(vars[vars.len() - 1] == var);
            }
        }
        assert forall|v: Text| #[trigger] vars.contains(v) implies of(v).contains(q[v]) by {
            if v != var {
                let m = choose|m: int| 0 <= m < vars.len() && vars[m] == v;
                assert(less[m] == v);
                assert(less.contains(v));
            } else {
                assert(of(var)[k] == q[v]);
            }
        }
    }
}

/// Which of some gives one of what they give.
pub(super) proof fn lemma_spread_from<A, B>(xs: Seq<A>, f: spec_fn(A) -> Seq<B>, i: int) -> (at: (
    int,
    int,
))
    requires
        0 <= i < spread(xs, f).len(),
    ensures
        0 <= at.0 < xs.len(),
        0 <= at.1 < f(xs[at.0]).len(),
        spread(xs, f)[i] == f(xs[at.0])[at.1],
    decreases xs.len(),
{
    if xs.len() == 0 {
        lemma_spread_none(xs, f);
        (0, 0)
    } else {
        let (less, x) = (xs.drop_last(), xs.last());
        assert(less.push(x) =~= xs);
        lemma_spread_push(less, x, f);
        if i < spread(less, f).len() {
            let at = lemma_spread_from(less, f, i);
            assert(less[at.0] == xs[at.0]);
            at
        } else {
            (xs.len() - 1, i - spread(less, f).len())
        }
    }
}

/// A pick with a row of each of two variables, whichever is given first.
pub(super) proof fn lemma_each_swap(p: Picks, a: Text, b: Text, xs: Seq<Bound>, ys: Seq<Bound>)
    requires
        a != b,
    ensures
        spread(with_each(a, xs)(p), with_each(b, ys)).to_multiset() == spread(
            with_each(b, ys)(p),
            with_each(a, xs),
        ).to_multiset(),
{
    let (fa, fb) = (with_each(a, xs), with_each(b, ys));
    let h = |x: Bound, y: Bound| seq![p.insert(a, x).insert(b, y)];
    lemma_spread_swap(xs, ys, h);
    let rows = |x: Bound| spread(ys, |y: Bound| h(x, y));
    let columns = |y: Bound| spread(xs, |x: Bound| h(x, y));
    let (ma, mb) = (|x: Bound| p.insert(a, x), |y: Bound| p.insert(b, y));
    lemma_each_of(xs, ma, fb);
    lemma_each_of(ys, mb, fa);
    assert(fa(p) =~= xs.map_values(ma));
    assert(fb(p) =~= ys.map_values(mb));
    assert forall|x: Bound| fb(p.insert(a, x)) == #[trigger] rows(x) by {
        let m = |y: Bound| p.insert(a, x).insert(b, y);
        lemma_ones(ys, m);
        lemma_spread_same(ys, |y: Bound| h(x, y), |y: Bound| seq![m(y)]);
        assert(fb(p.insert(a, x)) =~= ys.map_values(m));
    }
    assert forall|y: Bound| fa(p.insert(b, y)) == #[trigger] columns(y) by {
        let m = |x: Bound| p.insert(b, y).insert(a, x);
        lemma_ones(xs, m);
        assert(fa(p.insert(b, y)) =~= xs.map_values(m));
        let f = |x: Bound| h(x, y);
        let g = |x: Bound| seq![m(x)];
        assert forall|i: int| 0 <= i < xs.len() implies f(#[trigger] xs[i]) == g(xs[i]) by {
            let x = xs[i];
            assert(p.insert(a, x).insert(b, y) =~= p.insert(b, y).insert(a, x));
        }
        lemma_spread_same(xs, f, g);
    }
    let ga = |x: Bound| fb(p.insert(a, x));
    let gb = |y: Bound| fa(p.insert(b, y));
    assert forall|i: int| 0 <= i < xs.len() implies ga(#[trigger] xs[i]) == rows(xs[i]) by {}
    assert forall|i: int| 0 <= i < ys.len() implies gb(#[trigger] ys[i]) == columns(ys[i]) by {}
    lemma_spread_same(xs, ga, rows);
    lemma_spread_same(ys, gb, columns);
    lemma_spread_same(xs, ga, |x: Bound| fb(ma(x)));
    lemma_spread_same(ys, gb, |y: Bound| fa(mb(y)));
    assert(spread(fa(p), fb) == spread(xs, rows));
    assert(spread(fb(p), fa) == spread(ys, columns));
}

/// Which of two variables comes last makes no difference.
proof fn lemma_picks_swap(vars: Seq<Text>, a: Text, b: Text, of: spec_fn(Text) -> Seq<Bound>)
    requires
        a != b,
    ensures
        all_picks(vars.push(a).push(b), of).to_multiset() == all_picks(
            vars.push(b).push(a),
            of,
        ).to_multiset(),
{
    lemma_picks_push(vars.push(a), b, of);
    lemma_picks_push(vars, a, of);
    lemma_picks_push(vars.push(b), a, of);
    lemma_picks_push(vars, b, of);
    let before = all_picks(vars, of);
    let (fa, fb) = (with_each(a, of(a)), with_each(b, of(b)));
    lemma_spread_twice(before, fa, fb);
    lemma_spread_twice(before, fb, fa);
    let one = |p: Picks| spread(fa(p), fb);
    let two = |p: Picks| spread(fb(p), fa);
    assert forall|i: int| 0 <= i < before.len() implies one(#[trigger] before[i]).to_multiset()
        == two(before[i]).to_multiset() by {
        lemma_each_swap(before[i], a, b, of(a), of(b));
    }
    lemma_spread_alike(before, one, two);
}

/// What each of some, changed, gives.
proof fn lemma_each_of<A, B, C>(xs: Seq<A>, m: spec_fn(A) -> B, f: spec_fn(B) -> Seq<C>)
    ensures
        spread(xs.map_values(m), f) == spread(xs, |x: A| f(m(x))),
{
    assert(xs.map_values(m).map_values(f) =~= xs.map_values(|x: A| f(m(x))));
}

/// One for each.
pub(super) proof fn lemma_ones<A, B>(xs: Seq<A>, m: spec_fn(A) -> B)
    ensures
        spread(xs, |x: A| seq![m(x)]) == xs.map_values(m),
    decreases xs.len(),
{
    let f = |x: A| seq![m(x)];
    if xs.len() == 0 {
        lemma_spread_none(xs, f);
        assert(xs.map_values(m) =~= Seq::empty());
    } else {
        let (less, x) = (xs.drop_last(), xs.last());
        assert(less.push(x) =~= xs);
        lemma_ones(less, m);
        lemma_spread_push(less, x, f);
        assert(xs.map_values(m) =~= less.map_values(m) + seq![m(x)]);
    }
}

/// One variable may be taken out of its place and put last.
proof fn lemma_picks_last(a: Seq<Text>, v: Text, b: Seq<Text>, of: spec_fn(Text) -> Seq<Bound>)
    requires
        !b.contains(v),
    ensures
        all_picks(a.push(v) + b, of).to_multiset() == all_picks((a + b).push(v), of).to_multiset(),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a.push(v) + b =~= (a + b).push(v));
    } else {
        let (less, y) = (b.drop_last(), b.last());
        assert(b[b.len() - 1] == y);
        assert(!less.contains(v)) by {
            if less.contains(v) {
                let i = choose|i: int| 0 <= i < less.len() && less[i] == v;
                assert(b[i] == v);
            }
        }
        lemma_picks_last(a, v, less, of);
        assert(a.push(v) + b =~= (a.push(v) + less).push(y));
        assert((a + b).push(v) =~= (a + less).push(y).push(v));
        lemma_picks_push(a.push(v) + less, y, of);
        lemma_picks_push((a + less).push(v), y, of);
        lemma_spread_permuted(
            all_picks(a.push(v) + less, of),
            all_picks((a + less).push(v), of),
            with_each(y, of(y)),
        );
        lemma_picks_swap(a + less, v, y, of);
    }
}

/// In whatever order the variables come, the ways to give each a row are the same, as often.
pub(super) proof fn lemma_picks_permuted(
    vars: Seq<Text>,
    order: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
)
    requires
        vars.no_duplicates(),
        order.no_duplicates(),
        vars.to_set() == order.to_set(),
    ensures
        all_picks(vars, of).to_multiset() == all_picks(order, of).to_multiset(),
    decreases vars.len(),
{
    if vars.len() == 0 {
        if order.len() > 0 {
            assert(order.contains(order[0]));
            assert(order.to_set().contains(order[0]));
            assert(vars.contains(order[0]));
        }
        assert(vars =~= order);
    } else {
        let (less, v) = (vars.drop_last(), vars.last());
        assert(vars[vars.len() - 1] == v);
        assert(vars.to_set().contains(v));
        assert(order.contains(v));
        let j = choose|j: int| 0 <= j < order.len() && order[j] == v;
        let (a, b) = (order.take(j), order.skip(j + 1));
        assert(order =~= a.push(v) + b);
        assert(!b.contains(v)) by {
            if b.contains(v) {
                let i = choose|i: int| 0 <= i < b.len() && b[i] == v;
                assert(order[j + 1 + i] == v);
            }
        }
        lemma_picks_last(a, v, b, of);
        let rest = a + b;
        assert(rest.no_duplicates()) by {
            assert forall|x: int, y: int|
                0 <= x < rest.len() && 0 <= y < rest.len() && x != y implies rest[x] != rest[y] by {
                let i = if x < j {
                    x
                } else {
                    x + 1
                };
                let k = if y < j {
                    y
                } else {
                    y + 1
                };
                assert(rest[x] == order[i] && rest[y] == order[k]);
            }
        }
        assert(less.to_set() =~= rest.to_set()) by {
            assert forall|x: Text| less.to_set().contains(x) == rest.to_set().contains(x) by {
                if less.contains(x) {
                    let i = choose|i: int| 0 <= i < less.len() && less[i] == x;
                    assert(vars[i] == x && x != v);
                    assert(vars.to_set().contains(x));
                    assert(order.contains(x));
                    let k = choose|k: int| 0 <= k < order.len() && order[k] == x;
                    let m = if k < j {
                        k
                    } else {
                        k - 1
                    };
                    assert(rest[m] == x);
                }
                if rest.contains(x) {
                    let m = choose|m: int| 0 <= m < rest.len() && rest[m] == x;
                    let k = if m < j {
                        m
                    } else {
                        m + 1
                    };
                    assert(order[k] == x && k != j);
                    assert(order.to_set().contains(x));
                    assert(vars.contains(x));
                    let i = choose|i: int| 0 <= i < vars.len() && vars[i] == x;
                    assert(less[i] == x);
                }
            }
        }
        lemma_picks_permuted(less, rest, of);
        assert(less.push(v) =~= vars);
        lemma_picks_push(less, v, of);
        lemma_picks_push(rest, v, of);
        lemma_spread_permuted(all_picks(less, of), all_picks(rest, of), with_each(v, of(v)));
    }
}

// ---- Those that pass
/// What some picks are of the first so many variables.
pub(super) open spec fn narrowed(p: Picks, vars: Seq<Text>, n: int) -> Picks {
    p.restrict(vars.take(n).to_set())
}

/// Whether some picks pass the test of each of the first `n` variables with those before it.
pub(super) open spec fn passes_upto(
    vars: Seq<Text>,
    meets: spec_fn(int, Picks) -> bool,
    n: int,
) -> spec_fn(Picks) -> bool {
    |p: Picks| forall|k: int| 0 <= k < n ==> #[trigger] meets(k, narrowed(p, vars, k + 1))
}

/// The ways to give each of the first `n` variables a row that pass.
pub(super) open spec fn chosen(
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    meets: spec_fn(int, Picks) -> bool,
    n: int,
) -> Seq<Picks> {
    all_picks(vars.take(n), of).filter(passes_upto(vars, meets, n))
}

/// One pick with each row of a variable that it passes with.
pub(super) open spec fn with_those(
    var: Text,
    of: Seq<Bound>,
    meets: spec_fn(Picks) -> bool,
) -> spec_fn(Picks) -> Seq<Picks> {
    |p: Picks| of.filter(|b: Bound| meets(p.insert(var, b))).map_values(|b: Bound| p.insert(var, b))
}

/// Those of one variable more are those before it, each with the rows it passes with.
pub(super) proof fn lemma_chosen_step(
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    meets: spec_fn(int, Picks) -> bool,
    n: int,
)
    requires
        vars.no_duplicates(),
        0 <= n < vars.len(),
    ensures
        chosen(vars, of, meets, n + 1) == spread(
            chosen(vars, of, meets, n),
            with_those(vars[n], of(vars[n]), |p: Picks| meets(n, p)),
        ),
{
    let v = vars[n];
    let (few, more) = (vars.take(n), vars.take(n + 1));
    assert(few.push(v) =~= more);
    lemma_picks_push(few, v, of);
    let before = all_picks(few, of);
    let (was, is) = (passes_upto(vars, meets, n), passes_upto(vars, meets, n + 1));
    let last = |p: Picks| meets(n, p);
    let each = with_each(v, of(v));
    let those = with_those(v, of(v), last);
    lemma_spread_filter(before, each, is);
    let left = |p: Picks| each(p).filter(is);
    let some = |p: Picks|
        if was(p) {
            those(p)
        } else {
            Seq::empty()
        };
    assert(!few.contains(v)) by {
        if few.contains(v) {
            let i = choose|i: int| 0 <= i < few.len() && few[i] == v;
            assert(vars[i] == v);
        }
    }
    assert forall|i: int| 0 <= i < before.len() implies left(#[trigger] before[i]) == some(
        before[i],
    ) by {
        let p = before[i];
        lemma_picks_named(few, of, i);
        let put = |b: Bound| p.insert(v, b);
        assert forall|b: Bound| #[trigger] is(put(b)) == (was(p) && last(put(b))) by {
            let q = put(b);
            assert(narrowed(q, vars, n + 1) =~= q) by {
                assert forall|x: Text| #[trigger]
                    q.dom().contains(x) implies more.to_set().contains(x) by {
                    if x == v {
                        assert(more[n] == v);
                    } else {
                        assert(few.contains(x));
                        let i = choose|i: int| 0 <= i < few.len() && few[i] == x;
                        assert(more[i] == x);
                    }
                }
            }
            assert forall|k: int| 0 <= k < n implies narrowed(q, vars, k + 1)
                == #[trigger] narrowed(p, vars, k + 1) by {
                let some = vars.take(k + 1);
                assert(!some.contains(v)) by {
                    if some.contains(v) {
                        let i = choose|i: int| 0 <= i < some.len() && some[i] == v;
                        assert(vars[i] == v);
                    }
                }
                assert(narrowed(q, vars, k + 1) =~= narrowed(p, vars, k + 1));
            }
            if is(q) {
                assert(meets(n, narrowed(q, vars, n + 1)));
                assert forall|k: int| 0 <= k < n implies #[trigger] meets(
                    k,
                    narrowed(p, vars, k + 1),
                ) by {
                    assert(meets(k, narrowed(q, vars, k + 1)));
                }
            }
            if was(p) && last(q) {
                assert forall|k: int| 0 <= k < n + 1 implies #[trigger] meets(
                    k,
                    narrowed(q, vars, k + 1),
                ) by {
                    if k < n {
                        assert(meets(k, narrowed(p, vars, k + 1)));
                    }
                }
            }
        }
        opentide_semantics::algebra::seqs::lemma_filter_map(of(v), put, is);
        if was(p) {
            lemma_filter_same(of(v), |b: Bound| is(put(b)), |b: Bound| last(p.insert(v, b)));
            assert(left(p) == those(p));
        } else {
            lemma_filter_none(of(v), |b: Bound| is(put(b)));
            assert(left(p) =~= Seq::empty());
        }
    }
    lemma_spread_same(before, left, some);
    lemma_spread_some(before, was, some);
    let kept = before.filter(was);
    assert forall|i: int| 0 <= i < kept.len() implies some(#[trigger] kept[i]) == those(
        kept[i],
    ) by {
        before.lemma_filter_contains_rev(was, kept[i]);
    }
    lemma_spread_same(kept, some, those);
}

/// Two tests that say the same leave the same.
pub(super) proof fn lemma_filter_same<A>(xs: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < xs.len() ==> f(#[trigger] xs[i]) == g(xs[i]),
    ensures
        xs.filter(f) == xs.filter(g),
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() > 0 {
        let less = xs.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies f(#[trigger] less[i]) == g(less[i]) by {
            assert(less[i] == xs[i]);
        }
        lemma_filter_same(less, f, g);
        assert(f(xs[xs.len() - 1]) == g(xs[xs.len() - 1]));
    }
}

} // verus!
