//! The rows of a query of which one event may be absent, where it is joined last.
//!
//! What is proved ([`lemma_absent_rows`]): a left join of the rows of the events that have to be
//! there with those of the one that may be absent gives a row for each member of
//! `stages::events::joined`, as often and no other: beside each event that meets the rest, and
//! with none where no event does. That is the meaning's "a variable has no event only where
//! none joins" (`unextended`). A row's window is no part of a pick, as in `members`. Several
//! events that may be absent are in `absent_all`.
//!
//! Ghost only.

use opentide_semantics::algebra::seqs::{
    lemma_filter_map, lemma_filter_none, lemma_filter_permuted,
};
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;
use vstd::seq_lib::lemma_multiset_commutative;

use super::chosen::{
    all_picks, chosen, lemma_each_swap, lemma_filter_same, lemma_ones, lemma_picks_named,
    lemma_picks_permuted, lemma_picks_push, lemma_spread_add, lemma_spread_alike,
    lemma_spread_filter, lemma_spread_permuted, lemma_spread_push, lemma_spread_same,
    lemma_spread_some, lemma_spread_sum, lemma_spread_twice, passes_upto, spread, with_each,
    with_those,
};
use super::matched::{along, lemma_along_filter, matched};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx, Member, Picks, extends, joined, meeting, picks_of, unextended,
};
use super::meaning::stages::reads::variables;
use super::members::{
    each_holds, lemma_each_holds, lemma_meeting, lemma_picks_sifted, lemma_variables_once,
    member_of, options_of, sifted_of, stands,
};
use super::paired::{
    Link, inputs_told, joined_row, joins, joins_as, joint, lemma_link_table, lemma_met_matched,
    lemma_spine_rows, link_told, links_told, pass, spine, vars_of,
};
use crate::form::{Predicate, Term};
use crate::made::says_plan;
use crate::told::kept;
use crate::told::met::{alone, met, met_as};
use crate::told::pending::order::lemma_map_multiset;
use crate::told::rows::within;
use crate::words::JoinKind;
use opentide_semantics::words::Clash;

verus! {

/// Whether some picks may have none of a variable's rows.
pub(super) open spec fn lone(var: Text, of: Seq<Bound>, meets: spec_fn(Picks) -> bool) -> spec_fn(
    Picks,
) -> bool {
    |p: Picks| of.filter(|b: Bound| meets(p.insert(var, b))).len() == 0
}

/// Some picks with each row of a variable that they may have, and those that may have none.
pub(super) open spec fn with_or_without(
    before: Seq<Picks>,
    var: Text,
    of: Seq<Bound>,
    meets: spec_fn(Picks) -> bool,
) -> Seq<Picks> {
    spread(before, with_those(var, of, meets)) + before.filter(lone(var, of, meets))
}

/// The row of some picks beside that of one more variable's event, or alone.
pub(super) open spec fn left_row(
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    var: Text,
) -> spec_fn(Tuple, Picks) -> bool {
    |t: Tuple, q: Picks| joined_row(is_left, is_right, var)(t, q) || is_left(t, q)
}

/// Two lists of rows of things, one behind the other.
proof fn lemma_matched_add<A, B>(
    a: Seq<A>,
    b: Seq<A>,
    x: Seq<B>,
    y: Seq<B>,
    one: spec_fn(A, B) -> bool,
    other: spec_fn(A, B) -> bool,
    is: spec_fn(A, B) -> bool,
)
    requires
        matched(a, x, one),
        matched(b, y, other),
        forall|t: A, q: B| #[trigger] one(t, q) ==> is(t, q),
        forall|t: A, q: B| #[trigger] other(t, q) ==> is(t, q),
    ensures
        matched(a + b, x + y, is),
{
    let u = choose|u: Seq<B>| #[trigger] along(a, u, one) && u.to_multiset() == x.to_multiset();
    let v = choose|v: Seq<B>| #[trigger] along(b, v, other) && v.to_multiset() == y.to_multiset();
    lemma_multiset_commutative(u, v);
    lemma_multiset_commutative(x, y);
    assert forall|i: int| 0 <= i < (a + b).len() implies is(#[trigger] (a + b)[i], (u + v)[i]) by {
        if i < a.len() {
            assert(one(a[i], u[i]));
        } else {
            assert(other(b[i - a.len()], v[i - a.len()]));
        }
    }
    assert(along(a + b, u + v, is));
}

/// The rows of two tables that a left join gives, where whether a row passes is told of what the
/// rows stand for.
pub(super) proof fn lemma_met_left(
    a: Table,
    b: Table,
    passes: spec_fn(Record, Record) -> bool,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    before: Seq<Picks>,
    var: Text,
    of: Seq<Bound>,
    meets: spec_fn(Picks) -> bool,
)
    requires
        matched(a, before, is_left),
        matched(b, of, is_right),
        forall|t: Tuple, p: Picks, u: Tuple, c: Bound| #[trigger]
            is_left(t, p) && #[trigger] is_right(u, c) ==> passes(t.row, u.row) == meets(
                p.insert(var, c),
            ),
    ensures
        matched(
            met(a, b, passes, Clash::Left) + alone(a, b, passes),
            with_or_without(before, var, of, meets),
            left_row(is_left, is_right, var),
        ),
{
    let ys = choose|ys: Seq<Picks>| #[trigger]
        along(a, ys, is_left) && ys.to_multiset() == before.to_multiset();
    let zs = choose|zs: Seq<Bound>| #[trigger]
        along(b, zs, is_right) && zs.to_multiset() == of.to_multiset();
    lemma_met_matched(a, b, passes, is_left, is_right, ys, zs, before, var, of, meets);
    let none = lone(var, of, meets);
    let f = |t: Tuple| kept(b, |row: Record| passes(t.row, row)).len() == 0;
    assert forall|i: int| 0 <= i < a.len() implies f(#[trigger] a[i]) == none(ys[i]) by {
        let (t, q) = (a[i], ys[i]);
        assert(is_left(t, q));
        let left_of = |u: Tuple| passes(t.row, u.row);
        let right_of = |c: Bound| meets(q.insert(var, c));
        assert forall|n: int| 0 <= n < b.len() implies left_of(#[trigger] b[n]) == right_of(
            zs[n],
        ) by {
            assert(is_right(b[n], zs[n]));
        }
        lemma_along_filter(b, zs, is_right, left_of, right_of);
        let of_row = |row: Record| passes(t.row, row);
        lemma_filter_same(b, |one: Tuple| of_row(one.row), left_of);
        assert(kept(b, of_row) == b.filter(left_of));
        lemma_filter_permuted(zs, of, right_of);
        broadcast use vstd::seq_lib::group_to_multiset_ensures;

        assert(zs.filter(right_of).len() == zs.filter(right_of).to_multiset().len());
        assert(of.filter(right_of).len() == of.filter(right_of).to_multiset().len());
    }
    lemma_along_filter(a, ys, is_left, f, none);
    lemma_filter_permuted(ys, before, none);
    let by_row = |one: Record| kept(b, |row: Record| passes(one, row)).len() == 0;
    lemma_filter_same(a, |one: Tuple| by_row(one.row), f);
    assert(alone(a, b, passes) == a.filter(f));
    assert(matched(alone(a, b, passes), before.filter(none), is_left));
    lemma_matched_add(
        met(a, b, passes, Clash::Left),
        alone(a, b, passes),
        spread(before, with_those(var, of, meets)),
        before.filter(none),
        joined_row(is_left, is_right, var),
        is_left,
        left_row(is_left, is_right, var),
    );
}

/// The rows of a left join: each row of some picks beside each row of one variable more that
/// they may have, and alone where they may have none.
pub(super) proof fn lemma_left_rows(
    w: World,
    j: formal::Json,
    left: formal::Json,
    right: formal::Json,
    keys: Seq<(Term, Term)>,
    tests: Seq<Predicate>,
    p: means::Plan,
    at: Scope,
    s: Scope,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    before: Seq<Picks>,
    var: Text,
    of: Seq<Bound>,
    meets: spec_fn(Picks) -> bool,
)
    requires
        joins(j, JoinKind::Left, left, right, keys, tests),
        says_plan(j, p),
        within(at, s),
        link_told(w, keys, tests, s, is_left, is_right, var, meets),
        table(w, *p->Join_left, at.part(0)) matches Ok(rows) ==> matched(rows, before, is_left),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> matched(rows, of, is_right),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            with_or_without(before, var, of, meets),
            left_row(is_left, is_right, var),
        ),
{
    assert(joins_as(p, JoinKind::Left, left, right, keys, tests));
    if let (Ok(a), Ok(b)) = (
        table(w, *p->Join_left, at.part(0)),
        table(w, *p->Join_right, at.part(1)),
    ) {
        let ys = choose|ys: Seq<Picks>| #[trigger]
            along(a, ys, is_left) && ys.to_multiset() == before.to_multiset();
        let zs = choose|zs: Seq<Bound>| #[trigger]
            along(b, zs, is_right) && zs.to_multiset() == of.to_multiset();
        lemma_link_table(
            w,
            JoinKind::Left,
            j,
            left,
            right,
            keys,
            tests,
            p,
            at,
            s,
            is_left,
            is_right,
            a,
            b,
            ys,
            zs,
        );
        let passes = |l: Record, r: Record| pass(w, keys, tests, s, l, r);
        lemma_met_left(a, b, passes, is_left, is_right, before, var, of, meets);
    } else {
        opentide_semantics::equation::join_is(w, p, at);
    }
}

// ---- The members
/// One pick with each row of a variable, and without one.
pub(super) open spec fn with_and_without(var: Text, of: Seq<Bound>) -> spec_fn(Picks) -> Seq<
    Picks,
> {
    |p: Picks| with_each(var, of)(p) + seq![p]
}

/// The variables but one that is among them, and every way to give those a row, each with each
/// row of that one and without it: they are the ways to give all a row where it may lack one.
proof fn lemma_picks_lacking(vars: Seq<Text>, a: Text, of: spec_fn(Text) -> Seq<Bound>) -> (rest:
    Seq<Text>)
    requires
        vars.no_duplicates(),
        vars.contains(a),
    ensures
        rest.no_duplicates(),
        !rest.contains(a),
        rest.to_set() == vars.to_set().remove(a),
        picks_of(vars, of, set![a]).to_multiset() == spread(
            all_picks(rest, of),
            with_and_without(a, of(a)),
        ).to_multiset(),
    decreases vars.len(),
{
    let (less, v) = (vars.drop_last(), vars.last());
    assert(vars[vars.len() - 1] == v);
    assert(less.push(v) =~= vars);
    assert(!less.contains(v)) by {
        if less.contains(v) {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == v;
            assert(vars[i] == v);
        }
    }
    let before = picks_of(less, of, set![a]);
    let f = |p: Picks|
        of(v).map_values(|b: Bound| p.insert(v, b)) + if set![a].contains(v) {
            seq![p]
        } else {
            Seq::empty()
        };
    assert(picks_of(vars, of, set![a]) == spread(before, f));
    let both = with_and_without(a, of(a));
    lemma_set_push(less, v);
    if v == a {
        lemma_picks_without(less, a, of);
        lemma_spread_same(before, f, both);
        assert(less.to_set() =~= vars.to_set().remove(a));
        less
    } else {
        assert(less.contains(a)) by {
            let i = choose|i: int| 0 <= i < vars.len() && vars[i] == a;
            assert(less[i] == a);
        }
        let few = lemma_picks_lacking(less, a, of);
        let rest = few.push(v);
        lemma_set_push(few, v);
        assert(!few.contains(v)) by {
            if few.contains(v) {
                assert(few.to_set().contains(v));
                assert(less.to_set().contains(v));
            }
        }
        assert(rest.to_set() =~= vars.to_set().remove(a));
        assert(!rest.contains(a)) by {
            assert(!rest.to_set().contains(a));
        }
        let each = with_each(v, of(v));
        assert forall|i: int| 0 <= i < before.len() implies f(#[trigger] before[i]) == each(
            before[i],
        ) by {
            assert(f(before[i]) =~= each(before[i]));
        }
        lemma_spread_same(before, f, each);
        let base = all_picks(few, of);
        lemma_spread_permuted(before, spread(base, both), each);
        lemma_spread_twice(base, both, each);
        lemma_picks_push(few, v, of);
        lemma_spread_twice(base, each, both);
        let one = |p: Picks| spread(both(p), each);
        let two = |p: Picks| spread(each(p), both);
        assert forall|i: int| 0 <= i < base.len() implies one(#[trigger] base[i]).to_multiset()
            == two(base[i]).to_multiset() by {
            let p = base[i];
            let given = with_each(a, of(a));
            // First the one that may lack a row, then the other.
            lemma_spread_add(given(p), seq![p], each);
            lemma_single(p, each);
            // And the other way round.
            let same = |q: Picks| q;
            let ones = |q: Picks| seq![same(q)];
            lemma_spread_sum(each(p), given, ones);
            lemma_ones(each(p), same);
            assert(each(p).map_values(same) =~= each(p));
            let sum = |q: Picks| given(q) + ones(q);
            lemma_spread_same(each(p), both, sum);
            lemma_each_swap(p, a, v, of(a), of(v));
            lemma_multiset_commutative(spread(given(p), each), each(p));
            lemma_multiset_commutative(spread(each(p), given), each(p));
        }
        lemma_spread_alike(base, one, two);
        rest
    }
}

/// What one thing gives.
pub(super) proof fn lemma_single<A, B>(x: A, f: spec_fn(A) -> Seq<B>)
    ensures
        spread(seq![x], f) == f(x),
{
    let none = Seq::<A>::empty();
    super::chosen::lemma_spread_none(none, f);
    lemma_spread_push(none, x, f);
    assert(none.push(x) =~= seq![x]);
    assert(Seq::<B>::empty() + f(x) =~= f(x));
}

/// The names with one more.
pub(super) proof fn lemma_set_push(names: Seq<Text>, v: Text)
    ensures
        names.push(v).to_set() == names.to_set().insert(v),
{
    let all = names.push(v);
    assert forall|x: Text| #[trigger]
        all.to_set().contains(x) == names.to_set().insert(v).contains(x) by {
        if names.contains(x) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == x;
            assert(all[i] == x);
        }
        assert(all[names.len() as int] == v);
        if all.contains(x) && x != v {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == x;
            assert(names[i] == x);
        }
    }
    assert(all.to_set() =~= names.to_set().insert(v));
}

/// Variables that all have to have a row.
proof fn lemma_picks_without(vars: Seq<Text>, a: Text, of: spec_fn(Text) -> Seq<Bound>)
    requires
        !vars.contains(a),
    ensures
        picks_of(vars, of, set![a]) == all_picks(vars, of),
    decreases vars.len(),
{
    if vars.len() > 0 {
        let (less, v) = (vars.drop_last(), vars.last());
        assert(vars[vars.len() - 1] == v);
        assert(!less.contains(a)) by {
            if less.contains(a) {
                let i = choose|i: int| 0 <= i < less.len() && less[i] == a;
                assert(vars[i] == a);
            }
        }
        lemma_picks_without(less, a, of);
        lemma_picks_push(less, v, of);
        assert(less.push(v) =~= vars);
        let f = |p: Picks|
            of(v).map_values(|b: Bound| p.insert(v, b)) + if set![a].contains(v) {
                seq![p]
            } else {
                Seq::empty()
            };
        let g = with_each(v, of(v));
        let before = all_picks(less, of);
        assert forall|i: int| 0 <= i < before.len() implies f(#[trigger] before[i]) == g(
            before[i],
        ) by {
            assert(f(before[i]) =~= g(before[i]));
        }
        lemma_spread_same(before, f, g);
        assert(picks_of(vars, of, set![a]) == before.map_values(f).flatten());
    }
}

/// Which members stand alone says nothing of their order.
pub(super) proof fn lemma_unextended_permuted(xs: Seq<Member>, ys: Seq<Member>)
    requires
        xs.to_multiset() == ys.to_multiset(),
    ensures
        unextended(xs).to_multiset() == unextended(ys).to_multiset(),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let f = |m: Member| !exists|i: int| 0 <= i < xs.len() && extends(#[trigger] xs[i], m);
    let g = |m: Member| !exists|i: int| 0 <= i < ys.len() && extends(#[trigger] ys[i], m);
    assert forall|x: Member| xs.contains(x) == ys.contains(x) by {
        assert(xs.contains(x) <==> xs.to_multiset().count(x) > 0);
        assert(ys.contains(x) <==> ys.to_multiset().count(x) > 0);
    }
    assert forall|m: Member| #[trigger] f(m) == g(m) by {
        if !f(m) {
            let i = choose|i: int| 0 <= i < xs.len() && extends(#[trigger] xs[i], m);
            assert(ys.contains(xs[i]));
            let k = choose|k: int| 0 <= k < ys.len() && ys[k] == xs[i];
            assert(extends(ys[k], m));
        }
        if !g(m) {
            let i = choose|i: int| 0 <= i < ys.len() && extends(#[trigger] ys[i], m);
            assert(xs.contains(ys[i]));
            let k = choose|k: int| 0 <= k < xs.len() && xs[k] == ys[i];
            assert(extends(xs[k], m));
        }
    }
    assert(f =~= g);
    lemma_filter_permuted(xs, ys, f);
}

/// Whether a pick is good and no other extends it.
pub(super) open spec fn stays(
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
) -> spec_fn(Picks) -> bool {
    |q: Picks| good(q) && (q.dom().contains(a) || lone(a, of, with_a)(q))
}

/// The rows that a good pick may have.
spec fn beside(
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
) -> spec_fn(Picks) -> Seq<Picks> {
    |p: Picks|
        if good(p) {
            with_those(a, of, with_a)(p)
        } else {
            Seq::empty()
        }
}

/// Whether a pick is good and may have none.
spec fn lonely(
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
) -> spec_fn(Picks) -> bool {
    |p: Picks| good(p) && lone(a, of, with_a)(p)
}

/// A good pick that may have none, alone.
spec fn bare(
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
) -> spec_fn(Picks) -> Seq<Picks> {
    |p: Picks|
        if lonely(a, of, good, with_a)(p) {
            seq![p]
        } else {
            Seq::empty()
        }
}

/// Whether a pick with a row is good where it is so without, and the two go together.
pub(super) open spec fn goes_with(
    base: Seq<Picks>,
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
) -> bool {
    forall|i: int, n: int|
        #![trigger base[i], of[n]]
        0 <= i < base.len() && 0 <= n < of.len() ==> good(base[i].insert(a, of[n])) == (good(
            base[i],
        ) && with_a(base[i].insert(a, of[n])))
}

/// Of the picks with and without a row of one variable that are good, those that no other
/// extends: all that have a row, and of the others those that are good with no row.
#[verifier::spinoff_prover]
proof fn lemma_most(
    ctx: Ctx,
    base: Seq<Picks>,
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
)
    requires
        forall|i: int| 0 <= i < base.len() ==> !(#[trigger] base[i]).dom().contains(a),
        forall|i: int, k: int|
            0 <= i < base.len() && 0 <= k < base.len() ==> (#[trigger] base[i]).dom() == (
            #[trigger] base[k]).dom(),
        goes_with(base, a, of, good, with_a),
    ensures
        unextended(
            spread(base, with_and_without(a, of)).filter(good).map_values(
                |p: Picks| member_of(ctx, p),
            ),
        ).to_multiset() == with_or_without(base.filter(good), a, of, with_a).map_values(
            |p: Picks| member_of(ctx, p),
        ).to_multiset(),
{
    let make = |p: Picks| member_of(ctx, p);
    let all = spread(base, with_and_without(a, of));
    let some = all.filter(good);
    let members = some.map_values(make);
    let top = |m: Member|
        !exists|i: int| 0 <= i < members.len() && extends(#[trigger] members[i], m);
    let last = |p: Picks| p.dom().contains(a) || lone(a, of, with_a)(p);
    lemma_filter_map(some, make, top);
    let above = |p: Picks| top(make(p));
    assert forall|i: int| 0 <= i < some.len() implies above(#[trigger] some[i]) == last(
        some[i],
    ) by {
        lemma_top(ctx, base, a, of, good, with_a, i);
    }
    lemma_filter_same(some, above, last);
    super::sifted::lemma_kept_twice(all, good, last, stays(a, of, good, with_a));
    assert(unextended(members) == members.filter(top));
    lemma_most_picks(base, a, of, good, with_a);
    lemma_map_multiset(
        all.filter(stays(a, of, good, with_a)),
        with_or_without(base.filter(good), a, of, with_a),
        make,
    );
}

/// Those picks, as the joins give them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_most_picks(
    base: Seq<Picks>,
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
)
    requires
        forall|i: int| 0 <= i < base.len() ==> !(#[trigger] base[i]).dom().contains(a),
        goes_with(base, a, of, good, with_a),
    ensures
        spread(base, with_and_without(a, of)).filter(stays(a, of, good, with_a)).to_multiset()
            == with_or_without(base.filter(good), a, of, with_a).to_multiset(),
{
    let both = with_and_without(a, of);
    let keep = stays(a, of, good, with_a);
    let (f, g) = (beside(a, of, good, with_a), bare(a, of, good, with_a));
    lemma_spread_filter(base, both, keep);
    let left = |p: Picks| both(p).filter(keep);
    let sum = |p: Picks| f(p) + g(p);
    assert forall|i: int| 0 <= i < base.len() implies left(#[trigger] base[i]) == sum(base[i]) by {
        assert forall|n: int| 0 <= n < of.len() implies good(base[i].insert(a, #[trigger] of[n]))
            == (good(base[i]) && with_a(base[i].insert(a, of[n]))) by {}
        lemma_one_pick(base[i], a, of, good, with_a);
    }
    lemma_spread_same(base, left, sum);
    lemma_spread_sum(base, f, g);
    lemma_beside_all(base, a, of, good, with_a);
    lemma_bare_all(base, a, of, good, with_a);
}

/// The rows that the good picks may have.
proof fn lemma_beside_all(
    base: Seq<Picks>,
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
)
    ensures
        spread(base, beside(a, of, good, with_a)) == spread(
            base.filter(good),
            with_those(a, of, with_a),
        ),
{
    let f = beside(a, of, good, with_a);
    lemma_spread_some(base, good, f);
    let some = base.filter(good);
    let g = with_those(a, of, with_a);
    assert forall|i: int| 0 <= i < some.len() implies f(#[trigger] some[i]) == g(some[i]) by {
        some_good(base, good, i);
    }
    lemma_spread_same(some, f, g);
}

/// The good picks that may have none.
proof fn lemma_bare_all(
    base: Seq<Picks>,
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
)
    ensures
        spread(base, bare(a, of, good, with_a)) == base.filter(good).filter(lone(a, of, with_a)),
{
    let f = bare(a, of, good, with_a);
    let keep = lonely(a, of, good, with_a);
    super::sifted::lemma_kept_twice(base, good, lone(a, of, with_a), keep);
    lemma_spread_some(base, keep, f);
    let some = base.filter(keep);
    let same = |p: Picks| p;
    let g = |p: Picks| seq![same(p)];
    assert forall|i: int| 0 <= i < some.len() implies f(#[trigger] some[i]) == g(some[i]) by {
        some_good(base, keep, i);
    }
    lemma_spread_same(some, f, g);
    lemma_ones(some, same);
    assert(some.map_values(same) =~= some);
}

/// What is left of one pick with and without a row.
proof fn lemma_one_pick(
    p: Picks,
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
)
    requires
        !p.dom().contains(a),
        forall|n: int|
            0 <= n < of.len() ==> good(p.insert(a, #[trigger] of[n])) == (good(p) && with_a(
                p.insert(a, of[n]),
            )),
    ensures
        with_and_without(a, of)(p).filter(stays(a, of, good, with_a)) == beside(
            a,
            of,
            good,
            with_a,
        )(p) + bare(a, of, good, with_a)(p),
{
    let f = stays(a, of, good, with_a);
    let put = |b: Bound| p.insert(a, b);
    let many = of.map_values(put);
    assert(with_each(a, of)(p) =~= many);
    Seq::filter_distributes_over_add(many, seq![p], f);
    lemma_filter_map(of, put, f);
    let meets = |b: Bound| with_a(p.insert(a, b));
    let passes = |b: Bound| f(put(b));
    if good(p) {
        lemma_filter_same(of, passes, meets);
        assert(with_those(a, of, with_a)(p) =~= of.filter(meets).map_values(put));
    } else {
        let no = |b: Bound| false;
        lemma_filter_same(of, passes, no);
        lemma_filter_none(of, no);
        assert(Seq::<Bound>::empty().map_values(put) =~= Seq::empty());
    }
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![p].drop_last() =~= Seq::empty());
    assert(Seq::<Picks>::empty().push(p) =~= seq![p]);
}

/// Whether another member extends one: only where it has no row and is good with one.
proof fn lemma_top(
    ctx: Ctx,
    base: Seq<Picks>,
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
    i: int,
)
    requires
        forall|i: int| 0 <= i < base.len() ==> !(#[trigger] base[i]).dom().contains(a),
        forall|i: int, k: int|
            0 <= i < base.len() && 0 <= k < base.len() ==> (#[trigger] base[i]).dom() == (
            #[trigger] base[k]).dom(),
        goes_with(base, a, of, good, with_a),
        0 <= i < spread(base, with_and_without(a, of)).filter(good).len(),
    ensures
        ({
            let some = spread(base, with_and_without(a, of)).filter(good);
            let members = some.map_values(|p: Picks| member_of(ctx, p));
            (exists|k: int|
                0 <= k < members.len() && extends(#[trigger] members[k], member_of(ctx, some[i])))
                == !(some[i].dom().contains(a) || lone(a, of, with_a)(some[i]))
        }),
{
    let both = with_and_without(a, of);
    let all = spread(base, both);
    let some = all.filter(good);
    let members = some.map_values(|p: Picks| member_of(ctx, p));
    let q = some[i];
    let from = lemma_has_from(base, a, of, good, i);
    let p = base[from];
    let meets = |b: Bound| with_a(q.insert(a, b));
    if exists|k: int| 0 <= k < members.len() && extends(#[trigger] members[k], member_of(ctx, q)) {
        let k = choose|k: int|
            0 <= k < members.len() && extends(#[trigger] members[k], member_of(ctx, q));
        let big = some[k];
        assert(members[k] == member_of(ctx, big));
        let v = choose|v: Text|
            !q.contains_key(v) && #[trigger] big.contains_key(v) && big.remove(v) == q;
        let far = lemma_has_from(base, a, of, good, k);
        assert(base[far].dom() == p.dom());
        assert(big.dom().contains(v) && !q.dom().contains(v));
        assert(v == a);
        assert(!q.dom().contains(a));
        let n = choose|n: int| 0 <= n < of.len() && big == base[far].insert(a, #[trigger] of[n]);
        assert(big.remove(a) =~= base[far]);
        assert(q == base[far]);
        assert(good(base[far].insert(a, of[n])));
        assert(meets(of[n]));
        opentide_semantics::algebra::seqs::lemma_filter_has(of, meets, of[n]);
        assert(of.contains(of[n]));
        assert(of.filter(meets).contains(of[n]));
        assert(!lone(a, of, with_a)(q));
    }
    if !q.dom().contains(a) && !lone(a, of, with_a)(q) {
        assert(q == p);
        let left = of.filter(meets);
        assert(left.len() > 0);
        assert(left.contains(left[0]));
        opentide_semantics::algebra::seqs::lemma_filter_has(of, meets, left[0]);
        let n = choose|n: int| 0 <= n < of.len() && of[n] == left[0];
        let big = p.insert(a, of[n]);
        some_good(all, good, i);
        assert(good(big));
        let given = both(p);
        assert(given[n] == big);
        assert(given.contains(big));
        super::spans::lemma_spread_has(base, both, big);
        opentide_semantics::algebra::seqs::lemma_filter_has(all, good, big);
        let k = choose|k: int| 0 <= k < some.len() && some[k] == big;
        assert(big.remove(a) =~= p);
        assert(big.contains_key(a));
        assert(members[k].picks == big);
        assert(extends(members[k], member_of(ctx, q)));
    }
}

/// What a filter leaves passes.
proof fn some_good(all: Seq<Picks>, good: spec_fn(Picks) -> bool, i: int)
    requires
        0 <= i < all.filter(good).len(),
    ensures
        good(all.filter(good)[i]),
        all.contains(all.filter(good)[i]),
{
    assert(all.filter(good).contains(all.filter(good)[i]));
    opentide_semantics::algebra::seqs::lemma_filter_has(all, good, all.filter(good)[i]);
}

/// The pick that one with or without a row is made of.
proof fn lemma_has_from(
    base: Seq<Picks>,
    a: Text,
    of: Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    i: int,
) -> (from: int)
    requires
        0 <= i < spread(base, with_and_without(a, of)).filter(good).len(),
    ensures
        0 <= from < base.len(),
        ({
            let q = spread(base, with_and_without(a, of)).filter(good)[i];
            q == base[from] || exists|n: int|
                0 <= n < of.len() && q == base[from].insert(a, #[trigger] of[n])
        }),
{
    let both = with_and_without(a, of);
    let all = spread(base, both);
    let q = all.filter(good)[i];
    some_good(all, good, i);
    super::spans::lemma_spread_has(base, both, q);
    let from = choose|k: int| 0 <= k < base.len() && both(#[trigger] base[k]).contains(q);
    let given = both(base[from]);
    let n = choose|n: int| 0 <= n < given.len() && given[n] == q;
    if n < of.len() {
        assert(q == base[from].insert(a, of[n]));
    }
    from
}

/// The rows of a variable that its filters leave, of which the test of its join holds, are those
/// of which both do.
pub(super) proof fn lemma_left_of(
    p: Picks,
    a: Text,
    of: Seq<Bound>,
    hold: spec_fn(Text, Bound) -> bool,
    with_a: spec_fn(Picks) -> bool,
    last: spec_fn(Picks) -> bool,
)
    requires
        forall|q: Picks| #[trigger] last(q) == (hold(a, q[a]) && with_a(q)),
    ensures
        ({
            let left = of.filter(|b: Bound| hold(a, b));
            &&& with_those(a, of, last)(p) == with_those(a, left, with_a)(p)
            &&& lone(a, of, last)(p) == lone(a, left, with_a)(p)
        }),
{
    let (f, g, both) = (
        |b: Bound| hold(a, b),
        |b: Bound| with_a(p.insert(a, b)),
        |b: Bound| last(p.insert(a, b)),
    );
    assert forall|i: int| 0 <= i < of.len() implies both(#[trigger] of[i]) == (f(of[i]) && g(
        of[i],
    )) by {
        assert(p.insert(a, of[i])[a] == of[i]);
    }
    super::sifted::lemma_kept_twice(of, f, g, both);
}

/// The members of a query of which one variable may have no event: those of the others that
/// stand, with each row of it that stands with them, and without one where none does.
///
/// `hold` says of a row whether the filters of its variable hold, and `meets` and `with_a` of
/// some picks whether the keys and tests of the last one's join do.
pub(super) proof fn lemma_absent_members(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    order: Seq<Text>,
    a: Text,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
)
    requires
        may_lack(ctx.query) == set![a],
        variables(ctx.query).contains(a),
        groups_read(ctx.query).len() == 0,
        order.no_duplicates(),
        order.to_set() == variables(ctx.query).to_set().remove(a),
        forall|p: Picks| #[trigger]
            all_picks(order, options_of(ctx, keep)).contains(p) ==> (each_holds(order, hold)(p)
                && passes_upto(order, meets, order.len() as int)(p)) == stands(
                ctx,
                member_of(ctx, p),
            ),
        forall|p: Picks, n: int|
            #![trigger all_picks(order, options_of(ctx, keep)).contains(p), options_of(ctx, keep)(a)[n]]
            all_picks(order, options_of(ctx, keep)).contains(p) && 0 <= n < options_of(ctx, keep)(
                a,
            ).len() ==> {
                let b = options_of(ctx, keep)(a)[n];
                stands(ctx, member_of(ctx, p.insert(a, b))) == (stands(ctx, member_of(ctx, p))
                    && hold(a, b) && with_a(p.insert(a, b)))
            },
    ensures
        joined(ctx, keep).to_multiset() == with_or_without(
            chosen(order, sifted_of(options_of(ctx, keep), hold), meets, order.len() as int),
            a,
            sifted_of(options_of(ctx, keep), hold)(a),
            with_a,
        ).map_values(|p: Picks| member_of(ctx, p)).to_multiset(),
{
    let of = options_of(ctx, keep);
    let vars = variables(ctx.query);
    let make = |p: Picks| member_of(ctx, p);
    let good = |p: Picks| stands(ctx, member_of(ctx, p));
    let n = order.len() as int;
    lemma_variables_once(ctx);
    let all = picks_of(vars, of, may_lack(ctx.query));
    lemma_meeting(ctx, all);
    let rest = lemma_picks_lacking(vars, a, of);
    lemma_picks_permuted(rest, order, of);
    let base = all_picks(order, of);
    let both = with_and_without(a, of(a));
    lemma_spread_permuted(all_picks(rest, of), base, both);
    let wide = spread(base, both);
    lemma_filter_permuted(all, wide, good);
    lemma_map_multiset(all.filter(good), wide.filter(good), make);
    lemma_unextended_permuted(
        all.filter(good).map_values(make),
        wide.filter(good).map_values(make),
    );
    // The filters of the last variable are part of what its join asks.
    let last = |p: Picks| hold(a, p[a]) && with_a(p);
    assert(!order.to_set().contains(a));
    assert forall|i: int| 0 <= i < base.len() implies !(#[trigger] base[i]).dom().contains(a)
        && base[i].dom() == order.to_set() by {
        lemma_picks_named(order, of, i);
    }
    assert forall|i: int, k: int|
        #![trigger base[i], of(a)[k]]
        0 <= i < base.len() && 0 <= k < of(a).len() implies good(base[i].insert(a, of(a)[k])) == (
    good(base[i]) && last(base[i].insert(a, of(a)[k]))) by {
        assert(base.contains(base[i]));
        assert(base[i].insert(a, of(a)[k])[a] == of(a)[k]);
    }
    lemma_most(ctx, base, a, of(a), good, last);
    // The picks of the others that stand.
    let own = |k: int, p: Picks| hold(order[k], p[order[k]]);
    let (first, second) = (passes_upto(order, own, n), passes_upto(order, meets, n));
    lemma_picks_sifted(order, of, hold, n);
    assert(order.take(n) =~= order);
    super::sifted::lemma_kept_twice(base, first, second, |p: Picks| first(p) && second(p));
    assert forall|i: int| 0 <= i < base.len() implies (first(#[trigger] base[i]) && second(base[i]))
        == good(base[i]) by {
        lemma_each_holds(order, of, hold, i);
        assert(base.contains(base[i]));
    }
    lemma_filter_same(base, |p: Picks| first(p) && second(p), good);
    let few = base.filter(good);
    assert(chosen(order, sifted_of(of, hold), meets, n) == few);
    // And the rows of the last that its filters leave.
    let left = sifted_of(of, hold)(a);
    let (f, g) = (with_those(a, of(a), last), with_those(a, left, with_a));
    assert forall|i: int| 0 <= i < few.len() implies f(#[trigger] few[i]) == g(few[i]) by {
        lemma_left_of(few[i], a, of(a), hold, with_a, last);
        assert(left =~= of(a).filter(|b: Bound| hold(a, b)));
    }
    lemma_spread_same(few, f, g);
    let (x, y) = (lone(a, of(a), last), lone(a, left, with_a));
    assert forall|i: int| 0 <= i < few.len() implies x(#[trigger] few[i]) == y(few[i]) by {
        lemma_left_of(few[i], a, of(a), hold, with_a, last);
        assert(left =~= of(a).filter(|b: Bound| hold(a, b)));
    }
    lemma_filter_same(few, x, y);
}

/// Whether a row is that of a member of which one variable may have no event.
pub(super) open spec fn row_of_most(
    ctx: Ctx,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    a: Text,
) -> spec_fn(Tuple, Member) -> bool {
    |t: Tuple, m: Member| left_row(is_left, is_right, a)(t, m.picks) && m == member_of(ctx, m.picks)
}

/// The rows of a query of which one variable may have no event, where that is joined last: they
/// are the members of `joined`, one for each, as often. The premises are those of
/// [`lemma_spine_rows`] for the joins of the others, those of [`lemma_left_rows`] for the last,
/// and those of [`lemma_absent_members`].
pub(super) proof fn lemma_absent_rows(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    links: Seq<Link>,
    last: Link,
    m: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    with_a: spec_fn(Picks) -> bool,
)
    requires
        may_lack(ctx.query) == set![last.var],
        variables(ctx.query).contains(last.var),
        groups_read(ctx.query).len() == 0,
        links.len() > 0,
        vars_of(links).no_duplicates(),
        vars_of(links).to_set() == variables(ctx.query).to_set().remove(last.var),
        spine(m, links, links.len() as int),
        joins(j, JoinKind::Left, m, last.plan, last.keys, last.tests),
        says_plan(j, p),
        within(at, s),
        inputs_told(w, links, s, sifted_of(options_of(ctx, keep), hold), own),
        links_told(w, links, s, own, meets),
        forall|q: Picks| #[trigger] meets(0, q),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> matched(
            rows,
            sifted_of(options_of(ctx, keep), hold)(last.var),
            is_right,
        ),
        link_told(
            w,
            last.keys,
            last.tests,
            s,
            joint(vars_of(links), own, links.len() as int),
            is_right,
            last.var,
            with_a,
        ),
        forall|q: Picks| #[trigger]
            all_picks(vars_of(links), options_of(ctx, keep)).contains(q) ==> (each_holds(
                vars_of(links),
                hold,
            )(q) && passes_upto(vars_of(links), meets, links.len() as int)(q)) == stands(
                ctx,
                member_of(ctx, q),
            ),
        forall|q: Picks, n: int|
            #![trigger all_picks(vars_of(links), options_of(ctx, keep)).contains(q), options_of(ctx, keep)(last.var)[n]]
            all_picks(vars_of(links), options_of(ctx, keep)).contains(q) && 0 <= n < options_of(
                ctx,
                keep,
            )(last.var).len() ==> {
                let b = options_of(ctx, keep)(last.var)[n];
                stands(ctx, member_of(ctx, q.insert(last.var, b))) == (stands(
                    ctx,
                    member_of(ctx, q),
                ) && hold(last.var, b) && with_a(q.insert(last.var, b)))
            },
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_most(ctx, joint(vars_of(links), own, links.len() as int), is_right, last.var),
        ),
{
    let vars = vars_of(links);
    let n = links.len() as int;
    let of = sifted_of(options_of(ctx, keep), hold);
    let is_left = joint(vars, own, n);
    let a = last.var;
    assert(joins_as(p, JoinKind::Left, m, last.plan, last.keys, last.tests));
    lemma_spine_rows(w, links, n, m, *p->Join_left, at.part(0), s, of, own, meets);
    let before = chosen(vars, of, meets, n);
    lemma_left_rows(
        w,
        j,
        m,
        last.plan,
        last.keys,
        last.tests,
        p,
        at,
        s,
        is_left,
        is_right,
        before,
        a,
        of(a),
        with_a,
    );
    lemma_absent_members(ctx, keep, vars, a, hold, meets, with_a);
    if let Ok(rows) = table(w, p, at) {
        let picks = with_or_without(before, a, of(a), with_a);
        let is = left_row(is_left, is_right, a);
        let ps = choose|ps: Seq<Picks>| #[trigger]
            along(rows, ps, is) && ps.to_multiset() == picks.to_multiset();
        let make = |p: Picks| member_of(ctx, p);
        let ms = ps.map_values(make);
        let full = row_of_most(ctx, is_left, is_right, a);
        assert forall|i: int| 0 <= i < rows.len() implies full(#[trigger] rows[i], ms[i]) by {
            assert(is(rows[i], ps[i]));
        }
        assert(along(rows, ms, full));
        lemma_map_multiset(ps, picks, make);
    }
}

} // verus!
