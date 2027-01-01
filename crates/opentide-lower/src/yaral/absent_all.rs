//! The rows of a query of which several events may be absent, each joined to those that have to
//! be there.
//!
//! What is proved ([`lemma_several_rows`]): a left join for each event that may be absent, one
//! over the other, each with the zeros of its event above it, and all over the joins of the events
//! that have to be there, give a row for each member of `stages::events::joined`, as often and no
//! other. Each of those events is there beside the others or not by itself: with each of its rows
//! that meets the events that have to be there, and with none where no row does. So two of the one
//! and three of the other are six rows, and none of the one leaves the three. That none of them is
//! asked anything of another is a premise ([`is_free`], [`is_by_itself`]).
//!
//! With a window in `match` the same holds of the rows of each window ([`lemma_several_inside`]):
//! an event that meets one of another window only is absent in this one.
//!
//! That the lowering gives such joins is said by `yaral::lacked`, and that their keys and tests
//! hold where the lines do by `yaral::lefts` and `yaral::together`. Not said: events that may be
//! absent and are joined with one another.
//!
//! Ghost only.

use opentide_semantics::algebra::seqs::{
    lemma_filter_has, lemma_filter_map, lemma_filter_permuted,
};
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, holds, one, over, value_at};
use opentide_semantics::words::Clash;
use vstd::prelude::*;
use vstd::seq_lib::lemma_multiset_commutative;

use super::absent_rows::{
    goes_with, left_row, lemma_left_of, lemma_met_left, lemma_most_picks, lemma_set_push,
    lemma_single, lemma_unextended_permuted, lone, stays, with_and_without, with_or_without,
};
use super::by_window::{each_is, lemma_met_filter, lemma_met_from, lemma_some_along};
use super::carried::above;
use super::chosen::{
    all_picks, chosen, lemma_each_swap, lemma_filter_same, lemma_ones, lemma_picks_named,
    lemma_picks_permuted, lemma_spread_add, lemma_spread_alike, lemma_spread_permuted,
    lemma_spread_same, lemma_spread_sum, lemma_spread_twice, passes_upto, spread, with_each,
    with_those,
};
use super::fields::Input;
use super::matched::{along, lemma_along_filter, matched};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx, Member, Picks, extends, joined, picks_of, unextended,
};
use super::meaning::stages::reads::variables;
use super::members::{
    each_holds, lemma_each_holds, lemma_meeting, lemma_picks_sifted, lemma_variables_once,
    member_of, options_of, sifted_of, stands,
};
use super::paired::{
    Link, inputs_told, joined_row, joins, joins_as, joint, lemma_link_table, lemma_spine_rows,
    link_tells, link_told, links_told, pass, spine, vars_of,
};
use super::plans::{are_zeroed, has_name, is_zeroed, reads_zero, zeros_set};
use super::spans::lemma_spread_has;
use super::steps::{is_step, lemma_set_read, nothing, set_members};
use crate::form::{Term, Value as _};
use crate::made::{plainly, says_plan, says_term};
use crate::told::met::{alone, as_one, met};
use crate::told::pending::order::lemma_map_multiset;
use crate::told::rows::lemma_map_tells;
use crate::told::rows::within;
use crate::told::{gives, kept, lemma_plain_gives, worth};
use crate::words::JoinKind;

verus! {

// ---- The picks
/// Some picks, each with each row of the first `n` variables and without.
pub(super) open spec fn widened(
    base: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    n: int,
) -> Seq<Picks>
    decreases n,
{
    if n <= 0 {
        base
    } else {
        spread(widened(base, vars, of, n - 1), with_and_without(vars[n - 1], of(vars[n - 1])))
    }
}

/// Whether some picks are good, and have a row of each of the first `n` variables that has one
/// for them.
pub(super) open spec fn fullest(
    good: spec_fn(Picks) -> bool,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
    n: int,
) -> spec_fn(Picks) -> bool
    decreases n,
{
    if n <= 0 {
        good
    } else {
        stays(
            vars[n - 1],
            of(vars[n - 1]),
            fullest(good, vars, of, with, n - 1),
            |p: Picks| with(n - 1, p),
        )
    }
}

/// Some picks with each row of each of the first `n` variables that they may have, and without
/// one where they may have none: what left joins give, one after another.
pub(super) open spec fn left_picks(
    before: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
    n: int,
) -> Seq<Picks>
    decreases n,
{
    if n <= 0 {
        before
    } else {
        with_or_without(
            left_picks(before, vars, of, with, n - 1),
            vars[n - 1],
            of(vars[n - 1]),
            |p: Picks| with(n - 1, p),
        )
    }
}

/// Whether picks with a row of one more of the variables are good where they are so without it
/// and the row goes with them.
pub(super) open spec fn is_free(
    all: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    good: spec_fn(Picks) -> bool,
    with: spec_fn(int, Picks) -> bool,
) -> bool {
    forall|p: Picks, i: int, k: int|
        #![trigger all.contains(p), of(vars[i])[k]]
        all.contains(p) && 0 <= i < vars.len() && !p.dom().contains(vars[i]) && 0 <= k < of(
            vars[i],
        ).len() ==> good(p.insert(vars[i], of(vars[i])[k])) == (good(p) && with(
            i,
            p.insert(vars[i], of(vars[i])[k]),
        ))
}

/// Whether a row goes with some picks whether or not they have one of another of the variables.
pub(super) open spec fn is_by_itself(
    all: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
) -> bool {
    forall|p: Picks, i: int, k: int, j: int, m: int|
        #![trigger all.contains(p), of(vars[i])[k], of(vars[j])[m]]
        all.contains(p) && 0 <= i < vars.len() && 0 <= j < vars.len() && i != j
            && !p.dom().contains(vars[i]) && !p.dom().contains(vars[j]) && 0 <= k < of(
            vars[i],
        ).len() && 0 <= m < of(vars[j]).len() ==> with(
            i,
            p.insert(vars[j], of(vars[j])[m]).insert(vars[i], of(vars[i])[k]),
        ) == with(i, p.insert(vars[i], of(vars[i])[k]))
}

/// What each of some picks is made of: one before it, with a row of the last variable or not.
proof fn lemma_widened_from(
    base: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    n: int,
    q: Picks,
) -> (p: Picks)
    requires
        0 < n,
        widened(base, vars, of, n).contains(q),
    ensures
        widened(base, vars, of, n - 1).contains(p),
        q == p || exists|k: int|
            0 <= k < of(vars[n - 1]).len() && q == p.insert(
                vars[n - 1],
                #[trigger] of(vars[n - 1])[k],
            ),
{
    let (a, xs) = (vars[n - 1], of(vars[n - 1]));
    let before = widened(base, vars, of, n - 1);
    let both = with_and_without(a, xs);
    lemma_spread_has(before, both, q);
    let i = choose|i: int| 0 <= i < before.len() && both(#[trigger] before[i]).contains(q);
    let p = before[i];
    let given = both(p);
    let k = choose|k: int| 0 <= k < given.len() && given[k] == q;
    if k < xs.len() {
        assert(q == p.insert(a, xs[k]));
    }
    p
}

/// One is there again with each row of the next variable, and without one.
proof fn lemma_widened_next(
    base: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    n: int,
    p: Picks,
)
    requires
        0 < n,
        widened(base, vars, of, n - 1).contains(p),
    ensures
        widened(base, vars, of, n).contains(p),
        forall|k: int|
            0 <= k < of(vars[n - 1]).len() ==> widened(base, vars, of, n).contains(
                p.insert(vars[n - 1], #[trigger] of(vars[n - 1])[k]),
            ),
{
    let (a, xs) = (vars[n - 1], of(vars[n - 1]));
    let before = widened(base, vars, of, n - 1);
    let both = with_and_without(a, xs);
    let i = choose|i: int| 0 <= i < before.len() && before[i] == p;
    let given = both(before[i]);
    assert(given[xs.len() as int] == p);
    assert(both(before[i]).contains(p));
    lemma_spread_has(before, both, p);
    assert forall|k: int| 0 <= k < xs.len() implies widened(base, vars, of, n).contains(
        p.insert(a, #[trigger] xs[k]),
    ) by {
        let q = p.insert(a, xs[k]);
        assert(given[k] == q);
        assert(both(before[i]).contains(q));
        lemma_spread_has(before, both, q);
    }
}

/// Fewer variables give picks that are there with more.
pub(super) proof fn lemma_widened_more(
    base: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    n: int,
    m: int,
    p: Picks,
)
    requires
        0 <= n <= m,
        widened(base, vars, of, n).contains(p),
    ensures
        widened(base, vars, of, m).contains(p),
    decreases m - n,
{
    if n < m {
        lemma_widened_next(base, vars, of, n + 1, p);
        lemma_widened_more(base, vars, of, n + 1, m, p);
    }
}

/// Which variables the picks have: those of the base, and of the others a row that is theirs.
pub(super) proof fn lemma_widened_names(
    base: Seq<Picks>,
    names: Set<Text>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    n: int,
    q: Picks,
)
    requires
        0 <= n <= vars.len(),
        forall|i: int| 0 <= i < base.len() ==> (#[trigger] base[i]).dom() == names,
        vars.no_duplicates(),
        forall|i: int| 0 <= i < vars.len() ==> !names.contains(#[trigger] vars[i]),
        widened(base, vars, of, n).contains(q),
    ensures
        names.subset_of(q.dom()),
        forall|v: Text| #[trigger]
            q.dom().contains(v) && !names.contains(v) ==> exists|i: int|
                0 <= i < n && #[trigger] vars[i] == v,
        forall|i: int|
            0 <= i < n && q.dom().contains(#[trigger] vars[i]) ==> of(vars[i]).contains(q[vars[i]]),
    decreases n,
{
    if n > 0 {
        let p = lemma_widened_from(base, vars, of, n, q);
        lemma_widened_names(base, names, vars, of, n - 1, p);
        assert forall|v: Text| #[trigger] q.dom().contains(v) && !names.contains(v) implies exists|
            i: int,
        |
            0 <= i < n && #[trigger] vars[i] == v by {
            if v == vars[n - 1] {
            } else {
                assert(p.dom().contains(v));
            }
        }
        assert forall|i: int| 0 <= i < n && q.dom().contains(#[trigger] vars[i]) implies of(
            vars[i],
        ).contains(q[vars[i]]) by {
            if i == n - 1 {
                if p.dom().contains(vars[i]) {
                    let m = choose|m: int| 0 <= m < n - 1 && #[trigger] vars[m] == vars[i];
                    assert(false);
                }
            } else {
                assert(p.dom().contains(vars[i]));
                assert(q[vars[i]] == p[vars[i]]);
            }
        }
    }
}

/// Picks that have no row of a variable are there with each row of it.
pub(super) proof fn lemma_widened_with(
    base: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    n: int,
    q: Picks,
    i: int,
    k: int,
)
    requires
        0 <= i < n <= vars.len(),
        vars.no_duplicates(),
        widened(base, vars, of, n).contains(q),
        !q.dom().contains(vars[i]),
        0 <= k < of(vars[i]).len(),
    ensures
        widened(base, vars, of, n).contains(q.insert(vars[i], of(vars[i])[k])),
    decreases n,
{
    let b = of(vars[i])[k];
    let p = lemma_widened_from(base, vars, of, n, q);
    if i == n - 1 {
        assert(q == p);
        lemma_widened_next(base, vars, of, n, p);
    } else {
        assert(vars[i] != vars[n - 1]);
        assert(!p.dom().contains(vars[i]));
        lemma_widened_with(base, vars, of, n - 1, p, i, k);
        let more = p.insert(vars[i], b);
        lemma_widened_next(base, vars, of, n, more);
        if q != p {
            let m = choose|m: int|
                0 <= m < of(vars[n - 1]).len() && q == p.insert(
                    vars[n - 1],
                    #[trigger] of(vars[n - 1])[m],
                );
            assert(more.insert(vars[n - 1], of(vars[n - 1])[m]) =~= q.insert(vars[i], b));
        }
    }
}

/// What the fullest picks are, variable by variable.
proof fn lemma_fullest(
    good: spec_fn(Picks) -> bool,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
    n: int,
    q: Picks,
)
    requires
        0 <= n <= vars.len(),
    ensures
        fullest(good, vars, of, with, n)(q) == (good(q) && forall|i: int|
            0 <= i < n ==> q.dom().contains(#[trigger] vars[i]) || lone(
                vars[i],
                of(vars[i]),
                |p: Picks| with(i, p),
            )(q)),
    decreases n,
{
    if n > 0 {
        lemma_fullest(good, vars, of, with, n - 1, q);
        let _ = vars[n - 1];
    }
}

/// The same of a row of one more variable: it goes with the fullest picks as with all good ones.
proof fn lemma_fullest_goes(
    base: Seq<Picks>,
    names: Set<Text>,
    good: spec_fn(Picks) -> bool,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
    n: int,
)
    requires
        0 < n <= vars.len(),
        vars.no_duplicates(),
        forall|i: int| 0 <= i < base.len() ==> (#[trigger] base[i]).dom() == names,
        forall|i: int| 0 <= i < vars.len() ==> !names.contains(#[trigger] vars[i]),
        is_free(widened(base, vars, of, vars.len() as int), vars, of, good, with),
        is_by_itself(widened(base, vars, of, vars.len() as int), vars, of, with),
    ensures
        forall|i: int|
            0 <= i < widened(base, vars, of, n - 1).len() ==> !(#[trigger] widened(
                base,
                vars,
                of,
                n - 1,
            )[i]).dom().contains(vars[n - 1]),
        goes_with(
            widened(base, vars, of, n - 1),
            vars[n - 1],
            of(vars[n - 1]),
            fullest(good, vars, of, with, n - 1),
            |p: Picks| with(n - 1, p),
        ),
{
    let (a, xs) = (vars[n - 1], of(vars[n - 1]));
    let before = widened(base, vars, of, n - 1);
    let all = widened(base, vars, of, vars.len() as int);
    let full = fullest(good, vars, of, with, n - 1);
    let with_a = |p: Picks| with(n - 1, p);
    assert forall|i: int| 0 <= i < before.len() implies !(#[trigger] before[i]).dom().contains(
        a,
    ) by {
        assert(before.contains(before[i]));
        lemma_widened_names(base, names, vars, of, n - 1, before[i]);
    }
    assert forall|i: int, k: int|
        #![trigger before[i], xs[k]]
        0 <= i < before.len() && 0 <= k < xs.len() implies full(before[i].insert(a, xs[k])) == (
    full(before[i]) && with_a(before[i].insert(a, xs[k]))) by {
        let p = before[i];
        let q = p.insert(a, xs[k]);
        assert(before.contains(p));
        lemma_widened_more(base, vars, of, n - 1, vars.len() as int, p);
        assert(good(q) == (good(p) && with(n - 1, q)));
        lemma_fullest(good, vars, of, with, n - 1, p);
        lemma_fullest(good, vars, of, with, n - 1, q);
        assert forall|m: int| 0 <= m < n - 1 implies (q.dom().contains(#[trigger] vars[m]) || lone(
            vars[m],
            of(vars[m]),
            |r: Picks| with(m, r),
        )(q)) == (p.dom().contains(vars[m]) || lone(vars[m], of(vars[m]), |r: Picks| with(m, r))(
            p,
        )) by {
            assert(vars[m] != a);
            if !p.dom().contains(vars[m]) {
                let ys = of(vars[m]);
                let (f, g) = (
                    |b: Bound| with(m, q.insert(vars[m], b)),
                    |b: Bound| with(m, p.insert(vars[m], b)),
                );
                assert forall|c: int| 0 <= c < ys.len() implies f(#[trigger] ys[c]) == g(ys[c]) by {
                    assert(of(vars[m])[c] == ys[c]);
                    assert(of(vars[n - 1])[k] == xs[k]);
                }
                lemma_filter_same(ys, f, g);
                let w = |r: Picks| with(m, r);
                assert(ys.filter(|b: Bound| w(q.insert(vars[m], b))) == ys.filter(f)) by {
                    lemma_filter_same(ys, |b: Bound| w(q.insert(vars[m], b)), f);
                }
                assert(ys.filter(|b: Bound| w(p.insert(vars[m], b))) == ys.filter(g)) by {
                    lemma_filter_same(ys, |b: Bound| w(p.insert(vars[m], b)), g);
                }
            }
        }
    }
}

/// The same picks as often give the same with and without a row.
proof fn lemma_with_or_without_permuted(
    xs: Seq<Picks>,
    ys: Seq<Picks>,
    a: Text,
    of: Seq<Bound>,
    with_a: spec_fn(Picks) -> bool,
)
    requires
        xs.to_multiset() == ys.to_multiset(),
    ensures
        with_or_without(xs, a, of, with_a).to_multiset() == with_or_without(
            ys,
            a,
            of,
            with_a,
        ).to_multiset(),
{
    let (f, none) = (with_those(a, of, with_a), lone(a, of, with_a));
    lemma_spread_permuted(xs, ys, f);
    lemma_filter_permuted(xs, ys, none);
    lemma_multiset_commutative(spread(xs, f), xs.filter(none));
    lemma_multiset_commutative(spread(ys, f), ys.filter(none));
}

/// The fullest picks are what the left joins give, one after another, of the good ones.
#[verifier::spinoff_prover]
proof fn lemma_fullest_picks(
    base: Seq<Picks>,
    names: Set<Text>,
    good: spec_fn(Picks) -> bool,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
    n: int,
)
    requires
        0 <= n <= vars.len(),
        vars.no_duplicates(),
        forall|i: int| 0 <= i < base.len() ==> (#[trigger] base[i]).dom() == names,
        forall|i: int| 0 <= i < vars.len() ==> !names.contains(#[trigger] vars[i]),
        is_free(widened(base, vars, of, vars.len() as int), vars, of, good, with),
        is_by_itself(widened(base, vars, of, vars.len() as int), vars, of, with),
    ensures
        widened(base, vars, of, n).filter(fullest(good, vars, of, with, n)).to_multiset()
            == left_picks(base.filter(good), vars, of, with, n).to_multiset(),
    decreases n,
{
    if n > 0 {
        let (a, xs) = (vars[n - 1], of(vars[n - 1]));
        let before = widened(base, vars, of, n - 1);
        let full = fullest(good, vars, of, with, n - 1);
        let with_a = |p: Picks| with(n - 1, p);
        lemma_fullest_picks(base, names, good, vars, of, with, n - 1);
        lemma_fullest_goes(base, names, good, vars, of, with, n);
        lemma_most_picks(before, a, xs, full, with_a);
        lemma_with_or_without_permuted(
            before.filter(full),
            left_picks(base.filter(good), vars, of, with, n - 1),
            a,
            xs,
            with_a,
        );
    }
}

// ---- The ways to give each a row
/// A pick with and without a row of each of two variables, whichever is given first.
proof fn lemma_both_swap(p: Picks, a: Text, b: Text, xs: Seq<Bound>, ys: Seq<Bound>)
    requires
        a != b,
    ensures
        spread(with_and_without(a, xs)(p), with_and_without(b, ys)).to_multiset() == spread(
            with_and_without(b, ys)(p),
            with_and_without(a, xs),
        ).to_multiset(),
{
    lemma_both_parts(p, a, b, xs, ys);
    lemma_both_parts(p, b, a, ys, xs);
    lemma_each_swap(p, a, b, xs, ys);
    let (ga, gb) = (with_each(a, xs), with_each(b, ys));
    lemma_multiset_commutative(spread(ga(p), gb) + ga(p), gb(p) + seq![p]);
    lemma_multiset_commutative(spread(gb(p), ga) + gb(p), ga(p) + seq![p]);
    lemma_multiset_commutative(spread(ga(p), gb), ga(p));
    lemma_multiset_commutative(spread(gb(p), ga), gb(p));
    lemma_multiset_commutative(gb(p), seq![p]);
    lemma_multiset_commutative(ga(p), seq![p]);
    assert((spread(ga(p), gb) + ga(p) + (gb(p) + seq![p])).to_multiset() =~= (spread(gb(p), ga)
        + gb(p) + (ga(p) + seq![p])).to_multiset());
}

/// The four parts of it.
proof fn lemma_both_parts(p: Picks, a: Text, b: Text, xs: Seq<Bound>, ys: Seq<Bound>)
    ensures
        ({
            let (ga, gb) = (with_each(a, xs), with_each(b, ys));
            spread(with_and_without(a, xs)(p), with_and_without(b, ys)).to_multiset() == (spread(
                ga(p),
                gb,
            ) + ga(p) + (gb(p) + seq![p])).to_multiset()
        }),
{
    let (ga, gb) = (with_each(a, xs), with_each(b, ys));
    let both = with_and_without(b, ys);
    lemma_spread_add(ga(p), seq![p], both);
    lemma_single(p, both);
    let same = |q: Picks| q;
    let ones = |q: Picks| seq![same(q)];
    let sum = |q: Picks| gb(q) + ones(q);
    lemma_spread_same(ga(p), both, sum);
    lemma_spread_sum(ga(p), gb, ones);
    lemma_ones(ga(p), same);
    assert(ga(p).map_values(same) =~= ga(p));
    lemma_multiset_commutative(spread(ga(p), both), gb(p) + seq![p]);
    lemma_multiset_commutative(spread(ga(p), gb) + ga(p), gb(p) + seq![p]);
}

/// A pick with and without a row of one variable and with each of another.
proof fn lemma_one_swap(p: Picks, a: Text, b: Text, xs: Seq<Bound>, ys: Seq<Bound>)
    requires
        a != b,
    ensures
        spread(with_and_without(a, xs)(p), with_each(b, ys)).to_multiset() == spread(
            with_each(b, ys)(p),
            with_and_without(a, xs),
        ).to_multiset(),
{
    let (ga, gb) = (with_each(a, xs), with_each(b, ys));
    let both = with_and_without(a, xs);
    lemma_spread_add(ga(p), seq![p], gb);
    lemma_single(p, gb);
    let same = |q: Picks| q;
    let ones = |q: Picks| seq![same(q)];
    let sum = |q: Picks| ga(q) + ones(q);
    lemma_spread_same(gb(p), both, sum);
    lemma_spread_sum(gb(p), ga, ones);
    lemma_ones(gb(p), same);
    assert(gb(p).map_values(same) =~= gb(p));
    lemma_each_swap(p, a, b, xs, ys);
    lemma_multiset_commutative(spread(ga(p), gb), gb(p));
    lemma_multiset_commutative(spread(gb(p), ga), gb(p));
}

/// What one variable more gives a pick, where it may lack a row or not.
spec fn given_to(v: Text, of: spec_fn(Text) -> Seq<Bound>, lack: Set<Text>) -> spec_fn(
    Picks,
) -> Seq<Picks> {
    |p: Picks|
        of(v).map_values(|b: Bound| p.insert(v, b)) + if lack.contains(v) {
            seq![p]
        } else {
            Seq::empty()
        }
}

/// The variables but one that may lack a row, and every way to give those one, each with each row
/// of that one and without it.
#[verifier::spinoff_prover]
proof fn lemma_one_out(
    vars: Seq<Text>,
    a: Text,
    of: spec_fn(Text) -> Seq<Bound>,
    lack: Set<Text>,
) -> (rest: Seq<Text>)
    requires
        vars.no_duplicates(),
        vars.contains(a),
        lack.contains(a),
    ensures
        rest.no_duplicates(),
        rest.to_set() == vars.to_set().remove(a),
        picks_of(vars, of, lack).to_multiset() == spread(
            picks_of(rest, of, lack),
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
    let before = picks_of(less, of, lack);
    let f = given_to(v, of, lack);
    assert(picks_of(vars, of, lack) == spread(before, f));
    let both = with_and_without(a, of(a));
    lemma_set_push(less, v);
    if v == a {
        assert forall|i: int| 0 <= i < before.len() implies f(#[trigger] before[i]) == both(
            before[i],
        ) by {
            assert(f(before[i]) =~= both(before[i]));
        }
        lemma_spread_same(before, f, both);
        assert(less.to_set() =~= vars.to_set().remove(a)) by {
            assert(!less.to_set().contains(a));
        }
        less
    } else {
        assert(less.contains(a)) by {
            let i = choose|i: int| 0 <= i < vars.len() && vars[i] == a;
            assert(less[i] == a);
        }
        let few = lemma_one_out(less, a, of, lack);
        let rest = few.push(v);
        lemma_set_push(few, v);
        assert(!few.contains(v)) by {
            if few.contains(v) {
                assert(few.to_set().contains(v));
                assert(less.to_set().contains(v));
            }
        }
        assert(rest.to_set() =~= vars.to_set().remove(a));
        let base = picks_of(few, of, lack);
        assert(rest.drop_last() =~= few);
        assert(picks_of(rest, of, lack) == spread(base, f));
        lemma_spread_permuted(before, spread(base, both), f);
        lemma_spread_twice(base, both, f);
        lemma_spread_twice(base, f, both);
        let one = |p: Picks| spread(both(p), f);
        let two = |p: Picks| spread(f(p), both);
        assert forall|i: int| 0 <= i < base.len() implies one(#[trigger] base[i]).to_multiset()
            == two(base[i]).to_multiset() by {
            let p = base[i];
            let g = if lack.contains(v) {
                with_and_without(v, of(v))
            } else {
                with_each(v, of(v))
            };
            assert forall|q: Picks| #[trigger] f(q) == g(q) by {
                assert(f(q) =~= g(q));
            }
            lemma_spread_same(both(p), f, g);
            if lack.contains(v) {
                lemma_both_swap(p, a, v, of(a), of(v));
            } else {
                lemma_one_swap(p, a, v, of(a), of(v));
            }
        }
        lemma_spread_alike(base, one, two);
        rest
    }
}

/// Variables of which none may lack a row.
pub(super) proof fn lemma_none_lacks(
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    lack: Set<Text>,
)
    requires
        forall|i: int| 0 <= i < vars.len() ==> !lack.contains(#[trigger] vars[i]),
    ensures
        picks_of(vars, of, lack) == all_picks(vars, of),
    decreases vars.len(),
{
    if vars.len() > 0 {
        let (less, v) = (vars.drop_last(), vars.last());
        assert forall|i: int| 0 <= i < less.len() implies !lack.contains(#[trigger] less[i]) by {
            assert(vars[i] == less[i]);
        }
        assert(!lack.contains(vars[vars.len() - 1]));
        lemma_none_lacks(less, of, lack);
        let none = Set::<Text>::empty();
        let (f, g) = (given_to(v, of, lack), given_to(v, of, none));
        let before = all_picks(less, of);
        lemma_spread_same(before, f, g);
        assert(picks_of(vars, of, lack) == spread(before, f));
        assert(picks_of(vars, of, none) == spread(before, g));
    }
}

/// Every way to give each variable a row, or none where it may lack one, is there as often where
/// those that may lack one are given last.
proof fn lemma_picks_widened(
    vars: Seq<Text>,
    order: Seq<Text>,
    absent: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    lack: Set<Text>,
    n: int,
)
    requires
        0 <= n <= absent.len(),
        vars.no_duplicates(),
        order.no_duplicates(),
        absent.no_duplicates(),
        forall|i: int| 0 <= i < order.len() ==> !lack.contains(#[trigger] order[i]),
        forall|i: int| 0 <= i < absent.len() ==> lack.contains(#[trigger] absent[i]),
        vars.to_set() == order.to_set().union(absent.take(n).to_set()),
    ensures
        picks_of(vars, of, lack).to_multiset() == widened(
            all_picks(order, of),
            absent,
            of,
            n,
        ).to_multiset(),
    decreases n,
{
    if n == 0 {
        assert(vars.to_set() =~= order.to_set()) by {
            assert(absent.take(0) =~= Seq::empty());
        }
        assert forall|i: int| 0 <= i < vars.len() implies !lack.contains(#[trigger] vars[i]) by {
            assert(vars.contains(vars[i]));
            assert(order.to_set().contains(vars[i]));
            let k = choose|k: int| 0 <= k < order.len() && order[k] == vars[i];
        }
        lemma_none_lacks(vars, of, lack);
        lemma_picks_permuted(vars, order, of);
    } else {
        let a = absent[n - 1];
        let (some, fewer) = (absent.take(n), absent.take(n - 1));
        assert(some =~= fewer.push(a));
        lemma_set_push(fewer, a);
        assert(!fewer.contains(a)) by {
            if fewer.contains(a) {
                let i = choose|i: int| 0 <= i < fewer.len() && fewer[i] == a;
                assert(absent[i] == a);
            }
        }
        assert(vars.to_set().contains(a));
        assert(!order.contains(a)) by {
            if order.contains(a) {
                let i = choose|i: int| 0 <= i < order.len() && order[i] == a;
            }
        }
        let rest = lemma_one_out(vars, a, of, lack);
        assert(rest.to_set() =~= order.to_set().union(fewer.to_set()));
        lemma_picks_widened(rest, order, absent, of, lack, n - 1);
        lemma_spread_permuted(
            picks_of(rest, of, lack),
            widened(all_picks(order, of), absent, of, n - 1),
            with_and_without(a, of(a)),
        );
    }
}

// ---- The members
/// Whether another good pick extends one: only where a variable has no row and is good with one.
#[verifier::spinoff_prover]
proof fn lemma_top_of_all(
    ctx: Ctx,
    base: Seq<Picks>,
    names: Set<Text>,
    good: spec_fn(Picks) -> bool,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
    q: Picks,
)
    requires
        vars.no_duplicates(),
        forall|i: int| 0 <= i < base.len() ==> (#[trigger] base[i]).dom() == names,
        forall|i: int| 0 <= i < vars.len() ==> !names.contains(#[trigger] vars[i]),
        is_free(widened(base, vars, of, vars.len() as int), vars, of, good, with),
        widened(base, vars, of, vars.len() as int).filter(good).contains(q),
    ensures
        ({
            let members = widened(base, vars, of, vars.len() as int).filter(good).map_values(
                |p: Picks| member_of(ctx, p),
            );
            (exists|k: int|
                0 <= k < members.len() && extends(#[trigger] members[k], member_of(ctx, q)))
                == !fullest(good, vars, of, with, vars.len() as int)(q)
        }),
{
    let n = vars.len() as int;
    let all = widened(base, vars, of, n);
    let some = all.filter(good);
    let members = some.map_values(|p: Picks| member_of(ctx, p));
    lemma_filter_has(all, good, q);
    lemma_fullest(good, vars, of, with, n, q);
    lemma_widened_names(base, names, vars, of, n, q);
    if exists|k: int| 0 <= k < members.len() && extends(#[trigger] members[k], member_of(ctx, q)) {
        let k = choose|k: int|
            0 <= k < members.len() && extends(#[trigger] members[k], member_of(ctx, q));
        let big = some[k];
        assert(members[k] == member_of(ctx, big));
        let v = choose|v: Text|
            !q.contains_key(v) && #[trigger] big.contains_key(v) && big.remove(v) == q;
        assert(some.contains(big));
        lemma_filter_has(all, good, big);
        lemma_widened_names(base, names, vars, of, n, big);
        assert(big.dom().contains(v) && !q.dom().contains(v));
        let i = choose|i: int| 0 <= i < n && #[trigger] vars[i] == v;
        let xs = of(vars[i]);
        assert(xs.contains(big[v]));
        let m = choose|m: int| 0 <= m < xs.len() && xs[m] == big[v];
        assert(big =~= q.insert(vars[i], of(vars[i])[m]));
        assert(with(i, q.insert(vars[i], of(vars[i])[m])));
        let w = |p: Picks| with(i, p);
        let meets = |b: Bound| w(q.insert(vars[i], b));
        assert(meets(xs[m]));
        lemma_filter_has(xs, meets, xs[m]);
        assert(xs.filter(meets).contains(xs[m]));
        assert(!lone(vars[i], of(vars[i]), w)(q));
    }
    if !fullest(good, vars, of, with, n)(q) {
        let i = choose|i: int|
            0 <= i < n && !(q.dom().contains(#[trigger] vars[i]) || lone(
                vars[i],
                of(vars[i]),
                |p: Picks| with(i, p),
            )(q));
        let xs = of(vars[i]);
        let w = |p: Picks| with(i, p);
        let meets = |b: Bound| w(q.insert(vars[i], b));
        let left = xs.filter(meets);
        assert(left.len() > 0);
        assert(left.contains(left[0]));
        lemma_filter_has(xs, meets, left[0]);
        let m = choose|m: int| 0 <= m < xs.len() && xs[m] == left[0];
        let big = q.insert(vars[i], of(vars[i])[m]);
        assert(good(big));
        lemma_widened_with(base, vars, of, n, q, i, m);
        lemma_filter_has(all, good, big);
        let k = choose|k: int| 0 <= k < some.len() && some[k] == big;
        assert(big.remove(vars[i]) =~= q);
        assert(big.contains_key(vars[i]));
        assert(members[k].picks == big);
        assert(extends(members[k], member_of(ctx, q)));
    }
}

/// The left joins of the rows that the filters leave are those of all rows, of each of which the
/// filters are asked too.
proof fn lemma_left_picks_sifted(
    before: Seq<Picks>,
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    hold: spec_fn(Text, Bound) -> bool,
    with: spec_fn(int, Picks) -> bool,
    n: int,
)
    requires
        0 <= n <= vars.len(),
    ensures
        left_picks(before, vars, of, own_too(vars, hold, with), n) == left_picks(
            before,
            vars,
            sifted_of(of, hold),
            with,
            n,
        ),
    decreases n,
{
    if n > 0 {
        lemma_left_picks_sifted(before, vars, of, hold, with, n - 1);
        let a = vars[n - 1];
        let some = left_picks(before, vars, sifted_of(of, hold), with, n - 1);
        let last = |p: Picks| own_too(vars, hold, with)(n - 1, p);
        let with_a = |p: Picks| with(n - 1, p);
        let left = sifted_of(of, hold)(a);
        let (f, g) = (with_those(a, of(a), last), with_those(a, left, with_a));
        let (x, y) = (lone(a, of(a), last), lone(a, left, with_a));
        assert forall|i: int| 0 <= i < some.len() implies f(#[trigger] some[i]) == g(some[i]) && x(
            some[i],
        ) == y(some[i]) by {
            lemma_left_of(some[i], a, of(a), hold, with_a, last);
            assert(left =~= of(a).filter(|b: Bound| hold(a, b)));
        }
        lemma_spread_same(some, f, g);
        lemma_filter_same(some, x, y);
    }
}

/// Whether a row goes with some picks and its own filters hold.
pub(super) open spec fn own_too(
    vars: Seq<Text>,
    hold: spec_fn(Text, Bound) -> bool,
    with: spec_fn(int, Picks) -> bool,
) -> spec_fn(int, Picks) -> bool {
    |i: int, p: Picks| hold(vars[i], p[vars[i]]) && with(i, p)
}

/// What is asked of a query of which the events of `absent` may be absent: that those of `order`
/// stand together where their filters, keys and tests hold, and that each of `absent` stands with
/// them, whichever others do, where its own filters and the keys and tests of its join hold.
pub(super) open spec fn told_apart(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    order: Seq<Text>,
    absent: Seq<Text>,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    with: spec_fn(int, Picks) -> bool,
) -> bool {
    let of = options_of(ctx, keep);
    let all = widened(all_picks(order, of), absent, of, absent.len() as int);
    &&& forall|p: Picks| #[trigger]
        all_picks(order, of).contains(p) ==> (each_holds(order, hold)(p) && passes_upto(
            order,
            meets,
            order.len() as int,
        )(p)) == stands(ctx, member_of(ctx, p))
    &&& is_free(
        all,
        absent,
        of,
        |p: Picks| stands(ctx, member_of(ctx, p)),
        own_too(absent, hold, with),
    )
    &&& is_by_itself(all, absent, of, own_too(absent, hold, with))
}

/// The members of a query of which several variables may have no event: those of the others that
/// stand, with each row of each of them that stands with those, and without one where none does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_several_members(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    order: Seq<Text>,
    absent: Seq<Text>,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    with: spec_fn(int, Picks) -> bool,
)
    requires
        may_lack(ctx.query) == absent.to_set(),
        groups_read(ctx.query).len() == 0,
        order.no_duplicates(),
        absent.no_duplicates(),
        order.to_set().disjoint(absent.to_set()),
        variables(ctx.query).to_set() == order.to_set().union(absent.to_set()),
        told_apart(ctx, keep, order, absent, hold, meets, with),
    ensures
        joined(ctx, keep).to_multiset() == left_picks(
            chosen(order, sifted_of(options_of(ctx, keep), hold), meets, order.len() as int),
            absent,
            sifted_of(options_of(ctx, keep), hold),
            with,
            absent.len() as int,
        ).map_values(|p: Picks| member_of(ctx, p)).to_multiset(),
{
    let of = options_of(ctx, keep);
    let vars = variables(ctx.query);
    let lack = may_lack(ctx.query);
    let make = |p: Picks| member_of(ctx, p);
    let good = |p: Picks| stands(ctx, member_of(ctx, p));
    let (n, k) = (order.len() as int, absent.len() as int);
    let names = order.to_set();
    lemma_variables_once(ctx);
    let all = picks_of(vars, of, lack);
    lemma_meeting(ctx, all);
    assert(absent.take(k) =~= absent);
    assert forall|i: int| 0 <= i < order.len() implies !lack.contains(#[trigger] order[i]) by {
        assert(order.contains(order[i]));
        assert(names.contains(order[i]));
    }
    assert forall|i: int| 0 <= i < absent.len() implies lack.contains(#[trigger] absent[i])
        && !names.contains(absent[i]) by {
        assert(absent.contains(absent[i]));
        assert(absent.to_set().contains(absent[i]));
    }
    lemma_picks_widened(vars, order, absent, of, lack, k);
    let base = all_picks(order, of);
    let wide = widened(base, absent, of, k);
    lemma_filter_permuted(all, wide, good);
    lemma_map_multiset(all.filter(good), wide.filter(good), make);
    lemma_unextended_permuted(
        all.filter(good).map_values(make),
        wide.filter(good).map_values(make),
    );
    assert forall|i: int| 0 <= i < base.len() implies (#[trigger] base[i]).dom() == names by {
        lemma_picks_named(order, of, i);
    }
    // Those that no other extends are the fullest.
    let too = own_too(absent, hold, with);
    let some = wide.filter(good);
    let members = some.map_values(make);
    let top = |m: Member|
        !exists|i: int| 0 <= i < members.len() && extends(#[trigger] members[i], m);
    let full = fullest(good, absent, of, too, k);
    lemma_filter_map(some, make, top);
    let above = |p: Picks| top(make(p));
    assert forall|i: int| 0 <= i < some.len() implies above(#[trigger] some[i]) == full(
        some[i],
    ) by {
        assert(some.contains(some[i]));
        lemma_top_of_all(ctx, base, names, good, absent, of, too, some[i]);
    }
    lemma_filter_same(some, above, full);
    assert forall|i: int| 0 <= i < wide.len() implies full(#[trigger] wide[i]) == (good(wide[i])
        && full(wide[i])) by {
        lemma_fullest(good, absent, of, too, k, wide[i]);
    }
    super::sifted::lemma_kept_twice(wide, good, full, full);
    assert(unextended(members) == members.filter(top));
    lemma_fullest_picks(base, names, good, absent, of, too, k);
    // The picks of the others that stand.
    lemma_base_chosen(ctx, order, of, hold, meets, good);
    let before = chosen(order, sifted_of(of, hold), meets, n);
    lemma_left_picks_sifted(before, absent, of, hold, with, k);
    lemma_map_multiset(
        wide.filter(full),
        left_picks(before, absent, sifted_of(of, hold), with, k),
        make,
    );
}

/// The picks that are good are those of the rows that the filters leave that pass the joins.
proof fn lemma_base_chosen(
    ctx: Ctx,
    order: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    good: spec_fn(Picks) -> bool,
)
    requires
        order.no_duplicates(),
        forall|p: Picks| #[trigger]
            all_picks(order, of).contains(p) ==> (each_holds(order, hold)(p) && passes_upto(
                order,
                meets,
                order.len() as int,
            )(p)) == good(p),
    ensures
        chosen(order, sifted_of(of, hold), meets, order.len() as int) == all_picks(
            order,
            of,
        ).filter(good),
{
    let n = order.len() as int;
    let base = all_picks(order, of);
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
}

// ---- The zeros of an absent event
/// Whether a row has the zeros of an input: under each name that has one what the other row reads
/// there, or the zero where that is nothing, and every other column as it was.
pub(super) open spec fn is_filled(
    one: Input,
    zero: spec_fn(int) -> Value,
    low: Tuple,
    t: Tuple,
) -> bool {
    &&& t.behind == low.behind
    &&& forall|i: int|
        0 <= i < one.zeros@.len() && is_first_zero(one, i) ==> value_at(
            t.row,
            above(one, (#[trigger] one.zeros@[i]).0@),
        ) == {
            let v = one_of(low.row, above(one, one.zeros@[i].0@));
            if v is Missing {
                zero(i)
            } else {
                v
            }
        }
    &&& forall|name: Text| #[trigger]
        value_at(t.row, name) == value_at(low.row, name) && holds(t.row, name) == holds(
            low.row,
            name,
        ) || exists|i: int|
            0 <= i < one.zeros@.len() && above(one, (#[trigger] one.zeros@[i]).0@) == name
}

/// What a row reads under a name.
pub(super) open spec fn one_of(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// Whether a zero is the first of its name.
pub(super) open spec fn is_first_zero(one: Input, i: int) -> bool {
    forall|j: int|
        0 <= j < i ==> above(one, (#[trigger] one.zeros@[j]).0@) != above(one, one.zeros@[i].0@)
}

/// Whether each zero of an input is a plain value, wherever it is read.
pub(super) open spec fn zeros_worth(w: World, one: Input, zero: spec_fn(int) -> Value) -> bool {
    forall|i: int|
        0 <= i < one.zeros@.len() ==> plainly((#[trigger] one.zeros@[i]).1.formal()) && forall|
            at: Scope,
        | #[trigger]
            worth(w, one.zeros@[i].1, at, zero(i))
}

/// A record with columns set that have a name each.
pub(super) proof fn lemma_over_named(row: Record, set: Record)
    requires
        forall|i: int, k: int|
            0 <= i < k < set.len() ==> (#[trigger] set[i]).0 != (#[trigger] set[k]).0,
    ensures
        forall|name: Text| #[trigger]
            value_at(over(row, set), name) == value_at(row, name) && holds(over(row, set), name)
                == holds(row, name) || exists|k: int|
                0 <= k < set.len() && (#[trigger] set[k]).0 == name,
        forall|k: int|
            0 <= k < set.len() ==> value_at(over(row, set), (#[trigger] set[k]).0) == set[k].1,
    decreases set.len(),
{
    if set.len() > 0 {
        let (rest, last) = (set.drop_last(), set.last());
        assert(set[set.len() - 1] == last);
        assert forall|i: int, k: int| 0 <= i < k < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[k]).0 by {
            assert(rest[i] == set[i] && rest[k] == set[k]);
        }
        lemma_over_named(row, rest);
        let had = over(row, rest);
        assert forall|name: Text| #[trigger]
            value_at(over(row, set), name) == value_at(row, name) && holds(over(row, set), name)
                == holds(row, name) || exists|k: int|
                0 <= k < set.len() && (#[trigger] set[k]).0 == name by {
            lemma_with(had, last.0, last.1, name);
            if value_at(had, name) != value_at(row, name) || holds(had, name) != holds(row, name) {
                let k = choose|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).0 == name;
                assert(set[k].0 == name);
            }
        }
        assert forall|k: int| 0 <= k < set.len() implies value_at(
            over(row, set),
            (#[trigger] set[k]).0,
        ) == set[k].1 by {
            lemma_with(had, last.0, last.1, set[k].0);
            if k < rest.len() {
                assert(rest[k] == set[k]);
            }
        }
    }
}

/// The rows with the zeros of an input are those without, one for one.
#[verifier::spinoff_prover]
proof fn lemma_zeros_rows(
    w: World,
    j: formal::Json,
    from: formal::Json,
    one: Input,
    zero: spec_fn(int) -> Value,
    p: means::Plan,
    at: Scope,
    rows: Table,
) -> (r: (means::Plan, Scope, Table))
    requires
        zeros_set(j, from, one),
        zeros_worth(w, one, zero),
        says_plan(j, p),
        table(w, p, at) == Ok::<Table, Stop>(rows),
    ensures
        says_plan(from, r.0),
        within(r.1, at),
        table(w, r.0, r.1) == Ok::<Table, Stop>(r.2),
        along(r.2, rows, |low: Tuple, t: Tuple| is_filled(one, zero, low, t)),
{
    let n = one.zeros@.len() as int;
    let set = choose|set: Seq<(String, Term)>| #[trigger]
        are_zeroed(one, set, n) && if set.len() == 0 {
            j == from
        } else {
            is_step(j, "map"@, set_members(from, set))
        };
    if set.len() == 0 {
        assert(n == 0) by {
            if n > 0 {
                assert(has_name(set, above(one, one.zeros@[0].0@)));
            }
        }
        (p, at, rows)
    } else {
        lemma_set_read(j, from, set, p);
        let low_plan = *p->Map_input;
        let xs = p->Map_set;
        let of = |k: int| choose|i: int| 0 <= i < n && #[trigger] is_zeroed(one, i, set[k]);
        let values = |row: Record|
            Seq::new(
                set.len(),
                |k: int|
                    {
                        let v = one_of(row, set[k].0@);
                        if v is Missing {
                            zero(of(k))
                        } else {
                            v
                        }
                    },
            );
        assert forall|k: int| 0 <= k < set.len() implies 0 <= #[trigger] of(k) < n && is_zeroed(
            one,
            of(k),
            set[k],
        ) by {
            assert(reads_zero(one, n, set[k]));
        }
        assert forall|here: Scope, k: int|
            within(here, at) && 0 <= k < xs.len() implies #[trigger] gives(
            w,
            xs[k].1,
            here,
            values(here.row)[k],
        ) by {
            let v = one_of(here.row, set[k].0@);
            let i = of(k);
            lemma_plain_gives(w, means::Term::Field(set[k].0@, None), here, v);
            assert(worth(w, one.zeros@[i].1, here, zero(i)));
            assert(worth(w, set[k].1, here, values(here.row)[k]));
            assert(xs[k].0 == set[k].0@);
        }
        lemma_map_tells(w, p, at, values);
        let below = at.part(0);
        let less = table(w, low_plan, below)->Ok_0;
        assert forall|m: int| 0 <= m < less.len() implies is_filled(
            one,
            zero,
            #[trigger] less[m],
            rows[m],
        ) by {
            let (low, t) = (less[m], rows[m]);
            let given = Seq::new(xs.len(), |k: int| (xs[k].0, values(low.row)[k]));
            crate::told::applied::lemma_staying_less(low.row, nothing(), nothing());
            assert(t.row == over(low.row, given));
            assert forall|a: int, b: int| 0 <= a < b < given.len() implies (#[trigger] given[a]).0
                != (#[trigger] given[b]).0 by {
                assert(xs[a].0 == set[a].0@ && xs[b].0 == set[b].0@);
            }
            lemma_over_named(low.row, given);
            assert forall|i: int| 0 <= i < n && is_first_zero(one, i) implies value_at(
                t.row,
                above(one, (#[trigger] one.zeros@[i]).0@),
            ) == {
                let v = one_of(low.row, above(one, one.zeros@[i].0@));
                if v is Missing {
                    zero(i)
                } else {
                    v
                }
            } by {
                let name = above(one, one.zeros@[i].0@);
                assert(has_name(set, name));
                let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == name;
                let i2 = of(k);
                assert(is_zeroed(one, i2, set[k]));
                assert(i2 == i) by {
                    if i < i2 {
                        assert(above(one, one.zeros@[i].0@) != set[k].0@);
                    } else if i2 < i {
                        assert(above(one, one.zeros@[i2].0@) != name);
                    }
                }
                assert(given[k].0 == name) by {
                    assert(xs[k].0 == set[k].0@);
                }
            }
            assert forall|name: Text| #[trigger]
                value_at(t.row, name) == value_at(low.row, name) && holds(t.row, name) == holds(
                    low.row,
                    name,
                ) || exists|i: int|
                    0 <= i < n && above(one, (#[trigger] one.zeros@[i]).0@) == name by {
                if value_at(t.row, name) != value_at(low.row, name) || holds(t.row, name) != holds(
                    low.row,
                    name,
                ) {
                    let k = choose|k: int| 0 <= k < given.len() && (#[trigger] given[k]).0 == name;
                    assert(xs[k].0 == set[k].0@);
                    let i = of(k);
                    assert(is_zeroed(one, i, set[k]));
                    assert(above(one, one.zeros@[i].0@) == name);
                }
            }
        }
        (low_plan, below, less)
    }
}

/// The row of some picks with the zeros of an input.
pub(super) open spec fn filled_row(
    is: spec_fn(Tuple, Picks) -> bool,
    one: Input,
    zero: spec_fn(int) -> Value,
) -> spec_fn(Tuple, Picks) -> bool {
    |t: Tuple, q: Picks|
        exists|low: Tuple| #[trigger] is(low, q) && #[trigger] is_filled(one, zero, low, t)
}

/// What is said of some rows is said of them with the zeros.
proof fn lemma_filled_rows(
    less: Table,
    rows: Table,
    one: Input,
    zero: spec_fn(int) -> Value,
    any: spec_fn(Tuple, Picks) -> bool,
    is: spec_fn(Tuple, Picks) -> bool,
    start: spec_fn(Tuple) -> bool,
    of: Seq<Picks>,
)
    requires
        along(less, rows, |low: Tuple, t: Tuple| is_filled(one, zero, low, t)),
        each_is(less, |t: Tuple| exists|q: Picks| #[trigger] any(t, q)),
        matched(less.filter(start), of, is),
        forall|low: Tuple, q: Picks, t: Tuple| #[trigger]
            any(low, q) && #[trigger] is_filled(one, zero, low, t) ==> start(t) == start(low),
    ensures
        each_is(rows, |t: Tuple| exists|q: Picks| #[trigger] filled_row(any, one, zero)(t, q)),
        matched(rows.filter(start), of, filled_row(is, one, zero)),
{
    let fills = |low: Tuple, t: Tuple| is_filled(one, zero, low, t);
    let some = |t: Tuple| exists|q: Picks| #[trigger] any(t, q);
    let all = |t: Tuple| exists|q: Picks| #[trigger] filled_row(any, one, zero)(t, q);
    assert forall|i: int| 0 <= i < rows.len() implies all(#[trigger] rows[i]) && start(rows[i])
        == start(less[i]) by {
        assert(some(less[i]));
        let q = choose|q: Picks| #[trigger] any(less[i], q);
        assert(fills(less[i], rows[i]));
        assert(filled_row(any, one, zero)(rows[i], q));
    }
    lemma_along_filter(less, rows, fills, start, start);
    let (a, b) = (less.filter(start), rows.filter(start));
    let ps = choose|ps: Seq<Picks>| #[trigger]
        along(a, ps, is) && ps.to_multiset() == of.to_multiset();
    let full = filled_row(is, one, zero);
    assert forall|i: int| 0 <= i < b.len() implies full(#[trigger] b[i], ps[i]) by {
        assert(is(a[i], ps[i]));
        assert(fills(a[i], b[i]));
    }
    assert(along(b, ps, full));
}

// ---- The rows
/// Whether a plan is the left joins of the first `n` inputs, one after another, over another plan,
/// each with the zeros of its input above it, as `Lowering::zeros_above` sets them.
pub(super) open spec fn left_spine(
    j: formal::Json,
    m: formal::Json,
    lasts: Seq<Link>,
    ones: Seq<Input>,
    n: int,
) -> bool
    decreases n,
{
    if n <= 0 {
        j == m
    } else {
        n <= lasts.len() && exists|k: formal::Json, below: formal::Json|
            #![trigger joins(k, JoinKind::Left, below, lasts[n - 1].plan, lasts[n - 1].keys, lasts[n - 1].tests)]
            zeros_set(j, k, ones[n - 1]) && joins(
                k,
                JoinKind::Left,
                below,
                lasts[n - 1].plan,
                lasts[n - 1].keys,
                lasts[n - 1].tests,
            ) && left_spine(below, m, lasts, ones, n - 1)
    }
}

/// Whether a row is that of some picks with or without a row of each of the first `n` variables,
/// and with its zeros.
pub(super) open spec fn left_joint(
    is_first: spec_fn(Tuple, Picks) -> bool,
    vars: Seq<Text>,
    ones: Seq<Input>,
    zero: spec_fn(int, int) -> Value,
    own: spec_fn(int, Tuple, Bound) -> bool,
    n: int,
) -> spec_fn(Tuple, Picks) -> bool
    decreases n,
{
    if n <= 0 {
        is_first
    } else {
        filled_row(
            left_row(
                left_joint(is_first, vars, ones, zero, own, n - 1),
                |u: Tuple, b: Bound| own(n - 1, u, b),
                vars[n - 1],
            ),
            ones[n - 1],
            |i: int| zero(n - 1, i),
        )
    }
}

/// Whether a row is that of a member of which several variables may have no event.
pub(super) open spec fn row_of_several(ctx: Ctx, is: spec_fn(Tuple, Picks) -> bool) -> spec_fn(
    Tuple,
    Member,
) -> bool {
    |t: Tuple, m: Member| is(t, m.picks) && m == member_of(ctx, m.picks)
}

/// Rows that are those of some picks are those of their members.
proof fn lemma_picks_members(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    rows: Seq<Tuple>,
    picks: Seq<Picks>,
    is: spec_fn(Tuple, Picks) -> bool,
)
    requires
        matched(rows, picks, is),
        joined(ctx, keep).to_multiset() == picks.map_values(
            |p: Picks| member_of(ctx, p),
        ).to_multiset(),
    ensures
        matched(rows, joined(ctx, keep), row_of_several(ctx, is)),
{
    let ps = choose|ps: Seq<Picks>| #[trigger]
        along(rows, ps, is) && ps.to_multiset() == picks.to_multiset();
    let make = |p: Picks| member_of(ctx, p);
    let ms = ps.map_values(make);
    let full = row_of_several(ctx, is);
    assert forall|i: int| 0 <= i < rows.len() implies full(#[trigger] rows[i], ms[i]) by {
        assert(is(rows[i], ps[i]));
    }
    assert(along(rows, ms, full));
    lemma_map_multiset(ps, picks, make);
}

// ---- In one window
/// Whether a plan gives, wherever it stands, rows that are each one of `any`, and those of them
/// that `inside` holds of are the rows of these things, as often.
pub(super) open spec fn gives_inside<B>(
    w: World,
    j: formal::Json,
    s: Scope,
    any: spec_fn(Tuple, B) -> bool,
    inside: spec_fn(Tuple) -> bool,
    of: Seq<B>,
    is: spec_fn(Tuple, B) -> bool,
) -> bool {
    forall|p: means::Plan, at: Scope| #[trigger]
        says_plan(j, p) && #[trigger] within(at, s) ==> (table(w, p, at) matches Ok(rows)
            ==> each_is(rows, |t: Tuple| exists|b: B| #[trigger] any(t, b)) && matched(
            rows.filter(inside),
            of,
            is,
        ))
}

/// Whether a left join is told of the rows of every window, its rows are in the window where
/// those on the left are, and a row in the window goes with none outside it: the start of the
/// window is a key.
pub(super) open spec fn left_inside(
    w: World,
    last: Link,
    s: Scope,
    any_left: spec_fn(Tuple, Picks) -> bool,
    any_right: spec_fn(Tuple, Bound) -> bool,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    start: spec_fn(Tuple) -> bool,
    inside: spec_fn(Tuple) -> bool,
    meets: spec_fn(Picks) -> bool,
) -> bool {
    &&& link_tells(w, last.keys, last.tests, s, any_left, any_right)
    &&& forall|t: Tuple, q: Picks, u: Tuple, b: Bound| #[trigger]
        any_left(t, q) && #[trigger] any_right(u, b) ==> start(as_one(t, u, Clash::Left)) == start(
            t,
        ) && (start(t) && pass(w, last.keys, last.tests, s, t.row, u.row) ==> inside(u))
    &&& forall|t: Tuple, q: Picks, u: Tuple, b: Bound| #[trigger]
        is_left(t, q) && #[trigger] is_right(u, b) ==> pass(
            w,
            last.keys,
            last.tests,
            s,
            t.row,
            u.row,
        ) == meets(q.insert(last.var, b))
}

/// The rows of a left join that are in the window are the left join of those that are in it on
/// each side.
proof fn lemma_left_filter(
    a: Table,
    b: Table,
    passes: spec_fn(Record, Record) -> bool,
    start: spec_fn(Tuple) -> bool,
    inside: spec_fn(Tuple) -> bool,
)
    requires
        forall|i: int, k: int|
            0 <= i < a.len() && 0 <= k < b.len() ==> start(
                #[trigger] as_one(a[i], b[k], Clash::Left),
            ) == start(a[i]) && (start(a[i]) && passes(a[i].row, b[k].row) ==> inside(b[k])),
    ensures
        (met(a, b, passes, Clash::Left) + alone(a, b, passes)).filter(start) == met(
            a.filter(start),
            b.filter(inside),
            passes,
            Clash::Left,
        ) + alone(a.filter(start), b.filter(inside), passes),
{
    let (few, near) = (a.filter(start), b.filter(inside));
    let any = |u: Tuple| true;
    Seq::filter_distributes_over_add(met(a, b, passes, Clash::Left), alone(a, b, passes), start);
    lemma_met_filter(a, b, passes, start, any, start);
    lemma_filter_all(b, any);
    // A left row in the window goes with the same right rows.
    assert forall|i: int| 0 <= i < few.len() implies kept(
        near,
        |row: Record| passes((#[trigger] few[i]).row, row),
    ) == kept(b, |row: Record| passes(few[i].row, row)) by {
        let t = few[i];
        assert(few.contains(t));
        lemma_filter_has(a, start, t);
        let k = choose|k: int| 0 <= k < a.len() && a[k] == t;
        let goes = |row: Record| passes(t.row, row);
        let f = |u: Tuple| goes(u.row);
        assert forall|m: int| 0 <= m < b.len() implies f(#[trigger] b[m]) == (inside(b[m]) && f(
            b[m],
        )) by {
            assert(start(as_one(a[k], b[m], Clash::Left)) == start(a[k]));
        }
        super::sifted::lemma_kept_twice(b, inside, f, f);
        assert(kept(near, goes) == near.filter(f));
        assert(kept(b, goes) == b.filter(f));
    }
    lemma_met_same(few, near, b, passes);
    // The rows that go with none.
    let none = |t: Tuple| kept(b, |row: Record| passes(t.row, row)).len() == 0;
    let nigh = |t: Tuple| kept(near, |row: Record| passes(t.row, row)).len() == 0;
    let by_row = |one: Record| kept(b, |row: Record| passes(one, row)).len() == 0;
    let by_near = |one: Record| kept(near, |row: Record| passes(one, row)).len() == 0;
    lemma_filter_same(a, |t: Tuple| by_row(t.row), none);
    lemma_filter_same(few, |t: Tuple| by_near(t.row), nigh);
    assert(alone(a, b, passes) == a.filter(none));
    assert(alone(few, near, passes) == few.filter(nigh));
    let both = |t: Tuple| none(t) && start(t);
    super::sifted::lemma_kept_twice(a, none, start, both);
    super::sifted::lemma_kept_twice(a, start, none, both);
    assert forall|i: int| 0 <= i < few.len() implies nigh(#[trigger] few[i]) == none(few[i]) by {
        assert(kept(near, |row: Record| passes(few[i].row, row)) == kept(
            b,
            |row: Record| passes(few[i].row, row),
        ));
    }
    lemma_filter_same(few, nigh, none);
}

/// What holds of every row leaves them all.
proof fn lemma_filter_all(s: Table, f: spec_fn(Tuple) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]),
    ensures
        s.filter(f) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies f(#[trigger] less[i]) by {
            assert(less[i] == s[i]);
        }
        lemma_filter_all(less, f);
        assert(f(s[s.len() - 1]));
        assert(less.push(s.last()) =~= s);
    }
}

/// Two tables of which each left row goes with the same rows give the same join.
proof fn lemma_met_same(a: Table, b: Table, c: Table, passes: spec_fn(Record, Record) -> bool)
    requires
        forall|i: int|
            0 <= i < a.len() ==> kept(b, |row: Record| passes((#[trigger] a[i]).row, row)) == kept(
                c,
                |row: Record| passes(a[i].row, row),
            ),
    ensures
        met(a, b, passes, Clash::Left) == met(a, c, passes, Clash::Left),
{
    let xs = Seq::new(
        a.len(),
        |i: int|
            kept(b, |row: Record| passes(a[i].row, row)).map_values(
                |r: Tuple| as_one(a[i], r, Clash::Left),
            ),
    );
    let ys = Seq::new(
        a.len(),
        |i: int|
            kept(c, |row: Record| passes(a[i].row, row)).map_values(
                |r: Tuple| as_one(a[i], r, Clash::Left),
            ),
    );
    assert forall|i: int| 0 <= i < a.len() implies xs[i] == ys[i] by {
        let _ = a[i];
    }
    assert(xs =~= ys);
}

/// One left join of rows of every window.
#[verifier::spinoff_prover]
proof fn lemma_left_inside(
    w: World,
    j: formal::Json,
    left: formal::Json,
    last: Link,
    p: means::Plan,
    at: Scope,
    s: Scope,
    any_left: spec_fn(Tuple, Picks) -> bool,
    any_right: spec_fn(Tuple, Bound) -> bool,
    is_left: spec_fn(Tuple, Picks) -> bool,
    is_right: spec_fn(Tuple, Bound) -> bool,
    start: spec_fn(Tuple) -> bool,
    inside: spec_fn(Tuple) -> bool,
    before: Seq<Picks>,
    of: Seq<Bound>,
    meets: spec_fn(Picks) -> bool,
)
    requires
        joins(j, JoinKind::Left, left, last.plan, last.keys, last.tests),
        says_plan(j, p),
        within(at, s),
        gives_inside(w, left, s, any_left, start, before, is_left),
        gives_inside(w, last.plan, s, any_right, inside, of, is_right),
        left_inside(w, last, s, any_left, any_right, is_left, is_right, start, inside, meets),
    ensures
        table(w, p, at) matches Ok(rows) ==> each_is(
            rows,
            |t: Tuple| exists|q: Picks| #[trigger] left_row(any_left, any_right, last.var)(t, q),
        ) && matched(
            rows.filter(start),
            with_or_without(before, last.var, of, meets),
            left_row(is_left, is_right, last.var),
        ),
{
    assert(joins_as(p, JoinKind::Left, left, last.plan, last.keys, last.tests));
    let (pa, pb) = (*p->Join_left, *p->Join_right);
    assert(says_plan(left, pa) && within(at.part(0), s));
    assert(says_plan(last.plan, pb) && within(at.part(1), s));
    if let (Ok(a), Ok(b)) = (table(w, pa, at.part(0)), table(w, pb, at.part(1))) {
        let ys = lemma_some_along(a, any_left);
        let zs = lemma_some_along(b, any_right);
        lemma_link_table(
            w,
            JoinKind::Left,
            j,
            left,
            last.plan,
            last.keys,
            last.tests,
            p,
            at,
            s,
            any_left,
            any_right,
            a,
            b,
            ys,
            zs,
        );
        let passes = |l: Record, r: Record| pass(w, last.keys, last.tests, s, l, r);
        let (pairs, lonely) = (met(a, b, passes, Clash::Left), alone(a, b, passes));
        let rows = pairs + lonely;
        assert(table(w, p, at) == Ok::<Table, Stop>(rows));
        let any = left_row(any_left, any_right, last.var);
        let some = |t: Tuple| exists|q: Picks| #[trigger] any(t, q);
        assert forall|i: int| 0 <= i < rows.len() implies some(#[trigger] rows[i]) by {
            if i < pairs.len() {
                let (x, y) = lemma_met_from(a, b, passes, i);
                assert(any_left(a[x], ys[x]) && any_right(b[y], zs[y]));
                assert(rows[i] == as_one(a[x], b[y], Clash::Left));
                let q = ys[x].insert(last.var, zs[y]);
                assert(joined_row(any_left, any_right, last.var)(rows[i], q));
                assert(any(rows[i], q));
            } else {
                let t = lonely[i - pairs.len()];
                assert(rows[i] == t);
                assert(lonely.contains(t));
                let by_row = |one: Record| kept(b, |row: Record| passes(one, row)).len() == 0;
                lemma_filter_has(a, |one: Tuple| by_row(one.row), t);
                assert(a.contains(t));
                let k = choose|k: int| 0 <= k < a.len() && a[k] == t;
                assert(any_left(a[k], ys[k]));
                assert(any(rows[i], ys[k]));
            }
        }
        assert forall|i: int, k: int| 0 <= i < a.len() && 0 <= k < b.len() implies start(
            #[trigger] as_one(a[i], b[k], Clash::Left),
        ) == start(a[i]) && (start(a[i]) && passes(a[i].row, b[k].row) ==> inside(b[k])) by {
            assert(any_left(a[i], ys[i]) && any_right(b[k], zs[k]));
        }
        lemma_left_filter(a, b, passes, start, inside);
        lemma_met_left(
            a.filter(start),
            b.filter(inside),
            passes,
            is_left,
            is_right,
            before,
            last.var,
            of,
            meets,
        );
    } else {
        opentide_semantics::equation::join_is(w, p, at);
    }
}

/// Whether the zeros leave a row in its window or out of it, as they do where the start is read
/// from a column of an event that has to be there.
pub(super) open spec fn stays_inside(
    any: spec_fn(Tuple, Picks) -> bool,
    one: Input,
    zero: spec_fn(int) -> Value,
    start: spec_fn(Tuple) -> bool,
) -> bool {
    forall|low: Tuple, q: Picks, t: Tuple| #[trigger]
        any(low, q) && #[trigger] is_filled(one, zero, low, t) ==> start(t) == start(low)
}

/// Whether each of some left joins, one after another, is so ([`left_inside`]), and each of their
/// inputs gives the rows of its variable's events that are in the window.
pub(super) open spec fn lefts_inside(
    w: World,
    lasts: Seq<Link>,
    ones: Seq<Input>,
    zero: spec_fn(int, int) -> Value,
    s: Scope,
    any_first: spec_fn(Tuple, Picks) -> bool,
    is_first: spec_fn(Tuple, Picks) -> bool,
    any: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    start: spec_fn(Tuple) -> bool,
    inside: spec_fn(int, Tuple) -> bool,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
) -> bool {
    let vars = vars_of(lasts);
    forall|i: int|
        0 <= i < lasts.len() ==> gives_inside(
            w,
            (#[trigger] lasts[i]).plan,
            s,
            |u: Tuple, b: Bound| any(i, u, b),
            |u: Tuple| inside(i, u),
            of(lasts[i].var),
            |u: Tuple, b: Bound| own(i, u, b),
        ) && left_inside(
            w,
            lasts[i],
            s,
            left_joint(any_first, vars, ones, zero, any, i),
            |u: Tuple, b: Bound| any(i, u, b),
            left_joint(is_first, vars, ones, zero, own, i),
            |u: Tuple, b: Bound| own(i, u, b),
            start,
            |u: Tuple| inside(i, u),
            |p: Picks| with(i, p),
        ) && zeros_worth(w, ones[i], |m: int| zero(i, m)) && stays_inside(
            left_row(
                left_joint(any_first, vars, ones, zero, any, i),
                |u: Tuple, b: Bound| any(i, u, b),
                lasts[i].var,
            ),
            ones[i],
            |m: int| zero(i, m),
            start,
        )
}

/// The rows of the left joins that are in one window.
#[verifier::spinoff_prover]
proof fn lemma_lefts_inside(
    w: World,
    lasts: Seq<Link>,
    ones: Seq<Input>,
    zero: spec_fn(int, int) -> Value,
    n: int,
    m: formal::Json,
    j: formal::Json,
    s: Scope,
    any_first: spec_fn(Tuple, Picks) -> bool,
    is_first: spec_fn(Tuple, Picks) -> bool,
    any: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    start: spec_fn(Tuple) -> bool,
    inside: spec_fn(int, Tuple) -> bool,
    before: Seq<Picks>,
    of: spec_fn(Text) -> Seq<Bound>,
    with: spec_fn(int, Picks) -> bool,
)
    requires
        0 <= n <= lasts.len(),
        left_spine(j, m, lasts, ones, n),
        gives_inside(w, m, s, any_first, start, before, is_first),
        lefts_inside(
            w,
            lasts,
            ones,
            zero,
            s,
            any_first,
            is_first,
            any,
            own,
            start,
            inside,
            of,
            with,
        ),
    ensures
        gives_inside(
            w,
            j,
            s,
            left_joint(any_first, vars_of(lasts), ones, zero, any, n),
            start,
            left_picks(before, vars_of(lasts), of, with, n),
            left_joint(is_first, vars_of(lasts), ones, zero, own, n),
        ),
    decreases n,
{
    if n > 0 {
        let last = lasts[n - 1];
        let vars = vars_of(lasts);
        assert(vars[n - 1] == last.var);
        let (k, below) = choose|k: formal::Json, below: formal::Json|
            #![trigger joins(k, JoinKind::Left, below, last.plan, last.keys, last.tests)]
            zeros_set(j, k, ones[n - 1]) && joins(
                k,
                JoinKind::Left,
                below,
                last.plan,
                last.keys,
                last.tests,
            ) && left_spine(below, m, lasts, ones, n - 1);
        lemma_lefts_inside(
            w,
            lasts,
            ones,
            zero,
            n - 1,
            m,
            below,
            s,
            any_first,
            is_first,
            any,
            own,
            start,
            inside,
            before,
            of,
            with,
        );
        assert forall|p: means::Plan, at: Scope| #[trigger]
            says_plan(j, p) && #[trigger] within(at, s) implies (table(w, p, at) matches Ok(rows)
            ==> each_is(
            rows,
            |t: Tuple|
                exists|b: Picks| #[trigger] left_joint(any_first, vars, ones, zero, any, n)(t, b),
        ) && matched(
            rows.filter(start),
            left_picks(before, vars, of, with, n),
            left_joint(is_first, vars, ones, zero, own, n),
        )) by {
            if let Ok(rows) = table(w, p, at) {
                let (one, zeros) = (ones[n - 1], |i: int| zero(n - 1, i));
                let (q, below_at, less) = lemma_zeros_rows(w, j, k, one, zeros, p, at, rows);
                lemma_left_inside(
                    w,
                    k,
                    below,
                    last,
                    q,
                    below_at,
                    s,
                    left_joint(any_first, vars, ones, zero, any, n - 1),
                    |u: Tuple, b: Bound| any(n - 1, u, b),
                    left_joint(is_first, vars, ones, zero, own, n - 1),
                    |u: Tuple, b: Bound| own(n - 1, u, b),
                    start,
                    |u: Tuple| inside(n - 1, u),
                    left_picks(before, vars, of, with, n - 1),
                    of(last.var),
                    |q: Picks| with(n - 1, q),
                );
                lemma_filled_rows(
                    less,
                    rows,
                    one,
                    zeros,
                    left_row(
                        left_joint(any_first, vars, ones, zero, any, n - 1),
                        |u: Tuple, b: Bound| any(n - 1, u, b),
                        last.var,
                    ),
                    left_row(
                        left_joint(is_first, vars, ones, zero, own, n - 1),
                        |u: Tuple, b: Bound| own(n - 1, u, b),
                        last.var,
                    ),
                    start,
                    left_picks(before, vars, of, with, n),
                );
            }
        }
    }
}

/// The same with a window in `match`: of the rows of the left joins, those whose events that
/// have to be there are in a window are its members there (`keep` leaves the events of the
/// window), one for each, as often. An event outside the window does not keep one of those from
/// standing alone. Premises: what the joins of the events that have to be there give is so
/// (`by_window::lemma_spine_inside` says it of them), and each left join has the window's start
/// as a key ([`lefts_inside`]).
pub(super) proof fn lemma_several_inside(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    order: Seq<Text>,
    lasts: Seq<Link>,
    ones: Seq<Input>,
    zero: spec_fn(int, int) -> Value,
    m: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
    any_first: spec_fn(Tuple, Picks) -> bool,
    is_first: spec_fn(Tuple, Picks) -> bool,
    any: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    start: spec_fn(Tuple) -> bool,
    inside: spec_fn(int, Tuple) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    with: spec_fn(int, Picks) -> bool,
)
    requires
        may_lack(ctx.query) == vars_of(lasts).to_set(),
        groups_read(ctx.query).len() == 0,
        order.no_duplicates(),
        vars_of(lasts).no_duplicates(),
        order.to_set().disjoint(vars_of(lasts).to_set()),
        variables(ctx.query).to_set() == order.to_set().union(vars_of(lasts).to_set()),
        left_spine(j, m, lasts, ones, lasts.len() as int),
        says_plan(j, p),
        within(at, s),
        gives_inside(
            w,
            m,
            s,
            any_first,
            start,
            chosen(order, sifted_of(options_of(ctx, keep), hold), meets, order.len() as int),
            is_first,
        ),
        lefts_inside(
            w,
            lasts,
            ones,
            zero,
            s,
            any_first,
            is_first,
            any,
            own,
            start,
            inside,
            sifted_of(options_of(ctx, keep), hold),
            with,
        ),
        told_apart(ctx, keep, order, vars_of(lasts), hold, meets, with),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows.filter(start),
            joined(ctx, keep),
            row_of_several(
                ctx,
                left_joint(is_first, vars_of(lasts), ones, zero, own, lasts.len() as int),
            ),
        ) && each_is(
            rows,
            |t: Tuple|
                exists|q: Picks| #[trigger]
                    left_joint(any_first, vars_of(lasts), ones, zero, any, lasts.len() as int)(
                        t,
                        q,
                    ),
        ),
{
    let absent = vars_of(lasts);
    let k = lasts.len() as int;
    let of = sifted_of(options_of(ctx, keep), hold);
    let before = chosen(order, of, meets, order.len() as int);
    lemma_lefts_inside(
        w,
        lasts,
        ones,
        zero,
        k,
        m,
        j,
        s,
        any_first,
        is_first,
        any,
        own,
        start,
        inside,
        before,
        of,
        with,
    );
    lemma_several_members(ctx, keep, order, absent, hold, meets, with);
    if let Ok(rows) = table(w, p, at) {
        let is = left_joint(is_first, absent, ones, zero, own, k);
        lemma_picks_members(
            ctx,
            keep,
            rows.filter(start),
            left_picks(before, absent, of, with, k),
            is,
        );
    }
}

/// Whether the keys and tests of each left join are told ([`link_told`]) of the rows before it
/// and of its input's, and the input's zeros are plain.
pub(super) open spec fn lefts_told(
    w: World,
    is_first: spec_fn(Tuple, Picks) -> bool,
    lasts: Seq<Link>,
    ones: Seq<Input>,
    zero: spec_fn(int, int) -> Value,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    with: spec_fn(int, Picks) -> bool,
) -> bool {
    forall|i: int|
        0 <= i < lasts.len() ==> zeros_worth(w, ones[i], |m: int| zero(i, m)) && link_told(
            w,
            (#[trigger] lasts[i]).keys,
            lasts[i].tests,
            s,
            left_joint(is_first, vars_of(lasts), ones, zero, own, i),
            |u: Tuple, b: Bound| own(i, u, b),
            lasts[i].var,
            |p: Picks| with(i, p),
        )
}

/// The rows of a query of which several variables may have no event, each joined by a left join
/// behind those that have to have one, with no window in `match`: they are the members of
/// `joined`, one for each, as often. The premises are those of [`lemma_spine_rows`] for the joins
/// of the others, the same of each left join, and that the events may be told of one by one
/// ([`told_apart`]).
#[verifier::spinoff_prover]
pub(super) proof fn lemma_several_rows(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    links: Seq<Link>,
    lasts: Seq<Link>,
    ones: Seq<Input>,
    zero: spec_fn(int, int) -> Value,
    m: formal::Json,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    theirs: spec_fn(int, Tuple, Bound) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    with: spec_fn(int, Picks) -> bool,
)
    requires
        may_lack(ctx.query) == vars_of(lasts).to_set(),
        groups_read(ctx.query).len() == 0,
        links.len() > 0,
        vars_of(links).no_duplicates(),
        vars_of(lasts).no_duplicates(),
        vars_of(links).to_set().disjoint(vars_of(lasts).to_set()),
        variables(ctx.query).to_set() == vars_of(links).to_set().union(vars_of(lasts).to_set()),
        spine(m, links, links.len() as int),
        left_spine(j, m, lasts, ones, lasts.len() as int),
        says_plan(j, p),
        within(at, s),
        inputs_told(w, links, s, sifted_of(options_of(ctx, keep), hold), own),
        links_told(w, links, s, own, meets),
        forall|q: Picks| #[trigger] meets(0, q),
        inputs_told(w, lasts, s, sifted_of(options_of(ctx, keep), hold), theirs),
        lefts_told(
            w,
            joint(vars_of(links), own, links.len() as int),
            lasts,
            ones,
            zero,
            s,
            theirs,
            with,
        ),
        told_apart(ctx, keep, vars_of(links), vars_of(lasts), hold, meets, with),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_several(
                ctx,
                left_joint(
                    joint(vars_of(links), own, links.len() as int),
                    vars_of(lasts),
                    ones,
                    zero,
                    theirs,
                    lasts.len() as int,
                ),
            ),
        ),
{
    let (vars, n) = (vars_of(links), links.len() as int);
    let of = sifted_of(options_of(ctx, keep), hold);
    let is = joint(vars, own, n);
    let all = |t: Tuple| true;
    let each = |i: int, u: Tuple| true;
    assert(gives_inside(w, m, s, is, all, chosen(vars, of, meets, n), is)) by {
        assert forall|q: means::Plan, here: Scope| #[trigger]
            says_plan(m, q) && #[trigger] within(here, s) implies (table(w, q, here) matches Ok(
            rows,
        ) ==> each_is(rows, |t: Tuple| exists|b: Picks| #[trigger] is(t, b)) && matched(
            rows.filter(all),
            chosen(vars, of, meets, n),
            is,
        )) by {
            lemma_spine_rows(w, links, n, m, q, here, s, of, own, meets);
            if let Ok(rows) = table(w, q, here) {
                lemma_all_matched(rows, chosen(vars, of, meets, n), is);
            }
        }
    }
    assert(lefts_inside(w, lasts, ones, zero, s, is, is, theirs, theirs, all, each, of, with)) by {
        assert forall|i: int| 0 <= i < lasts.len() implies gives_inside(
            w,
            (#[trigger] lasts[i]).plan,
            s,
            |u: Tuple, b: Bound| theirs(i, u, b),
            |u: Tuple| each(i, u),
            of(lasts[i].var),
            |u: Tuple, b: Bound| theirs(i, u, b),
        ) by {
            let ones = |u: Tuple, b: Bound| theirs(i, u, b);
            assert forall|q: means::Plan, here: Scope| #[trigger]
                says_plan(lasts[i].plan, q) && #[trigger] within(here, s) implies (table(
                w,
                q,
                here,
            ) matches Ok(rows) ==> each_is(rows, |t: Tuple| exists|b: Bound| #[trigger] ones(t, b))
                && matched(rows.filter(|u: Tuple| each(i, u)), of(lasts[i].var), ones)) by {
                if let Ok(rows) = table(w, q, here) {
                    lemma_all_matched(rows, of(lasts[i].var), ones);
                    lemma_filter_same(rows, |u: Tuple| each(i, u), all);
                }
            }
        }
    }
    lemma_several_inside(
        ctx,
        keep,
        w,
        vars,
        lasts,
        ones,
        zero,
        m,
        j,
        p,
        at,
        s,
        is,
        is,
        theirs,
        theirs,
        all,
        each,
        hold,
        meets,
        with,
    );
    if let Ok(rows) = table(w, p, at) {
        lemma_filter_all(rows, all);
    }
}

/// Rows that are those of some things are each one's, also where all are kept.
proof fn lemma_all_matched<B>(rows: Table, of: Seq<B>, is: spec_fn(Tuple, B) -> bool)
    requires
        matched(rows, of, is),
    ensures
        each_is(rows, |t: Tuple| exists|b: B| #[trigger] is(t, b)),
        matched(rows.filter(|t: Tuple| true), of, is),
{
    let ys = choose|ys: Seq<B>| #[trigger]
        along(rows, ys, is) && ys.to_multiset() == of.to_multiset();
    let some = |t: Tuple| exists|b: B| #[trigger] is(t, b);
    assert forall|i: int| 0 <= i < rows.len() implies some(#[trigger] rows[i]) by {
        assert(is(rows[i], ys[i]));
    }
    lemma_filter_all(rows, |t: Tuple| true);
}

} // verus!
