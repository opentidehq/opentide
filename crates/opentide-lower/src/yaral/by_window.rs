//! The joins of a query with a window in `match`, one window at a time.
//!
//! With blocks or hops the rows of each input have the start of their window in `$ws`, and the
//! joins have it as a key. What is proved ([`lemma_window_rows`]): of the rows of the joins, those
//! whose `$ws` is the start of a window of the meaning are its members there, as often. The rows
//! that are in one window ([`all_inside`]) are the joins of the rows of each input that are in
//! it, whatever other windows there are ([`lemma_spine_inside`]); and in each row of the joins the
//! events are all in one window ([`lemma_one_start`]), so it does not matter on which event the
//! start is read. Every event has to be there, as in `linked`.
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, holds, one, value_at};
use opentide_semantics::words::Clash;
use opentide_yaral::reading::Window as Matched;
use vstd::prelude::*;

use super::carried::{
    above, carried_row, has_as, is_carried, lemma_field_gives, lemma_not_above, only_carried,
};
use super::chosen::{
    all_picks, chosen, lemma_chosen_step, lemma_filter_same, lemma_picks_named,
    lemma_spread_filter, lemma_spread_from, lemma_spread_same, lemma_spread_some, passes_upto,
    spread, with_those,
};
use super::columns::reads;
use super::fed::{Fed, fed_right, held_by, own_hold};
use super::fields::Input;
use super::fits::{has_own, read_term};
use super::joins::{events_at, in_blocks, inputs_of, joined_as, link_on, may_time, of_window};
use super::joint::{
    lemma_above_apart, lemma_joint_rows, named_apart, of_placeholder, row_of_pick, rows_apart,
};
use super::linked::{
    Chained, Said, agreed, all_told, given_to, held_of, held_told, input_at, inputs_at,
    lemma_carried_name, lemma_column_at, lemma_left, lemma_link_tells, lemma_links_read,
    lemma_links_told, lemma_passes_agreed, lemma_row_held, lemma_told_less, lemma_worth_is,
    link_read, mark, may_join, placed, shows, starts_told,
};
use super::matched::{along, matched};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Bound, Ctx as MeansCtx, Picks, joined, options};
use super::meaning::stages::groups::{Span, keeps, nanos, spans_of};
use super::meaning::stages::reads::variables;
use super::members::{
    each_holds, lemma_members_rows, member_of, options_of, row_of_member, sifted_of, stands,
};
use super::paired::{
    Link, joined_row, joins, joins_as, joint, key_values, lemma_first_rows, lemma_link_table,
    lemma_met_matched, link_tells, link_told, links_told, pass, spine, vars_of,
};
use super::query::{Events, Window};
use super::read_rows::row_is;
use super::spans::{Lie, lies};
use super::windowed::{
    any_row, clocked, feeds_paned, in_pane, lemma_pane_known, lemma_paned_rows, of_some_pane,
    paned_in_some, paned_row, starts_some, under_window,
};
use super::{Ctx, Lowering};
use crate::form::{Predicate, Term};
use crate::made::says_plan;
use crate::told::joined::lemma_pair_columns;
use crate::told::met::{as_one, met};
use crate::told::rows::within;
use crate::words::JoinKind;

verus! {

// ---- One join
/// Whether each of some rows is one of these.
pub(super) open spec fn each_is(rows: Table, is: spec_fn(Tuple) -> bool) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> is(#[trigger] rows[i])
}

/// Some rows that each stand for something do so together.
pub(super) proof fn lemma_some_along<B>(rows: Table, is: spec_fn(Tuple, B) -> bool) -> (ys: Seq<B>)
    requires
        each_is(rows, |t: Tuple| exists|b: B| #[trigger] is(t, b)),
    ensures
        along(rows, ys, is),
{
    let some = |t: Tuple| exists|b: B| #[trigger] is(t, b);
    let ys = Seq::new(rows.len(), |i: int| choose|b: B| #[trigger] is(rows[i], b));
    assert forall|i: int| 0 <= i < rows.len() implies is(#[trigger] rows[i], ys[i]) by {
        assert(some(rows[i]));
    }
    ys
}

/// The right rows that go with a left one, each with it.
pub(super) open spec fn beside_each(b: Table, passes: spec_fn(Record, Record) -> bool) -> spec_fn(
    Tuple,
) -> Table {
    |t: Tuple|
        b.filter(|u: Tuple| passes(t.row, u.row)).map_values(|u: Tuple| as_one(t, u, Clash::Left))
}

/// A join as what each left row gives.
proof fn lemma_met_spread(a: Table, b: Table, passes: spec_fn(Record, Record) -> bool)
    ensures
        met(a, b, passes, Clash::Left) == spread(a, beside_each(b, passes)),
{
    let xs = Seq::new(
        a.len(),
        |i: int|
            crate::told::kept(b, |row: Record| passes(a[i].row, row)).map_values(
                |r: Tuple| as_one(a[i], r, Clash::Left),
            ),
    );
    let ys = a.map_values(beside_each(b, passes));
    assert forall|i: int| 0 <= i < a.len() implies xs[i] == ys[i] by {
        let of_row = |row: Record| passes(a[i].row, row);
        lemma_filter_same(b, |one: Tuple| of_row(one.row), |u: Tuple| passes(a[i].row, u.row));
        assert(xs[i] =~= ys[i]);
    }
    assert(xs =~= ys);
}

/// Each row of a join is one of the left with one of the right that it goes with.
pub(super) proof fn lemma_met_from(
    a: Table,
    b: Table,
    passes: spec_fn(Record, Record) -> bool,
    n: int,
) -> (at: (int, int))
    requires
        0 <= n < met(a, b, passes, Clash::Left).len(),
    ensures
        0 <= at.0 < a.len(),
        0 <= at.1 < b.len(),
        passes(a[at.0].row, b[at.1].row),
        met(a, b, passes, Clash::Left)[n] == as_one(a[at.0], b[at.1], Clash::Left),
{
    lemma_met_spread(a, b, passes);
    let (i, k) = lemma_spread_from(a, beside_each(b, passes), n);
    let f = |u: Tuple| passes(a[i].row, u.row);
    let some = b.filter(f);
    b.lemma_filter_contains_rev(f, some[k]);
    let m = choose|m: int| 0 <= m < b.len() && b[m] == some[k];
    assert(f(b[m])) by {
        assert(some.contains(some[k]));
        opentide_semantics::algebra::seqs::lemma_filter_has(b, f, some[k]);
    }
    (i, m)
}

/// What a test leaves of some rows that were filtered and turned, where it says of each what
/// `c` does and whether `g` holds of it.
proof fn lemma_turned_filter(
    b: Table,
    p: spec_fn(Tuple) -> bool,
    m: spec_fn(Tuple) -> Tuple,
    h: spec_fn(Tuple) -> bool,
    g: spec_fn(Tuple) -> bool,
    c: bool,
)
    requires
        forall|i: int| 0 <= i < b.len() ==> h(m(#[trigger] b[i])) == (c && g(b[i])),
    ensures
        b.filter(p).map_values(m).filter(h) == if c {
            b.filter(g).filter(p).map_values(m)
        } else {
            Seq::empty()
        },
    decreases b.len(),
{
    reveal(Seq::filter);
    if b.len() == 0 {
        assert(b.filter(p).map_values(m) =~= Seq::empty());
        assert(b.filter(g).filter(p).map_values(m) =~= Seq::empty());
    } else {
        let (less, u) = (b.drop_last(), b.last());
        assert(b[b.len() - 1] == u);
        assert forall|i: int| 0 <= i < less.len() implies h(m(#[trigger] less[i])) == (c && g(
            less[i],
        )) by {
            assert(less[i] == b[i]);
        }
        lemma_turned_filter(less, p, m, h, g, c);
        let (x, y) = (less.filter(p), less.filter(g));
        assert(x.push(u).map_values(m) =~= x.map_values(m).push(m(u)));
        assert(x.map_values(m).push(m(u)).drop_last() =~= x.map_values(m));
        assert(y.push(u).drop_last() =~= y);
        assert(y.filter(p).push(u).map_values(m) =~= y.filter(p).map_values(m).push(m(u)));
    }
}

/// The rows of a join of which a test holds, where it holds of two rows as one if one test does
/// of the left and one of the right, are the join of the rows of which those hold.
pub(super) proof fn lemma_met_filter(
    a: Table,
    b: Table,
    passes: spec_fn(Record, Record) -> bool,
    f: spec_fn(Tuple) -> bool,
    g: spec_fn(Tuple) -> bool,
    h: spec_fn(Tuple) -> bool,
)
    requires
        forall|i: int, k: int|
            0 <= i < a.len() && 0 <= k < b.len() ==> h(#[trigger] as_one(a[i], b[k], Clash::Left))
                == (f(a[i]) && g(b[k])),
    ensures
        met(a, b, passes, Clash::Left).filter(h) == met(
            a.filter(f),
            b.filter(g),
            passes,
            Clash::Left,
        ),
{
    let each = beside_each(b, passes);
    let less = beside_each(b.filter(g), passes);
    let left = |t: Tuple| each(t).filter(h);
    lemma_met_spread(a, b, passes);
    lemma_met_spread(a.filter(f), b.filter(g), passes);
    lemma_spread_filter(a, each, h);
    assert forall|i: int| 0 <= i < a.len() implies left(#[trigger] a[i]) == if f(a[i]) {
        less(a[i])
    } else {
        Seq::empty()
    } by {
        let t = a[i];
        let m = |u: Tuple| as_one(t, u, Clash::Left);
        assert forall|k: int| 0 <= k < b.len() implies h(m(#[trigger] b[k])) == (f(t) && g(
            b[k],
        )) by {
            assert(h(as_one(a[i], b[k], Clash::Left)) == (f(a[i]) && g(b[k])));
        }
        lemma_turned_filter(b, |u: Tuple| passes(t.row, u.row), m, h, g, f(t));
    }
    lemma_spread_some(a, f, left);
    let some = a.filter(f);
    assert forall|i: int| 0 <= i < some.len() implies left(#[trigger] some[i]) == less(some[i]) by {
        a.lemma_filter_contains_rev(f, some[i]);
        assert(some.contains(some[i]));
        opentide_semantics::algebra::seqs::lemma_filter_has(a, f, some[i]);
        let k = choose|k: int| 0 <= k < a.len() && a[k] == some[i];
        assert(left(a[k]) == less(a[k]));
    }
    lemma_spread_same(some, left, less);
}

// ---- One join after another
/// Whether a row is one of the joins of the first `n` inputs, by what the rows of each are
/// (`all`): of rows that pass every join.
pub(super) open spec fn reached(
    w: World,
    links: Seq<Link>,
    s: Scope,
    all: spec_fn(int, Tuple, Bound) -> bool,
    n: int,
    t: Tuple,
) -> bool
    decreases n,
{
    if n <= 1 {
        exists|b: Bound| #[trigger] all(0, t, b)
    } else {
        exists|a: Tuple, u: Tuple, b: Bound|
            t == #[trigger] as_one(a, u, Clash::Left) && reached(w, links, s, all, n - 1, a)
                && #[trigger] all(n - 1, u, b) && pass(
                w,
                links[n - 1].keys,
                links[n - 1].tests,
                s,
                a.row,
                u.row,
            )
    }
}

/// Such a row is that of some picks.
pub(super) proof fn lemma_reached_joint(
    w: World,
    links: Seq<Link>,
    s: Scope,
    all: spec_fn(int, Tuple, Bound) -> bool,
    n: int,
    t: Tuple,
) -> (p: Picks)
    requires
        1 <= n <= links.len(),
        reached(w, links, s, all, n, t),
    ensures
        joint(vars_of(links), all, n)(t, p),
    decreases n,
{
    let vars = vars_of(links);
    if n == 1 {
        let b = choose|b: Bound| #[trigger] all(0, t, b);
        Map::<Text, Bound>::empty().insert(vars[0], b)
    } else {
        let (a, u, b) = choose|a: Tuple, u: Tuple, b: Bound|
            t == #[trigger] as_one(a, u, Clash::Left) && reached(w, links, s, all, n - 1, a)
                && #[trigger] all(n - 1, u, b) && pass(
                w,
                links[n - 1].keys,
                links[n - 1].tests,
                s,
                a.row,
                u.row,
            );
        let q = lemma_reached_joint(w, links, s, all, n - 1, a);
        let ones = |u: Tuple, b: Bound| all(n - 1, u, b);
        assert(ones(u, b));
        let p = q.insert(vars[n - 1], b);
        assert(joined_row(joint(vars, all, n - 1), ones, vars[n - 1])(t, p));
        p
    }
}

/// Whether each input has, wherever its plan stands, rows that `all` knows, and among them, as
/// those in the window (`inside`), the rows of its variable's events there.
pub(super) open spec fn inputs_inside(
    w: World,
    links: Seq<Link>,
    s: Scope,
    of: spec_fn(Text) -> Seq<Bound>,
    all: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    inside: spec_fn(int, Tuple) -> bool,
) -> bool {
    forall|i: int, p: means::Plan, at: Scope|
        #![trigger links[i], table(w, p, at)]
        0 <= i < links.len() && says_plan(links[i].plan, p) && within(at, s) ==> (table(
            w,
            p,
            at,
        ) matches Ok(rows) ==> each_is(rows, |u: Tuple| exists|b: Bound| #[trigger] all(i, u, b))
            && matched(
            rows.filter(|u: Tuple| inside(i, u)),
            of(links[i].var),
            |u: Tuple, b: Bound| own(i, u, b),
        ))
}

/// Whether a row of the first `n` inputs is in the window where the row of each is.
pub(super) open spec fn all_inside(
    links: Seq<Link>,
    all: spec_fn(int, Tuple, Bound) -> bool,
    inside: spec_fn(int, Tuple) -> bool,
    whole: spec_fn(int, Tuple) -> bool,
) -> bool {
    &&& forall|t: Tuple, b: Bound| #[trigger] all(0, t, b) ==> whole(1, t) == inside(0, t)
    &&& forall|n: int, t: Tuple, p: Picks, u: Tuple, b: Bound|
        #![trigger joint(vars_of(links), all, n)(t, p), all(n, u, b)]
        1 <= n < links.len() && joint(vars_of(links), all, n)(t, p) && all(n, u, b) ==> whole(
            n + 1,
            as_one(t, u, Clash::Left),
        ) == (whole(n, t) && inside(n, u))
}

/// Whether the keys and tests of each join are told of the rows of every window, and of those in
/// one window that they let through what `meets` does.
pub(super) open spec fn links_inside(
    w: World,
    links: Seq<Link>,
    s: Scope,
    all: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
) -> bool {
    let vars = vars_of(links);
    forall|i: int|
        0 < i < links.len() ==> {
            &&& link_tells(
                w,
                (#[trigger] links[i]).keys,
                links[i].tests,
                s,
                joint(vars, all, i),
                |u: Tuple, b: Bound| all(i, u, b),
            )
            &&& forall|t: Tuple, p: Picks, u: Tuple, b: Bound| #[trigger]
                joint(vars, own, i)(t, p) && #[trigger] own(i, u, b) ==> pass(
                    w,
                    links[i].keys,
                    links[i].tests,
                    s,
                    t.row,
                    u.row,
                ) == meets(i, p.insert(links[i].var, b))
        }
}

/// The rows of the joins that are in one window are the ways to give each variable one of its
/// rows there that pass every join, as often; and each row of the joins, in whichever window,
/// passed them all.
pub(super) proof fn lemma_spine_inside(
    w: World,
    links: Seq<Link>,
    n: int,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
    of: spec_fn(Text) -> Seq<Bound>,
    all: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    inside: spec_fn(int, Tuple) -> bool,
    whole: spec_fn(int, Tuple) -> bool,
    meets: spec_fn(int, Picks) -> bool,
)
    requires
        spine(j, links, n),
        1 <= n <= links.len(),
        says_plan(j, p),
        within(at, s),
        vars_of(links).no_duplicates(),
        inputs_inside(w, links, s, of, all, own, inside),
        all_inside(links, all, inside, whole),
        links_inside(w, links, s, all, own, meets),
        forall|q: Picks| #[trigger] meets(0, q),
    ensures
        table(w, p, at) matches Ok(rows) ==> each_is(
            rows,
            |t: Tuple| reached(w, links, s, all, n, t),
        ) && matched(
            rows.filter(|t: Tuple| whole(n, t)),
            chosen(vars_of(links), of, meets, n),
            joint(vars_of(links), own, n),
        ),
    decreases n,
{
    let vars = vars_of(links);
    if n == 1 {
        if let Ok(rows) = table(w, p, at) {
            assert(links[0].var == vars[0]);
            let some = |u: Tuple| exists|b: Bound| #[trigger] all(0, u, b);
            let reach = |t: Tuple| reached(w, links, s, all, 1, t);
            assert forall|i: int| 0 <= i < rows.len() implies reach(#[trigger] rows[i]) && whole(
                1,
                rows[i],
            ) == inside(0, rows[i]) by {
                assert(some(rows[i]));
            }
            lemma_filter_same(rows, |u: Tuple| inside(0, u), |t: Tuple| whole(1, t));
            lemma_first_rows(vars, of, own, meets, rows.filter(|t: Tuple| whole(1, t)));
        }
    } else {
        let link = links[n - 1];
        let m = choose|m: formal::Json| #[trigger]
            joins(j, JoinKind::Inner, m, link.plan, link.keys, link.tests) && spine(
                m,
                links,
                n - 1,
            );
        assert(joins_as(p, JoinKind::Inner, m, link.plan, link.keys, link.tests));
        let (pa, pb) = (*p->Join_left, *p->Join_right);
        lemma_spine_inside(
            w,
            links,
            n - 1,
            m,
            pa,
            at.part(0),
            s,
            of,
            all,
            own,
            inside,
            whole,
            meets,
        );
        assert(vars[n - 1] == link.var);
        assert(says_plan(links[n - 1].plan, pb));
        assert(within(at.part(1), s));
        let any_left = joint(vars, all, n - 1);
        let any_right = |u: Tuple, b: Bound| all(n - 1, u, b);
        assert(link_tells(w, links[n - 1].keys, link.tests, s, any_left, any_right));
        if let (Ok(a), Ok(b)) = (table(w, pa, at.part(0)), table(w, pb, at.part(1))) {
            let reach = |t: Tuple| reached(w, links, s, all, n - 1, t);
            let some_left = |t: Tuple| exists|q: Picks| #[trigger] any_left(t, q);
            let some_right = |u: Tuple| exists|c: Bound| #[trigger] any_right(u, c);
            let known = |u: Tuple| exists|c: Bound| #[trigger] all(n - 1, u, c);
            assert forall|i: int| 0 <= i < a.len() implies some_left(#[trigger] a[i]) by {
                assert(reach(a[i]));
                let q = lemma_reached_joint(w, links, s, all, n - 1, a[i]);
                assert(any_left(a[i], q));
            }
            assert forall|i: int| 0 <= i < b.len() implies some_right(#[trigger] b[i]) by {
                assert(known(b[i]));
                let c = choose|c: Bound| #[trigger] all(n - 1, b[i], c);
                assert(any_right(b[i], c));
            }
            let ys = lemma_some_along(a, any_left);
            let zs = lemma_some_along(b, any_right);
            lemma_link_table(
                w,
                JoinKind::Inner,
                j,
                m,
                link.plan,
                link.keys,
                link.tests,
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
            let passes = |l: Record, r: Record| pass(w, link.keys, link.tests, s, l, r);
            let rows = met(a, b, passes, Clash::Left);
            assert(table(w, p, at) == Ok::<Table, Stop>(rows));
            let reach_all = |t: Tuple| reached(w, links, s, all, n, t);
            assert forall|i: int| 0 <= i < rows.len() implies reach_all(#[trigger] rows[i]) by {
                let (x, y) = lemma_met_from(a, b, passes, i);
                assert(reach(a[x]));
                assert(known(b[y]));
                let c = choose|c: Bound| #[trigger] all(n - 1, b[y], c);
                assert(rows[i] == as_one(a[x], b[y], Clash::Left) && all(n - 1, b[y], c));
            }
            let f = |t: Tuple| whole(n - 1, t);
            let g = |u: Tuple| inside(n - 1, u);
            let h = |t: Tuple| whole(n, t);
            assert forall|i: int, k: int| 0 <= i < a.len() && 0 <= k < b.len() implies h(
                #[trigger] as_one(a[i], b[k], Clash::Left),
            ) == (f(a[i]) && g(b[k])) by {
                assert(any_left(a[i], ys[i]) && any_right(b[k], zs[k]));
                assert(all(n - 1, b[k], zs[k]));
            }
            lemma_met_filter(a, b, passes, f, g, h);
            let (is_left, is_right) = (
                joint(vars, own, n - 1),
                |u: Tuple, b: Bound| own(n - 1, u, b),
            );
            let before = chosen(vars, of, meets, n - 1);
            let last = |q: Picks| meets(n - 1, q);
            let ps = choose|ps: Seq<Picks>| #[trigger]
                along(a.filter(f), ps, is_left) && ps.to_multiset() == before.to_multiset();
            let bs = choose|bs: Seq<Bound>| #[trigger]
                along(b.filter(g), bs, is_right) && bs.to_multiset() == of(link.var).to_multiset();
            assert forall|t: Tuple, q: Picks, u: Tuple, c: Bound| #[trigger]
                is_left(t, q) && #[trigger] is_right(u, c) implies passes(t.row, u.row) == last(
                q.insert(link.var, c),
            ) by {
                assert(own(n - 1, u, c));
                assert(links[n - 1].keys == link.keys);
            }
            lemma_met_matched(
                a.filter(f),
                b.filter(g),
                passes,
                is_left,
                is_right,
                ps,
                bs,
                before,
                link.var,
                of(link.var),
                last,
            );
            lemma_chosen_step(vars, of, meets, n - 1);
        } else {
            opentide_semantics::equation::join_is(w, p, at);
        }
    }
}

// ---- The inputs in one window and in all
/// Whether a row is one that a join takes of an input, in some window.
pub(super) open spec fn all_panes(feds: Seq<Fed>, panes: Seq<Option<Lie>>) -> spec_fn(
    int,
    Tuple,
    Bound,
) -> bool {
    |i: int, u: Tuple, b: Bound| paned_in_some(feds[i], panes[i], u, b)
}

/// Whether it is one in the window that starts at a time.
pub(super) open spec fn one_pane(feds: Seq<Fed>, panes: Seq<Option<Lie>>, start: int) -> spec_fn(
    int,
    Tuple,
    Bound,
) -> bool {
    |i: int, u: Tuple, b: Bound| paned_row(feds[i], panes[i], start, u, b)
}

/// Whether the event of each of the first `n` inputs is in the window that starts at a time.
pub(super) open spec fn all_start(feds: Seq<Fed>, panes: Seq<Option<Lie>>, start: int) -> spec_fn(
    int,
    Tuple,
) -> bool {
    |n: int, t: Tuple| forall|k: int| 0 <= k < n ==> #[trigger] in_pane(feds[k], panes[k], start, t)
}

/// A row that a join takes of an input with windows has the start of its own.
pub(super) proof fn lemma_pane_start(f: Fed, l: Lie, start: int, u: Tuple, b: Bound)
    requires
        paned_row(f, Some(l), start, u, b),
        has_own(f.reads.input.source),
    ensures
        value_at(u.row, above(f.reads.input, "$ws"@)) == Value::Time(start),
{
    let low = choose|low: Tuple| #[trigger]
        row_is(f.reads, low, b) && u.behind == low.behind && carried_row(
            f.reads.input,
            f.names,
            under_window(Some(l), start, low).row,
            u.row,
        ) && only_carried(f.reads.input, f.names, u.row);
    let mid = under_window(Some(l), start, low);
    super::spans::lemma_stamped(l, low, start);
    reveal_strlit("$ph.");
    reveal_strlit("$ws");
    assert(is_carried(f.reads.input, "$ws"@));
    assert(!"$ph."@.is_prefix_of("$ws"@)) by {
        if "$ph."@.is_prefix_of("$ws"@) {
            assert("$ph."@.len() <= "$ws"@.len());
        }
    }
    assert(has_as(u.row, above(f.reads.input, "$ws"@), mid.row, "$ws"@));
    lemma_column_at(mid.row, "$ws"@);
}

/// Two rows as one have the columns of each input as the one of them that has it.
pub(super) proof fn lemma_beside_columns(
    inputs: Seq<Input>,
    vars: Seq<Text>,
    all: spec_fn(int, Tuple, Bound) -> bool,
    n: int,
    t: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    k: int,
    name: Text,
)
    requires
        1 <= n < vars.len(),
        vars.len() == inputs.len(),
        vars.no_duplicates(),
        named_apart(inputs),
        rows_apart(inputs, all),
        joint(vars, all, n)(t, p),
        all(n, u, b),
        0 <= k <= n,
    ensures
        value_at(as_one(t, u, Clash::Left).row, above(inputs[k], name)) == value_at(
            if k < n {
                t.row
            } else {
                u.row
            },
            above(inputs[k], name),
        ),
{
    let full = above(inputs[k], name);
    let rows = lemma_joint_rows(inputs, vars, all, n, t, p);
    lemma_pair_columns(t.row, u.row, Clash::Left, full);
    if of_placeholder(full) {
        lemma_not_above(inputs[k], name, full);
    }
    if k < n {
        if holds(u.row, full) {
            let of = choose|of: Text| full == #[trigger] above(inputs[n], of);
            lemma_above_apart(inputs, k, n, name, of);
        }
    } else if holds(t.row, full) {
        let (m, of) = choose|m: int, of: Text|
            0 <= m < n && full == #[trigger] above(inputs[m], of);
        lemma_above_apart(inputs, k, m, name, of);
    }
}

/// What is asked of the inputs of joins with windows of blocks or hops: each has the plan of its
/// rows with the windows on them, where it is events, and all that `fed::fed_right` asks.
pub(super) open spec fn paned_right(
    l: Lowering,
    chain: Chained,
    window: Window,
    w: World,
    s: Scope,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
) -> bool {
    &&& feds.len() == links.len()
    &&& panes.len() == links.len()
    &&& in_blocks(window)
    &&& 0 < window.seconds
    &&& nanos(window.seconds as int) <= i64::MAX
    &&& asked.seconds == Some(window.seconds)
    &&& lies(ctx.base.env, asked, lie)
    &&& w.env == ctx.base.env
    &&& forall|i: int|
        0 <= i < links.len() ==> {
            &&& feeds_paned(#[trigger] feds[i], panes[i], window.seconds as int, links[i].plan)
            &&& fed_right(ctx, any_row(), links[i].var, feds[i])
            &&& clocked(ctx, links[i].var, feds[i], panes[i])
            &&& feds[i].reads.world == w
            &&& feds[i].reads.at == s
            &&& feds[i].reads.input == input_at(l, chain, i)
            &&& panes[i] == if events_at(l, chain[i].0 as int) {
                Some(lie)
            } else {
                None
            }
        }
}

/// The starts of two inputs in a row of a join are those in the rows that it is of.
proof fn lemma_beside_starts(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    n: int,
    a: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    k: int,
)
    requires
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
        links.len() == chain.len(),
        1 <= n < links.len(),
        joint(vars_of(links), all_panes(feds, panes), n)(a, p),
        all_panes(feds, panes)(n, u, b),
        0 <= k <= n,
    ensures
        value_at(as_one(a, u, Clash::Left).row, above(input_at(l, chain, k), "$ws"@)) == value_at(
            if k < n {
                a.row
            } else {
                u.row
            },
            above(input_at(l, chain, k), "$ws"@),
        ),
{
    let inputs = inputs_at(l, chain);
    assert(inputs[k] == input_at(l, chain, k));
    lemma_beside_columns(inputs, vars_of(links), all_panes(feds, panes), n, a, p, u, b, k, "$ws"@);
}

/// In each row of the joins the events are all in one window: `$ws` is a key.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_start(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    n: int,
    t: Tuple,
    k: int,
    m: int,
)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
        joined_as(l, events, Some(window), chain, links),
        forall|i: int| 0 < i < links.len() ==> link_read(#[trigger] links[i]),
        links.len() == chain.len(),
        1 <= n <= links.len(),
        reached(w, links, s, all_panes(feds, panes), n, t),
        0 <= k < n,
        0 <= m < n,
        panes[k] is Some,
        panes[m] is Some,
    ensures
        value_at(t.row, above(input_at(l, chain, k), "$ws"@)) == value_at(
            t.row,
            above(input_at(l, chain, m), "$ws"@),
        ),
    decreases n, 1int,
{
    hide(all_told);
    hide(paned_right);
    hide(joined_as);
    hide(input_at);
    let all = all_panes(feds, panes);
    if m < k {
        lemma_later_start(
            l,
            events,
            window,
            chain,
            w,
            s,
            x,
            ctx,
            asked,
            lie,
            links,
            feds,
            panes,
            n,
            t,
            m,
            k,
        );
    } else if k < m {
        lemma_later_start(
            l,
            events,
            window,
            chain,
            w,
            s,
            x,
            ctx,
            asked,
            lie,
            links,
            feds,
            panes,
            n,
            t,
            k,
            m,
        );
    }
}

/// The same of an input and a later one.
#[verifier::spinoff_prover]
proof fn lemma_later_start(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    n: int,
    t: Tuple,
    k: int,
    m: int,
)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
        joined_as(l, events, Some(window), chain, links),
        forall|i: int| 0 < i < links.len() ==> link_read(#[trigger] links[i]),
        links.len() == chain.len(),
        1 <= n <= links.len(),
        reached(w, links, s, all_panes(feds, panes), n, t),
        0 <= k < m < n,
        panes[k] is Some,
        panes[m] is Some,
    ensures
        value_at(t.row, above(input_at(l, chain, k), "$ws"@)) == value_at(
            t.row,
            above(input_at(l, chain, m), "$ws"@),
        ),
    decreases n, 0int,
{
    hide(all_told);
    hide(paned_right);
    hide(joined_as);
    hide(input_at);
    let all = all_panes(feds, panes);
    let i = n - 1;
    let (a, u, b) = choose|a: Tuple, u: Tuple, b: Bound|
        t == #[trigger] as_one(a, u, Clash::Left) && reached(w, links, s, all, n - 1, a)
            && #[trigger] all(n - 1, u, b) && pass(
            w,
            links[n - 1].keys,
            links[n - 1].tests,
            s,
            a.row,
            u.row,
        );
    let p = lemma_reached_joint(w, links, s, all, i, a);
    lemma_beside_starts(l, events, window, chain, w, s, x, links, feds, panes, i, a, p, u, b, k);
    lemma_beside_starts(l, events, window, chain, w, s, x, links, feds, panes, i, a, p, u, b, m);
    if m < i {
        lemma_one_start(
            l,
            events,
            window,
            chain,
            w,
            s,
            x,
            ctx,
            asked,
            lie,
            links,
            feds,
            panes,
            i,
            a,
            k,
            m,
        );
    } else {
        let o = lemma_window_agrees(
            l,
            events,
            window,
            chain,
            w,
            s,
            x,
            ctx,
            asked,
            lie,
            links,
            feds,
            panes,
            i,
            a,
            p,
            u,
            b,
            k,
        );
        lemma_one_start(
            l,
            events,
            window,
            chain,
            w,
            s,
            x,
            ctx,
            asked,
            lie,
            links,
            feds,
            panes,
            i,
            a,
            k,
            o,
        );
    }
}

/// The key of the window is the same on both sides of a join.
proof fn lemma_window_agrees(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    i: int,
    a: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    k: int,
) -> (o: int)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
        joined_as(l, events, Some(window), chain, links),
        0 < i < links.len(),
        link_read(links[i]),
        joint(vars_of(links), all_panes(feds, panes), i)(a, p),
        all_panes(feds, panes)(i, u, b),
        pass(w, links[i].keys, links[i].tests, s, a.row, u.row),
        0 <= k < i,
        panes[k] is Some,
        panes[i] is Some,
    ensures
        0 <= o < i,
        panes[o] is Some,
        value_at(a.row, above(input_at(l, chain, o), "$ws"@)) == value_at(
            u.row,
            above(input_at(l, chain, i), "$ws"@),
        ),
{
    let all = all_panes(feds, panes);
    let vars = vars_of(links);
    let link = links[i];
    let taken = inputs_of(chain, i);
    assert(link_on(l, events, Some(window), chain, i, link));
    assert(feds[k].reads.input == input_at(l, chain, k) && feds[i].reads.input == input_at(
        l,
        chain,
        i,
    ));
    assert(taken[k] == chain[k].0);
    let j = choose|j: int|
        0 <= j < link.keys.len() && of_window(l, chain[i].0, taken, #[trigger] link.keys[j]);
    let one_key = link.keys[j];
    let o = choose|o: int|
        0 <= o < taken.len() && may_time(l, (#[trigger] taken[o]) as int) && (forall|m: int|
            0 <= m < o ==> !events_at(l, #[trigger] taken[m] as int)) && reads(
            one_key.0,
            read_term(l, taken[o] as int, "$ws"@, Ctx::Above),
        ) && reads(one_key.1, read_term(l, chain[i].0 as int, "$ws"@, Ctx::Above));
    assert(taken[o] == chain[o].0);
    let (c, d) = (chain[o].0 as int, chain[i].0 as int);
    assert(events_at(l, c)) by {
        assert(l.inputs@[c].source is Table || events_at(l, c));
    }
    assert(feds[o].reads.input == input_at(l, chain, o));
    let rows = lemma_left(l, events, Some(window), chain, vars, w, s, all, x, i, a, p);
    assert(all(o, rows[o], p[vars[o]]) && shows(input_at(l, chain, o), a.row, rows[o].row));
    let from = choose|start: int| #[trigger]
        paned_row(feds[o], panes[o], start, rows[o], p[vars[o]]);
    let to = choose|start: int| #[trigger] paned_row(feds[i], panes[i], start, u, b);
    lemma_pane_start(feds[o], lie, from, rows[o], p[vars[o]]);
    lemma_pane_start(feds[i], lie, to, u, b);
    let (e, f) = (above(input_at(l, chain, o), "$ws"@), above(input_at(l, chain, i), "$ws"@));
    assert(value_at(a.row, e) == Value::Time(from) && value_at(u.row, f) == Value::Time(to));
    lemma_carried_name(l, c, "$ws"@);
    lemma_carried_name(l, d, "$ws"@);
    let (y, z) = (Scope { row: a.row, ..s }, Scope { row: u.row, ..s });
    lemma_column_at(a.row, e);
    lemma_column_at(u.row, f);
    lemma_field_gives(w, one_key.0, e, y);
    lemma_field_gives(w, one_key.1, f, z);
    lemma_worth_is(w, one_key.0, y, Value::Time(from));
    lemma_worth_is(w, one_key.1, z, Value::Time(to));
    let (left, right) = (
        key_values(w, link.keys, true, a.row, s),
        key_values(w, link.keys, false, u.row, s),
    );
    assert(as_keys(left)[j] == as_keys(right)[j]);
    assert(left[j] == Value::Time(from) && right[j] == Value::Time(to));
    o
}

/// The parts of what is told that the lemmas below ask alone.
pub(super) proof fn lemma_told_shape(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    links: Seq<Link>,
    all: spec_fn(int, Tuple, Bound) -> bool,
)
    requires
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all, x),
        joined_as(l, events, Some(window), chain, links),
    ensures
        links.len() == chain.len(),
        1 <= links.len(),
        vars_of(links).no_duplicates(),
        named_apart(inputs_at(l, chain)),
        rows_apart(inputs_at(l, chain), all),
        forall|q: Picks| #[trigger]
            may_join(l, events, Some(window), chain, vars_of(links), w, x)(0, q),
{
}

/// The rows of the joins of a query with windows of blocks or hops that are in one window of the
/// meaning are its members there: the rows that meet the section among the events that the
/// window keeps. And in each row of the joins the events are all in one window, so those are
/// the rows with that window's start in the `$ws` of any of them. No row has a `$ws` that is no
/// window's start (`starts_some`), so the rows of the windows of the meaning are all there are.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_window_rows(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    sp: Span,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        spans_of(ctx, asked).contains(sp),
        joined_as(l, events, Some(window), chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
        forall|q: Picks| #[trigger]
            all_picks(vars_of(links), options_of(ctx, keeps(ctx, Some(sp)))).contains(q) ==> (
            each_holds(vars_of(links), held_by(vars_of(links), feds))(q) && agreed(
                l,
                events,
                Some(window),
                chain,
                vars_of(links),
                w,
                x,
                q,
            )) == stands(ctx, member_of(ctx, q)),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows.filter(|t: Tuple| all_start(feds, panes, sp.start)(links.len() as int, t)),
            joined(ctx, keeps(ctx, Some(sp))),
            row_of_member(ctx, vars_of(links), one_pane(feds, panes, sp.start)),
        ) && forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < links.len() && #[trigger] panes[k] is Some
                ==> all_start(feds, panes, sp.start)(links.len() as int, #[trigger] rows[i]) == (
            value_at(rows[i].row, above(input_at(l, chain, k), "$ws"@)) == Value::Time(sp.start))
                && starts_some(
                ctx,
                asked,
                value_at(rows[i].row, above(input_at(l, chain, k), "$ws"@)),
            ),
{
    hide(all_told);
    hide(joined_as);
    hide(reached);
    lemma_told_shape(l, events, window, chain, w, s, x, links, all_panes(feds, panes));
    let vars = vars_of(links);
    let n = links.len() as int;
    let some = Some(window);
    let (all, own) = (all_panes(feds, panes), one_pane(feds, panes, sp.start));
    let whole = all_start(feds, panes, sp.start);
    let inside = |i: int, u: Tuple| in_pane(feds[i], panes[i], sp.start, u);
    let keep = keeps(ctx, Some(sp));
    let hold = held_by(vars, feds);
    let of = sifted_of(options_of(ctx, keep), hold);
    let meets = may_join(l, events, some, chain, vars, w, x);
    lemma_one_told(
        l,
        events,
        window,
        chain,
        w,
        s,
        x,
        ctx,
        asked,
        lie,
        sp.start,
        links,
        feds,
        panes,
    );
    lemma_links_read(j, p, links, n);
    lemma_links_told(l, events, some, chain, vars, w, s, own, x, Value::Time(sp.start), links);
    lemma_links_inside(l, events, window, chain, w, s, x, links, all, own);
    lemma_all_inside(l, chain, links, feds, panes, sp.start, all);
    lemma_inputs_inside(l, chain, window, w, s, ctx, asked, lie, sp, links, feds, panes);
    lemma_spine_inside(w, links, n, j, p, at, s, of, all, own, inside, whole, meets);
    if let Ok(rows) = table(w, p, at) {
        lemma_stands_there(l, events, window, chain, w, s, x, ctx, keep, vars, own, hold, n);
        let few = rows.filter(|t: Tuple| whole(n, t));
        lemma_members_rows(ctx, keep, vars, few, own, hold, meets);
        let reach = |t: Tuple| reached(w, links, s, all, n, t);
        assert forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < links.len()
                && #[trigger] panes[k] is Some implies whole(n, #[trigger] rows[i]) == (value_at(
            rows[i].row,
            above(input_at(l, chain, k), "$ws"@),
        ) == Value::Time(sp.start)) && starts_some(
            ctx,
            asked,
            value_at(rows[i].row, above(input_at(l, chain, k), "$ws"@)),
        ) by {
            assert(reach(rows[i]));
            assert(links[k].var == vars[k]);
            assert(vars.to_set().contains(vars[k]));
            lemma_start_known(
                l,
                chain,
                window,
                w,
                s,
                ctx,
                asked,
                lie,
                links,
                feds,
                panes,
                rows[i],
                k,
            );
            lemma_start_whole(
                l,
                events,
                window,
                chain,
                w,
                s,
                x,
                ctx,
                asked,
                lie,
                sp.start,
                links,
                feds,
                panes,
                rows[i],
                k,
            );
        }
    }
}

/// The start that a row of the joins has of an event is that of a window of the meaning.
proof fn lemma_start_known(
    l: Lowering,
    chain: Chained,
    window: Window,
    w: World,
    s: Scope,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    t: Tuple,
    k: int,
)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        links.len() == chain.len(),
        vars_of(links).no_duplicates(),
        named_apart(inputs_at(l, chain)),
        rows_apart(inputs_at(l, chain), all_panes(feds, panes)),
        reached(w, links, s, all_panes(feds, panes), links.len() as int, t),
        0 <= k < links.len(),
        variables(ctx.query).contains(links[k].var),
        panes[k] is Some,
    ensures
        starts_some(ctx, asked, value_at(t.row, above(input_at(l, chain, k), "$ws"@))),
{
    hide(reached);
    let p = lemma_reached_joint(w, links, s, all_panes(feds, panes), links.len() as int, t);
    lemma_start_picked(l, chain, window, w, s, ctx, asked, lie, links, feds, panes, t, p, k);
}

/// The same of a row that is that of some picks.
pub(super) proof fn lemma_start_picked(
    l: Lowering,
    chain: Chained,
    window: Window,
    w: World,
    s: Scope,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    t: Tuple,
    p: Picks,
    k: int,
)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        links.len() == chain.len(),
        vars_of(links).no_duplicates(),
        named_apart(inputs_at(l, chain)),
        rows_apart(inputs_at(l, chain), all_panes(feds, panes)),
        joint(vars_of(links), all_panes(feds, panes), links.len() as int)(t, p),
        0 <= k < links.len(),
        variables(ctx.query).contains(links[k].var),
        panes[k] is Some,
    ensures
        starts_some(ctx, asked, value_at(t.row, above(input_at(l, chain, k), "$ws"@))),
{
    let all = all_panes(feds, panes);
    let vars = vars_of(links);
    let n = links.len() as int;
    let rows = lemma_joint_rows(inputs_at(l, chain), vars, all, n, t, p);
    assert(row_of_pick(vars, all, rows, p, k));
    let b = p[vars[k]];
    let f = feds[k];
    assert(f.reads.input == input_at(l, chain, k));
    assert(inputs_at(l, chain)[k] == input_at(l, chain, k));
    let start = choose|start: int| #[trigger] paned_row(f, panes[k], start, rows[k], b);
    assert(fed_right(ctx, any_row(), links[k].var, f));
    lemma_pane_start(f, lie, start, rows[k], b);
    lemma_pane_known(ctx, asked, links[k].var, f, lie, start, rows[k], b);
    assert(value_at(t.row, above(inputs_at(l, chain)[k], "$ws"@)) == value_at(
        rows[k].row,
        above(inputs_at(l, chain)[k], "$ws"@),
    ));
}

/// A row of the joins is in a window if any one of its events is.
pub(super) proof fn lemma_start_whole(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    start: int,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    t: Tuple,
    k: int,
)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
        joined_as(l, events, Some(window), chain, links),
        forall|i: int| 0 < i < links.len() ==> link_read(#[trigger] links[i]),
        links.len() == chain.len(),
        1 <= links.len(),
        reached(w, links, s, all_panes(feds, panes), links.len() as int, t),
        0 <= k < links.len(),
        panes[k] is Some,
    ensures
        all_start(feds, panes, start)(links.len() as int, t) == (value_at(
            t.row,
            above(input_at(l, chain, k), "$ws"@),
        ) == Value::Time(start)),
{
    hide(all_told);
    hide(joined_as);
    hide(reached);
    let n = links.len() as int;
    assert(feds[k].reads.input == input_at(l, chain, k));
    if all_start(feds, panes, start)(n, t) {
        assert(in_pane(feds[k], panes[k], start, t));
    }
    if value_at(t.row, above(input_at(l, chain, k), "$ws"@)) == Value::Time(start) {
        assert forall|m: int| 0 <= m < n implies #[trigger] in_pane(
            feds[m],
            panes[m],
            start,
            t,
        ) by {
            if panes[m] is Some {
                assert(feds[m].reads.input == input_at(l, chain, m));
                lemma_one_start(
                    l,
                    events,
                    window,
                    chain,
                    w,
                    s,
                    x,
                    ctx,
                    asked,
                    lie,
                    links,
                    feds,
                    panes,
                    n,
                    t,
                    k,
                    m,
                );
            }
        }
    }
}

/// The rows of one window are those of the inputs there, whose `$ws` is its start.
pub(super) proof fn lemma_one_told(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    start: int,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
)
    requires
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        links.len() == chain.len(),
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
    ensures
        all_told(
            l,
            events,
            Some(window),
            chain,
            vars_of(links),
            w,
            s,
            one_pane(feds, panes, start),
            x,
        ),
        starts_told(l, Some(window), chain, one_pane(feds, panes, start), Value::Time(start)),
{
    hide(all_told);
    let (all, own) = (all_panes(feds, panes), one_pane(feds, panes, start));
    assert forall|i: int, u: Tuple, b: Bound| #[trigger] own(i, u, b) implies all(i, u, b) by {
        assert(paned_row(feds[i], panes[i], start, u, b));
    }
    lemma_told_less(l, events, Some(window), chain, vars_of(links), w, s, all, own, x);
    assert forall|i: int, u: Tuple, b: Bound|
        0 <= i < chain.len() && events_at(l, chain[i].0 as int) && #[trigger] own(
            i,
            u,
            b,
        ) implies value_at(u.row, above(input_at(l, chain, i), "$ws"@)) == Value::Time(start) by {
        assert(feds[i].reads.input == input_at(l, chain, i));
        lemma_pane_start(feds[i], lie, start, u, b);
    }
}

/// What lets the joins of one window through is what the section asks of its members.
proof fn lemma_stands_there(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
    keep: spec_fn(Text, Source) -> bool,
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    n: int,
)
    requires
        all_told(l, events, Some(window), chain, vars, w, s, own, x),
        n == chain.len(),
        forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) ==> (each_holds(vars, hold)(q)
                && agreed(l, events, Some(window), chain, vars, w, x, q)) == stands(
                ctx,
                member_of(ctx, q),
            ),
    ensures
        forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) ==> (each_holds(vars, hold)(q)
                && passes_upto(vars, may_join(l, events, Some(window), chain, vars, w, x), n)(q))
                == stands(ctx, member_of(ctx, q)),
{
    let of = options_of(ctx, keep);
    let meets = may_join(l, events, Some(window), chain, vars, w, x);
    assert forall|q: Picks| #[trigger] all_picks(vars, of).contains(q) implies (each_holds(
        vars,
        hold,
    )(q) && passes_upto(vars, meets, n)(q)) == stands(ctx, member_of(ctx, q)) by {
        let k = choose|k: int| 0 <= k < all_picks(vars, of).len() && all_picks(vars, of)[k] == q;
        lemma_picks_named(vars, of, k);
        lemma_passes_agreed(l, events, Some(window), chain, vars, w, s, own, x, q);
    }
}

/// The rows of each input in every window and in one.
proof fn lemma_inputs_inside(
    l: Lowering,
    chain: Chained,
    window: Window,
    w: World,
    s: Scope,
    ctx: MeansCtx,
    asked: Matched,
    lie: Lie,
    sp: Span,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
)
    requires
        vars_of(links).no_duplicates(),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        spans_of(ctx, asked).contains(sp),
    ensures
        inputs_inside(
            w,
            links,
            s,
            sifted_of(options_of(ctx, keeps(ctx, Some(sp))), held_by(vars_of(links), feds)),
            all_panes(feds, panes),
            one_pane(feds, panes, sp.start),
            |i: int, u: Tuple| in_pane(feds[i], panes[i], sp.start, u),
        ),
{
    let of = sifted_of(options_of(ctx, keeps(ctx, Some(sp))), held_by(vars_of(links), feds));
    let (all, own) = (all_panes(feds, panes), one_pane(feds, panes, sp.start));
    let inside = |i: int, u: Tuple| in_pane(feds[i], panes[i], sp.start, u);
    assert forall|i: int, p: means::Plan, at: Scope|
        #![trigger links[i], table(w, p, at)]
        0 <= i < links.len() && says_plan(links[i].plan, p) && within(at, s) implies (table(
        w,
        p,
        at,
    ) matches Ok(rows) ==> each_is(rows, |u: Tuple| exists|b: Bound| #[trigger] all(i, u, b))
        && matched(
        rows.filter(|u: Tuple| inside(i, u)),
        of(links[i].var),
        |u: Tuple, b: Bound| own(i, u, b),
    )) by {
        assert(feeds_paned(feds[i], panes[i], window.seconds as int, links[i].plan));
        lemma_input_inside(
            ctx,
            asked,
            sp,
            links,
            feds,
            panes,
            window.seconds as int,
            lie,
            w,
            s,
            i,
            p,
            at,
        );
        let (one, other) = (all_panes(feds, panes), one_pane(feds, panes, sp.start));
        assert((|u: Tuple| exists|b: Bound| #[trigger] one(i, u, b)) =~= (|u: Tuple|
            exists|b: Bound| #[trigger] all_panes(feds, panes)(i, u, b)));
        assert((|u: Tuple| inside(i, u)) =~= (|u: Tuple| in_pane(feds[i], panes[i], sp.start, u)));
        assert((|u: Tuple, b: Bound| other(i, u, b)) =~= (|u: Tuple, b: Bound|
            one_pane(feds, panes, sp.start)(i, u, b)));
    }
}

/// The keys and tests of the joins, of the rows of every window and of those in one.
pub(super) proof fn lemma_links_inside(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    links: Seq<Link>,
    all: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
)
    requires
        all_told(l, events, Some(window), chain, vars_of(links), w, s, all, x),
        joined_as(l, events, Some(window), chain, links),
        forall|i: int| 0 < i < links.len() ==> link_read(#[trigger] links[i]),
        links_told(
            w,
            links,
            s,
            own,
            may_join(l, events, Some(window), chain, vars_of(links), w, x),
        ),
    ensures
        links_inside(
            w,
            links,
            s,
            all,
            own,
            may_join(l, events, Some(window), chain, vars_of(links), w, x),
        ),
{
    let vars = vars_of(links);
    let meets = may_join(l, events, Some(window), chain, vars, w, x);
    assert forall|i: int| 0 < i < links.len() implies {
        &&& link_tells(
            w,
            (#[trigger] links[i]).keys,
            links[i].tests,
            s,
            joint(vars, all, i),
            |u: Tuple, b: Bound| all(i, u, b),
        )
        &&& forall|t: Tuple, p: Picks, u: Tuple, b: Bound| #[trigger]
            joint(vars, own, i)(t, p) && #[trigger] own(i, u, b) ==> pass(
                w,
                links[i].keys,
                links[i].tests,
                s,
                t.row,
                u.row,
            ) == meets(i, p.insert(links[i].var, b))
    } by {
        let link = links[i];
        assert(link_on(l, events, Some(window), chain, i, link));
        lemma_link_tells(l, events, Some(window), chain, vars, w, s, all, x, i, link);
        let is_right = |u: Tuple, b: Bound| own(i, u, b);
        let last = |p: Picks| meets(i, p);
        assert(link_told(
            w,
            links[i].keys,
            link.tests,
            s,
            joint(vars, own, i),
            is_right,
            link.var,
            last,
        ));
        assert forall|t: Tuple, p: Picks, u: Tuple, b: Bound| #[trigger]
            joint(vars, own, i)(t, p) && #[trigger] own(i, u, b) implies pass(
            w,
            links[i].keys,
            links[i].tests,
            s,
            t.row,
            u.row,
        ) == meets(i, p.insert(links[i].var, b)) by {
            assert(is_right(u, b));
            assert(last(p.insert(link.var, b)) == meets(i, p.insert(link.var, b)));
        }
    }
}

/// A row of the joins is in a window where the row of each input is.
pub(super) proof fn lemma_all_inside(
    l: Lowering,
    chain: Chained,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    start: int,
    all: spec_fn(int, Tuple, Bound) -> bool,
)
    requires
        links.len() == chain.len(),
        feds.len() == links.len(),
        vars_of(links).no_duplicates(),
        forall|i: int|
            0 <= i < links.len() ==> (#[trigger] feds[i]).reads.input == input_at(l, chain, i),
        named_apart(inputs_at(l, chain)),
        rows_apart(inputs_at(l, chain), all),
    ensures
        all_inside(
            links,
            all,
            |i: int, u: Tuple| in_pane(feds[i], panes[i], start, u),
            all_start(feds, panes, start),
        ),
{
    let vars = vars_of(links);
    let inputs = inputs_at(l, chain);
    let inside = |i: int, u: Tuple| in_pane(feds[i], panes[i], start, u);
    let whole = all_start(feds, panes, start);
    assert forall|t: Tuple, b: Bound| #[trigger] all(0, t, b) implies whole(1, t) == inside(
        0,
        t,
    ) by {
        if whole(1, t) {
            assert(in_pane(feds[0], panes[0], start, t));
        }
    }
    assert forall|n: int, t: Tuple, p: Picks, u: Tuple, b: Bound|
        #![trigger joint(vars_of(links), all, n)(t, p), all(n, u, b)]
        1 <= n < links.len() && joint(vars_of(links), all, n)(t, p) && all(n, u, b) implies whole(
        n + 1,
        as_one(t, u, Clash::Left),
    ) == (whole(n, t) && inside(n, u)) by {
        let r = as_one(t, u, Clash::Left);
        assert forall|k: int| 0 <= k <= n implies #[trigger] in_pane(feds[k], panes[k], start, r)
            == if k < n {
            in_pane(feds[k], panes[k], start, t)
        } else {
            in_pane(feds[k], panes[k], start, u)
        } by {
            assert(inputs[k] == feds[k].reads.input);
            lemma_beside_columns(inputs, vars, all, n, t, p, u, b, k, "$ws"@);
        }
        if whole(n + 1, r) {
            assert(in_pane(feds[n], panes[n], start, r));
            assert forall|k: int| 0 <= k < n implies #[trigger] in_pane(
                feds[k],
                panes[k],
                start,
                t,
            ) by {
                assert(in_pane(feds[k], panes[k], start, r));
            }
        }
        if whole(n, t) && inside(n, u) {
            assert forall|k: int| 0 <= k < n + 1 implies #[trigger] in_pane(
                feds[k],
                panes[k],
                start,
                r,
            ) by {
                if k < n {
                    assert(in_pane(feds[k], panes[k], start, t));
                }
            }
        }
    }
}

/// The rows of one input in every window and in one.
pub(super) proof fn lemma_input_inside(
    ctx: MeansCtx,
    asked: Matched,
    sp: Span,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    seconds: int,
    lie: Lie,
    w: World,
    s: Scope,
    i: int,
    p: means::Plan,
    at: Scope,
)
    requires
        0 <= i < links.len(),
        feds.len() == links.len(),
        vars_of(links).no_duplicates(),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        feeds_paned(feds[i], panes[i], seconds, links[i].plan),
        fed_right(ctx, any_row(), links[i].var, feds[i]),
        clocked(ctx, links[i].var, feds[i], panes[i]),
        feds[i].reads.world == w,
        feds[i].reads.at == s,
        w.env == ctx.base.env,
        panes[i] is Some ==> panes[i] == Some(lie),
        lies(ctx.base.env, asked, lie),
        asked.seconds == Some(seconds as i64),
        0 < seconds <= i64::MAX,
        nanos(seconds) <= i64::MAX,
        spans_of(ctx, asked).contains(sp),
        says_plan(links[i].plan, p),
        within(at, s),
    ensures
        table(w, p, at) matches Ok(rows) ==> each_is(
            rows,
            |u: Tuple| exists|b: Bound| #[trigger] all_panes(feds, panes)(i, u, b),
        ) && matched(
            rows.filter(|u: Tuple| in_pane(feds[i], panes[i], sp.start, u)),
            sifted_of(options_of(ctx, keeps(ctx, Some(sp))), held_by(vars_of(links), feds))(
                links[i].var,
            ),
            |u: Tuple, b: Bound| one_pane(feds, panes, sp.start)(i, u, b),
        ),
{
    let vars = vars_of(links);
    let (f, var) = (feds[i], links[i].var);
    let hold = held_by(vars, feds);
    assert(vars[i] == var);
    assert(vars.contains(var));
    assert(vars.to_set().contains(var));
    assert(variables(ctx.query).to_set().contains(var));
    lemma_paned_rows(ctx, asked, sp, var, f, panes[i], seconds, links[i].plan, p, at);
    if let Ok(rows) = table(w, p, at) {
        let some = |u: Tuple| exists|b: Bound| #[trigger] all_panes(feds, panes)(i, u, b);
        assert forall|k: int| 0 <= k < rows.len() implies some(#[trigger] rows[k]) by {
            assert(of_some_pane(f, panes[i], rows[k]));
            let b = choose|b: Bound| #[trigger] paned_in_some(f, panes[i], rows[k], b);
            assert(all_panes(feds, panes)(i, rows[k], b));
        }
        let all = options(ctx, var, keeps(ctx, Some(sp)));
        let by = |b: Bound| hold(var, b);
        assert forall|k: int| 0 <= k < all.len() implies own_hold(f)(#[trigger] all[k]) == by(
            all[k],
        ) by {
            assert forall|n: int| 0 <= n < vars.len() && #[trigger] vars[n] == var implies n
                == i by {}
        }
        lemma_filter_same(all, own_hold(f), by);
        let (one, other) = (
            |u: Tuple, b: Bound| paned_row(f, panes[i], sp.start, u, b),
            |u: Tuple, b: Bound| one_pane(feds, panes, sp.start)(i, u, b),
        );
        assert(one =~= other);
    }
}

/// What `linked::all_told` asks of the columns of the rows, of those with windows: each has the
/// placeholders that its lines give, and the columns of an input are its own.
pub(super) proof fn lemma_paned_held(
    l: Lowering,
    chain: Chained,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    x: Said,
)
    requires
        feds.len() == chain.len(),
        forall|i: int| 0 <= i < feds.len() ==> placed(l, chain, i, #[trigger] feds[i]),
        x.held == held_of(l, feds),
        named_apart(inputs_at(l, chain)),
    ensures
        rows_apart(inputs_at(l, chain), all_panes(feds, panes)),
        held_told(l, chain, all_panes(feds, panes), x),
{
    let own = all_panes(feds, panes);
    let inputs = inputs_at(l, chain);
    assert forall|i: int, u: Tuple, b: Bound, name: Text|
        #![trigger own(i, u, b), holds(u.row, name)]
        0 <= i < inputs.len() && own(i, u, b) && holds(u.row, name) implies of_placeholder(name)
        || exists|of: Text| name == #[trigger] above(inputs[i], of) by {
        let f = feds[i];
        assert(placed(l, chain, i, f));
        let start = choose|start: int| #[trigger] paned_row(f, panes[i], start, u, b);
        assert(only_carried(f.reads.input, f.names, u.row));
        if exists|of: Text| name == #[trigger] above(f.reads.input, of) {
            let of = choose|of: Text| name == #[trigger] above(f.reads.input, of);
            assert(name == above(inputs[i], of));
        } else {
            let k = choose|k: int| 0 <= k < f.names.len() && name == (#[trigger] f.names[k])@;
            assert(of_placeholder(f.names[k]@));
        }
    }
    assert forall|n: int, i: int, u: Tuple, b: Bound|
        #![trigger own(i, u, b), mark(l, n)]
        0 <= n < l.placeholders.entries().len() && 0 <= i < chain.len() && own(
            i,
            u,
            b,
        ) implies if given_to(l, chain, n, i) {
        value_at(u.row, mark(l, n)) == one((x.held)(n, i, b)) && !(one(
            (x.held)(n, i, b),
        ) is Missing)
    } else {
        value_at(u.row, mark(l, n)) is Missing
    } by {
        let f = feds[i];
        assert(placed(l, chain, i, f));
        let start = choose|start: int| #[trigger] paned_row(f, panes[i], start, u, b);
        let low = choose|low: Tuple| #[trigger]
            row_is(f.reads, low, b) && u.behind == low.behind && carried_row(
                f.reads.input,
                f.names,
                under_window(panes[i], start, low).row,
                u.row,
            ) && only_carried(f.reads.input, f.names, u.row);
        if let Some(lie) = panes[i] {
            super::spans::lemma_stamped(lie, low, start);
            reveal_strlit("$ph.");
            reveal_strlit("$ws");
            reveal_strlit("$we");
            assert(mark(l, n)[1] == 'p');
        }
        assert(inputs[i] == f.reads.input);
        lemma_row_held(l, chain, i, f, low, under_window(panes[i], start, low).row, u.row, b, n);
    }
}

} // verus!
