//! The rows that meet the `events` section together, and the picks that a query's joins choose.
//!
//! What is proved ([`lemma_joined_members`]): where every event variable has to have an event,
//! `stages::events::joined` has one member, as often, for each way to give every variable one of
//! the rows that its own filters leave, of which the keys and tests of the joins hold, in
//! whatever order the joins come. That the filters, keys and tests together hold of a pick where
//! the lines of the query do is its premise. For `=` of two events' values, a line that is a key
//! of a join, that is [`lemma_key_equal`]. With `paired::lemma_spine_rows` the rows of the joins
//! are those members ([`lemma_events_rows`]).
//! A row's window is no part of a pick: with a window in `match` this is of the rows of one
//! window at a time.
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::fold;
use opentide_semantics::value::{
    Text, Value, key, lemma_one_is_settled, lemma_one_is_the_same_key, one,
};
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::chosen::{
    all_picks, chosen, lemma_chosen_step, lemma_filter_same, lemma_ones, lemma_picks_named,
    lemma_picks_permuted, lemma_picks_push, lemma_spread_same, lemma_spread_some, narrowed,
    passes_upto, spread, with_each, with_those,
};
use super::matched::{along, matched};
use super::meaning::same;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::{Copy, group_copies, groups_read};
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx, Member, Picks, apart, asked_at, bindings, extends, joined, lines_hold, meeting,
    none_held, options, picks_of, times_fit, unextended,
};
use super::meaning::stages::groups::passes_zero;
use super::meaning::stages::reads::{once, variables};
use super::paired::{Link, inputs_told, joint, lemma_spine_rows, links_told, spine, vars_of};
use crate::made::says_plan;
use crate::told::pending::order::lemma_map_multiset;
use crate::told::rows::within;

verus! {

/// Some picks with what the placeholders hold for them, in a query without `group`.
pub(super) open spec fn member_of(ctx: Ctx, p: Picks) -> Member {
    Member { picks: p, groups: Map::empty(), held: bindings(ctx, p, Map::empty()) }
}

/// Whether some picks meet the section: whether every line holds of them, each entity in its
/// time, and no value of `match` is zero.
pub(super) open spec fn stands(ctx: Ctx, m: Member) -> bool {
    m.picks != Map::<Text, Bound>::empty() && apart(ctx, m.picks) && lines_hold(ctx, m)
        && times_fit(ctx, m.picks) && passes_zero(ctx, m.held)
}

/// In a query without `group`, one member for each of some picks that meets the section.
pub(super) proof fn lemma_meeting(ctx: Ctx, all: Seq<Picks>)
    requires
        groups_read(ctx.query).len() == 0,
    ensures
        meeting(ctx, all) == all.filter(|p: Picks| stands(ctx, member_of(ctx, p))).map_values(
            |p: Picks| member_of(ctx, p),
        ),
{
    let keep = |p: Picks| stands(ctx, member_of(ctx, p));
    let make = |p: Picks| member_of(ctx, p);
    let one = |p: Picks| seq![make(p)];
    let f = |p: Picks|
        group_copies(
            asked_at(ctx, p, Map::empty(), none_held()),
            groups_read(ctx.query),
            Map::empty(),
        ).map_values(|g: Copy| Member { picks: p, groups: g, held: bindings(ctx, p, g) }).filter(
            |m: Member|
                m.picks != Map::<Text, Bound>::empty() && apart(ctx, m.picks) && lines_hold(ctx, m)
                    && times_fit(ctx, m.picks) && passes_zero(ctx, m.held),
        );
    let g = |p: Picks|
        if keep(p) {
            one(p)
        } else {
            Seq::empty()
        };
    assert forall|i: int| 0 <= i < all.len() implies f(#[trigger] all[i]) == g(all[i]) by {
        let p = all[i];
        let none: Copy = Map::empty();
        let copies = group_copies(
            asked_at(ctx, p, Map::empty(), none_held()),
            groups_read(ctx.query),
            Map::empty(),
        );
        assert(copies =~= seq![none]);
        let of = copies.map_values(
            |g: Copy| Member { picks: p, groups: g, held: bindings(ctx, p, g) },
        );
        assert(of =~= seq![member_of(ctx, p)]);
        reveal_with_fuel(Seq::filter, 2);
        assert(of.drop_last() =~= Seq::empty());
        assert(f(p) =~= g(p));
    }
    lemma_spread_same(all, f, g);
    lemma_spread_some(all, keep, g);
    let kept = all.filter(keep);
    assert forall|i: int| 0 <= i < kept.len() implies g(#[trigger] kept[i]) == one(kept[i]) by {
        all.lemma_filter_contains_rev(keep, kept[i]);
    }
    lemma_spread_same(kept, g, one);
    lemma_ones(kept, make);
    assert(meeting(ctx, all) == spread(all, f));
    assert(spread(kept, one) == spread(kept, |p: Picks| seq![make(p)]));
}

/// Members that all have the same variables extend none of each other.
proof fn lemma_unextended(all: Seq<Member>, vars: Set<Text>)
    requires
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).picks.dom() == vars,
    ensures
        unextended(all) == all,
{
    let f = |m: Member| !exists|i: int| 0 <= i < all.len() && extends(#[trigger] all[i], m);
    let yes = |m: Member| true;
    assert forall|k: int| 0 <= k < all.len() implies f(#[trigger] all[k]) == yes(all[k]) by {
        if exists|i: int| 0 <= i < all.len() && extends(#[trigger] all[i], all[k]) {
            let i = choose|i: int| 0 <= i < all.len() && extends(#[trigger] all[i], all[k]);
            assert(all[i].picks.dom() == all[k].picks.dom());
            let v = choose|v: Text|
                !all[k].picks.contains_key(v) && #[trigger] all[i].picks.contains_key(v)
                    && all[i].picks.remove(v) == all[k].picks;
            assert(all[k].picks.dom().contains(v));
        }
    }
    lemma_filter_same(all, f, yes);
    opentide_semantics::algebra::seqs::lemma_filter_all(all, yes);
}

/// Names that are listed once each are.
proof fn lemma_once(names: Seq<Text>)
    ensures
        once(names).no_duplicates(),
    decreases names.len(),
{
    if names.len() > 0 {
        lemma_once(names.drop_last());
        let before = once(names.drop_last());
        let v = names.last();
        if !before.contains(v) {
            let all = before.push(v);
            assert forall|i: int, j: int|
                0 <= i < all.len() && 0 <= j < all.len() && i != j implies all[i] != all[j] by {
                if i < before.len() && j < before.len() {
                    assert(all[i] == before[i] && all[j] == before[j]);
                } else if i < before.len() {
                    assert(before.contains(before[i]));
                } else {
                    assert(before.contains(before[j]));
                }
            }
        }
    }
}

/// The rows of a variable that its own filters leave.
pub(super) open spec fn sifted_of(
    of: spec_fn(Text) -> Seq<Bound>,
    hold: spec_fn(Text, Bound) -> bool,
) -> spec_fn(Text) -> Seq<Bound> {
    |v: Text| of(v).filter(|b: Bound| hold(v, b))
}

/// Whether the filters of each variable hold of its row in some picks.
pub(super) open spec fn each_holds(vars: Seq<Text>, hold: spec_fn(Text, Bound) -> bool) -> spec_fn(
    Picks,
) -> bool {
    |p: Picks| forall|k: int| 0 <= k < vars.len() ==> hold(#[trigger] vars[k], p[vars[k]])
}

/// The picks of the rows that each variable's filters leave are those of all its rows of which
/// the filters hold.
pub(super) proof fn lemma_picks_sifted(
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    hold: spec_fn(Text, Bound) -> bool,
    n: int,
)
    requires
        vars.no_duplicates(),
        0 <= n <= vars.len(),
    ensures
        all_picks(vars.take(n), sifted_of(of, hold)) == chosen(
            vars,
            of,
            |k: int, p: Picks| hold(vars[k], p[vars[k]]),
            n,
        ),
    decreases n,
{
    let meets = |k: int, p: Picks| hold(vars[k], p[vars[k]]);
    let few = sifted_of(of, hold);
    if n == 0 {
        let none = all_picks(vars.take(0), of);
        assert(none == all_picks(vars.take(0), few));
        opentide_semantics::algebra::seqs::lemma_filter_all(none, passes_upto(vars, meets, 0));
    } else {
        let v = vars[n - 1];
        lemma_picks_sifted(vars, of, hold, n - 1);
        assert(vars.take(n - 1).push(v) =~= vars.take(n));
        lemma_picks_push(vars.take(n - 1), v, few);
        lemma_chosen_step(vars, of, meets, n - 1);
        let before = chosen(vars, of, meets, n - 1);
        let last = |p: Picks| meets(n - 1, p);
        let f = with_each(v, few(v));
        let g = with_those(v, of(v), last);
        assert forall|i: int| 0 <= i < before.len() implies f(#[trigger] before[i]) == g(
            before[i],
        ) by {
            let p = before[i];
            lemma_filter_same(of(v), |b: Bound| hold(v, b), |b: Bound| last(p.insert(v, b)));
        }
        lemma_spread_same(before, f, g);
    }
}

/// The filters of each variable, as tests of its row in the picks so far.
pub(super) proof fn lemma_each_holds(
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    hold: spec_fn(Text, Bound) -> bool,
    i: int,
)
    requires
        0 <= i < all_picks(vars, of).len(),
    ensures
        passes_upto(vars, |k: int, p: Picks| hold(vars[k], p[vars[k]]), vars.len() as int)(
            all_picks(vars, of)[i],
        ) == each_holds(vars, hold)(all_picks(vars, of)[i]),
{
    let p = all_picks(vars, of)[i];
    let n = vars.len() as int;
    let meets = |k: int, p: Picks| hold(vars[k], p[vars[k]]);
    lemma_picks_named(vars, of, i);
    assert forall|k: int| 0 <= k < n implies #[trigger] meets(k, narrowed(p, vars, k + 1)) == hold(
        vars[k],
        p[vars[k]],
    ) by {
        assert(vars.take(k + 1)[k] == vars[k]);
        assert(vars.take(k + 1).to_set().contains(vars[k]));
        assert(vars.contains(vars[k]));
        assert(p.dom().contains(vars[k]));
    }
    if each_holds(vars, hold)(p) {
        assert forall|k: int| 0 <= k < n implies #[trigger] meets(k, narrowed(p, vars, k + 1)) by {
            assert(hold(vars[k], p[vars[k]]));
        }
    }
    if passes_upto(vars, meets, n)(p) {
        assert forall|k: int| 0 <= k < n implies hold(#[trigger] vars[k], p[vars[k]]) by {
            assert(meets(k, narrowed(p, vars, k + 1)));
        }
    }
}

/// The rows of each variable, of those that `keep` keeps.
pub(super) open spec fn options_of(ctx: Ctx, keep: spec_fn(Text, Source) -> bool) -> spec_fn(
    Text,
) -> Seq<Bound> {
    |v: Text| options(ctx, v, keep)
}

/// The members of a query whose variables all have to have an event: one, as often, for each
/// way to give every variable a row that its filters leave, of which the keys and tests of the
/// joins hold, in the order `order` of the joins.
///
/// `hold` says of a row whether the filters of its variable hold, `meets` of some picks whether
/// the keys and tests of the last one's join do. That together they hold where the lines of the
/// query do, each entity in its time and no value of `match` zero, is a premise: it is how the
/// lines are sorted. The premise cannot hold where `same_event` takes its second candidate and one
/// event passes for two variables (`apart`): the joins test that too, and `yaral::linked` is of
/// the first candidate.
pub(super) proof fn lemma_joined_members(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    order: Seq<Text>,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        order.no_duplicates(),
        order.to_set() == variables(ctx.query).to_set(),
        forall|p: Picks| #[trigger]
            all_picks(order, options_of(ctx, keep)).contains(p) ==> (each_holds(order, hold)(p)
                && passes_upto(order, meets, order.len() as int)(p)) == stands(
                ctx,
                member_of(ctx, p),
            ),
    ensures
        joined(ctx, keep).to_multiset() == chosen(
            order,
            sifted_of(options_of(ctx, keep), hold),
            meets,
            order.len() as int,
        ).map_values(|p: Picks| member_of(ctx, p)).to_multiset(),
{
    let any = |p: Picks| true;
    lemma_joined_only(ctx, keep, order, hold, meets, any);
    opentide_semantics::algebra::seqs::lemma_filter_all(
        joined(ctx, keep),
        |m: Member| any(m.picks),
    );
}

/// The same of those members of whose picks something more is asked.
pub(super) proof fn lemma_joined_only(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    order: Seq<Text>,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    only: spec_fn(Picks) -> bool,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        order.no_duplicates(),
        order.to_set() == variables(ctx.query).to_set(),
        forall|p: Picks| #[trigger]
            all_picks(order, options_of(ctx, keep)).contains(p) ==> (each_holds(order, hold)(p)
                && passes_upto(order, meets, order.len() as int)(p)) == (stands(
                ctx,
                member_of(ctx, p),
            ) && only(p)),
    ensures
        joined(ctx, keep).filter(|m: Member| only(m.picks)).to_multiset() == chosen(
            order,
            sifted_of(options_of(ctx, keep), hold),
            meets,
            order.len() as int,
        ).map_values(|p: Picks| member_of(ctx, p)).to_multiset(),
{
    let of = options_of(ctx, keep);
    let vars = variables(ctx.query);
    let make = |p: Picks| member_of(ctx, p);
    let first_good = |p: Picks| stands(ctx, member_of(ctx, p));
    let good = |p: Picks| stands(ctx, member_of(ctx, p)) && only(p);
    let n = order.len() as int;
    // The members, in the order in which the meaning counts the variables.
    let all = all_picks(vars, of);
    assert(all == picks_of(vars, of, may_lack(ctx.query)));
    lemma_meeting(ctx, all);
    let met = all.filter(first_good).map_values(make);
    assert forall|i: int| 0 <= i < met.len() implies (#[trigger] met[i]).picks.dom()
        == vars.to_set() by {
        all.lemma_filter_contains_rev(first_good, all.filter(first_good)[i]);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == all.filter(first_good)[i];
        lemma_picks_named(vars, of, k);
    }
    lemma_unextended(met, vars.to_set());
    assert(joined(ctx, keep) == met);
    let of_member = |m: Member| only(m.picks);
    opentide_semantics::algebra::seqs::lemma_filter_map(all.filter(first_good), make, of_member);
    lemma_filter_same(all.filter(first_good), |p: Picks| of_member(make(p)), only);
    super::sifted::lemma_kept_twice(all, first_good, only, good);
    assert(met.filter(of_member) == all.filter(good).map_values(make));
    // The same in the order of the joins.
    lemma_variables_once(ctx);
    lemma_picks_permuted(vars, order, of);
    let others = all_picks(order, of);
    opentide_semantics::algebra::seqs::lemma_filter_permuted(all, others, good);
    lemma_map_multiset(all.filter(good), others.filter(good), make);
    // Which of them pass.
    let own = |k: int, p: Picks| hold(order[k], p[order[k]]);
    let (first, second) = (passes_upto(order, own, n), passes_upto(order, meets, n));
    lemma_picks_sifted(order, of, hold, n);
    assert(order.take(n) =~= order);
    super::sifted::lemma_kept_twice(others, first, second, |p: Picks| first(p) && second(p));
    assert forall|i: int| 0 <= i < others.len() implies (first(#[trigger] others[i]) && second(
        others[i],
    )) == good(others[i]) by {
        lemma_each_holds(order, of, hold, i);
        assert(others.contains(others[i]));
    }
    lemma_filter_same(others, |p: Picks| first(p) && second(p), good);
    assert(chosen(order, sifted_of(of, hold), meets, n) == others.filter(good));
}

/// Whether a row of the joins is that of a member: the rows of its events side by side.
pub(super) open spec fn row_of_member(
    ctx: Ctx,
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
) -> spec_fn(Tuple, Member) -> bool {
    |t: Tuple, m: Member|
        joint(vars, own, vars.len() as int)(t, m.picks) && m == member_of(ctx, m.picks)
}

/// Rows that are those of the picks that pass every join are those of the members.
pub(super) proof fn lemma_members_rows(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    vars: Seq<Text>,
    rows: Seq<Tuple>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars.no_duplicates(),
        vars.to_set() == variables(ctx.query).to_set(),
        matched(
            rows,
            chosen(vars, sifted_of(options_of(ctx, keep), hold), meets, vars.len() as int),
            joint(vars, own, vars.len() as int),
        ),
        forall|p: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(p) ==> (each_holds(vars, hold)(p)
                && passes_upto(vars, meets, vars.len() as int)(p)) == stands(
                ctx,
                member_of(ctx, p),
            ),
    ensures
        matched(rows, joined(ctx, keep), row_of_member(ctx, vars, own)),
{
    let any = |p: Picks| true;
    lemma_members_only(ctx, keep, vars, rows, own, hold, meets, any);
    opentide_semantics::algebra::seqs::lemma_filter_all(
        joined(ctx, keep),
        |m: Member| any(m.picks),
    );
}

/// The same of those members of whose picks something more is asked.
pub(super) proof fn lemma_members_only(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    vars: Seq<Text>,
    rows: Seq<Tuple>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
    only: spec_fn(Picks) -> bool,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        vars.no_duplicates(),
        vars.to_set() == variables(ctx.query).to_set(),
        matched(
            rows,
            chosen(vars, sifted_of(options_of(ctx, keep), hold), meets, vars.len() as int),
            joint(vars, own, vars.len() as int),
        ),
        forall|p: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(p) ==> (each_holds(vars, hold)(p)
                && passes_upto(vars, meets, vars.len() as int)(p)) == (stands(
                ctx,
                member_of(ctx, p),
            ) && only(p)),
    ensures
        matched(
            rows,
            joined(ctx, keep).filter(|m: Member| only(m.picks)),
            row_of_member(ctx, vars, own),
        ),
{
    let n = vars.len() as int;
    lemma_joined_only(ctx, keep, vars, hold, meets, only);
    let picks = chosen(vars, sifted_of(options_of(ctx, keep), hold), meets, n);
    let is = joint(vars, own, n);
    let ps = choose|ps: Seq<Picks>| #[trigger]
        along(rows, ps, is) && ps.to_multiset() == picks.to_multiset();
    let make = |p: Picks| member_of(ctx, p);
    let ms = ps.map_values(make);
    let full = row_of_member(ctx, vars, own);
    assert forall|i: int| 0 <= i < rows.len() implies full(#[trigger] rows[i], ms[i]) by {
        assert(is(rows[i], ps[i]));
    }
    assert(along(rows, ms, full));
    lemma_map_multiset(ps, picks, make);
}

/// The rows of the joins of a query whose events all have to be there are the members of
/// `joined`: one for each, as often, that is made of the rows of its events. The premises are
/// those of [`lemma_spine_rows`] and of [`lemma_joined_members`].
pub(super) proof fn lemma_events_rows(
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    w: World,
    links: Seq<Link>,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    hold: spec_fn(Text, Bound) -> bool,
    meets: spec_fn(int, Picks) -> bool,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        links.len() > 0,
        vars_of(links).no_duplicates(),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        inputs_told(w, links, s, sifted_of(options_of(ctx, keep), hold), own),
        links_told(w, links, s, own, meets),
        forall|q: Picks| #[trigger] meets(0, q),
        forall|p: Picks| #[trigger]
            all_picks(vars_of(links), options_of(ctx, keep)).contains(p) ==> (each_holds(
                vars_of(links),
                hold,
            )(p) && passes_upto(vars_of(links), meets, links.len() as int)(p)) == stands(
                ctx,
                member_of(ctx, p),
            ),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_member(ctx, vars_of(links), own),
        ),
{
    let vars = vars_of(links);
    let n = links.len() as int;
    let of = sifted_of(options_of(ctx, keep), hold);
    lemma_spine_rows(w, links, n, j, p, at, s, of, own, meets);
    if let Ok(rows) = table(w, p, at) {
        lemma_members_rows(ctx, keep, vars, rows, own, hold, meets);
    }
}

/// The variables of a query are listed once each.
pub(super) proof fn lemma_variables_once(ctx: Ctx)
    ensures
        variables(ctx.query).no_duplicates(),
{
    let query = ctx.query;
    lemma_once(
        super::meaning::stages::reads::all_uses(
            super::meaning::stages::reads::reading_parts(query)
                + super::meaning::stages::reads::parts_of(query.condition@),
        ).map_values(|u: super::meaning::stages::reads::Use| u.var)
            + super::meaning::stages::reads::crossed(query.events@),
    );
}

/// Two values are one key of a join exactly where `=` of a rule holds of them (`meaning::same`),
/// but where neither side has a value: the join takes two that are missing for equal, and `=`
/// does so of two enums alone.
pub(super) proof fn lemma_key_equal(enums: bool, a: Value, b: Value)
    requires
        enums || !(one(a) is Missing && one(b) is Missing),
    ensures
        (as_keys(seq![a]) == as_keys(seq![b])) == same(enums, a, b, Case::Exact),
{
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    lemma_one_is_the_same_key(a);
    lemma_one_is_the_same_key(b);
    let (x, y) = (as_keys(seq![a]), as_keys(seq![b]));
    assert(x[0] == key(a) && y[0] == key(b));
    assert(key(one(a)) == key(a) && key(one(b)) == key(b));
    if key(a) == key(b) {
        assert(x =~= y);
    }
    if one(a) is Str && one(b) is Str {
        assert(fold(Case::Exact, one(a)->Str_0) == one(a)->Str_0);
        assert(fold(Case::Exact, one(b)->Str_0) == one(b)->Str_0);
    }
}

} // verus!
