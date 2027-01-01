//! The rows of a query that groups, down from its `group`: those of the groups of the pages for
//! which `condition` is met, each with what `outcome` gives its variables.
//!
//! What is proved ([`lemma_groups_found`]): where each row of the `group` shows a group of the
//! pages (`grouped::lemma_group_gives`), the rows of the columns of `outcome` and the filters of
//! `condition` above it are, in their order, those of the groups for which the pages meet the
//! condition, where the aggregates have values that the pages allow; and each row fits what
//! `dedup`, `order`, `limit` and `select` are asked of (`page::rows_fit`), which is what
//! `assign_all` gives the variables. That each row of the `group` has a group of its own, and
//! each group of the pages a row, is [`lemma_groups_shown`].
//!
//! It asks of the query what [`is_named`] and [`in_turn`] say, and of each group what
//! [`is_steady`] and [`can_ask`] say.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Stop, Table, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{as_keys, lacks};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_yaral::reading::{Line, Part};
use vstd::prelude::*;

use super::conditions::{are_conditions, lines_ready};
use super::expr::ready;
use super::fits::{fits, proved_in};
use super::found::{
    are_found, ask_by, is_asked, is_found, lemma_found_rows, places_met, rows_left, sets_of,
    stands_over, values_by, with_values,
};
use super::group_row::{
    comes_before, env_fits, has_asked, in_turn, lemma_lines_told, lines_asked, told_apart,
    told_from,
};
use super::grouped::{
    Aim, has_key_at, has_row, have_rows, is_by_events, is_odd, key_at, keyed_in, lemma_group_gives,
    lemma_grouped, one_each, pages, reads_aim, shows_group, shows_keyed,
};
use super::grouping::{are_keys, groups_by, is_group, is_summed, names_of};
use super::lines::{Steps, asked_at, columns_of, steps_through};
use super::meaning::asked::Asked;
use super::meaning::stages::after::{Found, found_of, group_asked};
use super::meaning::stages::conditions::condition_met;
use super::meaning::stages::events::{Ctx as Pages, Member};
use super::meaning::stages::groups::{Group, GroupKey, Span, grouped, key_of, with_member};
use super::meaning::stages::reads::match_by;
use super::page::rows_fit;
use super::plans::are_gathered;
use super::query::{Outcomes, WindowKind};
use super::shown::{is_named, is_of_match, is_steady, lemma_shown_asked, totals_allowed};
use super::sifted::{pairs_with, turned_told};
use super::{Ctx, Lowering};
use crate::form::{Aggregate, Predicate, Term, Value as _};
use crate::made::nodes::says_aggregate;
use crate::made::{says_plan, says_term};
use crate::told::groups::ended::{all_any, ends_on};
use crate::told::groups::read_on;
use crate::told::rows::within;
use crate::told::windowed::ones;
use crate::told::{gives, worth};

verus! {

// ---- One group
/// Whether what stands above the `group` can be asked of a group, with the values that its row
/// has for its aggregates, where the pages allow several, as for the order of an `array`: each
/// expression of `outcome` and each line of `condition` reads what is there, of variables that
/// are from where the lowering reads them.
/// Of a second expression, that its term has its value before the columns that it does not read.
pub(super) open spec fn can_ask(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    g: Group,
    row: Record,
) -> bool {
    let lines = ctx.query.outcome@;
    let n = lines.len() as int;
    forall|totals: Map<ByteSpan, Value>| #[trigger]
        are_totals(l, ctx, m, g, row, totals) ==> {
            let q = group_asked(ctx, g, totals);
            &&& lines_asked(steps, lines, m, Ctx::Grouped, q)
            &&& env_fits(l, asked_at(q, lines, m), w)
            &&& lines_ready(steps.at[n], Ctx::Grouped, asked_at(q, lines, n), ctx.query.condition@)
            &&& told_apart(
                w,
                sets_of(steps.made[n].after),
                at,
                row,
                values_by(asked_at(q, lines, m), told_from(lines, m)),
            )
        }
}

/// The values of the aggregates of a group that its row has.
pub(super) open spec fn are_totals(
    l: Lowering,
    ctx: Pages,
    m: int,
    g: Group,
    row: Record,
    totals: Map<ByteSpan, Value>,
) -> bool {
    &&& totals_allowed(ctx, ctx.query.outcome@, m, g, totals)
    &&& has_asked(l, asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, m), row)
}

/// A row of the `group` is one that the columns and filters above it can be asked of.
#[verifier::spinoff_prover]
proof fn lemma_one_found(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    grouped: bool,
    m: int,
    w: World,
    at: Scope,
    g: Group,
    row: Record,
    totals: Map<ByteSpan, Value>,
)
    requires
        steps_through(steps, ctx.query.outcome@, grouped, true),
        grouped || m == ctx.query.outcome@.len(),
        proved_in(steps.at[0]),
        in_turn(ctx.query.outcome@, m),
        comes_before(steps.at[ctx.query.outcome@.len() as int], l),
        can_ask(steps, l, ctx, m, w, at, g, row),
        are_totals(l, ctx, m, g, row, totals),
    ensures
        ({
            let lines = ctx.query.outcome@;
            let n = lines.len() as int;
            let q = group_asked(ctx, g, totals);
            let told = told_from(lines, m);
            &&& is_found(
                steps.at[n],
                l,
                Ctx::Grouped,
                w,
                at,
                sets_of(steps.made[n].after),
                told,
                ctx.query.condition@,
                row,
                asked_at(q, lines, m),
            )
            &&& ask_by(asked_at(q, lines, m), told, told.len() as int) == found_of(
                ctx,
                g,
                totals,
            ).asked
        }),
{
    hide(ready);
    hide(fits);
    hide(env_fits);
    hide(has_asked);
    hide(lines_ready);
    hide(lines_asked);
    hide(told_apart);
    hide(comes_before);
    hide(turned_told);
    let lines = ctx.query.outcome@;
    let n = lines.len() as int;
    let q = group_asked(ctx, g, totals);
    lemma_lines_told(steps, lines, grouped, m, l, q, w, at, row);
    assert(lines.take(n) =~= lines);
}

// ---- The groups
/// The rows of the pages for some groups, with the values that their aggregates have.
pub(super) open spec fn found_by(
    ctx: Pages,
    groups: Seq<Group>,
    totals: Seq<Map<ByteSpan, Value>>,
) -> Seq<Found> {
    Seq::new(groups.len(), |i: int| found_of(ctx, groups[i], totals[i]))
}

/// Whether each row shows its group, the columns having the names of the query, and each group is one that can be asked.
pub(super) open spec fn are_shown(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    rows: Table,
    groups: Seq<Group>,
) -> bool {
    &&& is_named(l, ctx, ctx.query.outcome@, m, names, aggs, aims)
    &&& groups.len() == rows.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> {
            let g = #[trigger] groups[i];
            &&& shows_group(ctx, names, aggs, aims, g, rows[i])
            &&& is_of_match(ctx, g)
            &&& is_steady(l, ctx, ctx.query.outcome@, m, g, rows[i].row)
            &&& can_ask(steps, l, ctx, m, w, at, g, rows[i].row)
        }
}

/// Whether some rows are those of the pages for some groups for which the condition is met, in
/// the order of the groups, where the aggregates have values that the pages allow.
pub(super) open spec fn are_kept(
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    groups: Seq<Group>,
    out: Table,
) -> bool {
    exists|totals: Seq<Map<ByteSpan, Value>>|
        #![trigger found_by(ctx, groups, totals)]
        {
            let found = found_by(ctx, groups, totals);
            &&& totals.len() == groups.len()
            &&& forall|i: int|
                0 <= i < groups.len() ==> totals_allowed(
                    ctx,
                    ctx.query.outcome@,
                    m,
                    groups[i],
                    #[trigger] totals[i],
                )
            &&& rows_fit(
                l,
                Ctx::Grouped,
                w,
                at,
                out,
                found.filter(|f: Found| condition_met(f.asked, ctx.query.condition@)),
            )
        }
}

/// Two tests that say the same of what is there keep the same.
pub(super) proof fn lemma_same_kept<A>(s: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> f(#[trigger] s[i]) == g(s[i]),
    ensures
        s.filter(f) == s.filter(g),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies f(#[trigger] rest[i]) == g(rest[i]) by {
            assert(rest[i] == s[i]);
        }
        lemma_same_kept(rest, f, g);
        assert(f(s[s.len() - 1]) == g(s[s.len() - 1]));
    }
}

/// What is kept of the rows of some places is what is kept of the rows.
proof fn lemma_kept_found(found: Seq<Found>, lines: Seq<Line>)
    ensures
        found.filter(|f: Found| condition_met(f.asked, lines)) == Seq::new(
            found.len(),
            |n: int| n,
        ).filter(|n: int| condition_met(found[n].asked, lines)).map_values(|n: int| found[n]),
    decreases found.len(),
{
    let made = |n: int| found[n];
    let test = |f: Found| condition_met(f.asked, lines);
    let all = Seq::new(found.len(), |n: int| n);
    opentide_semantics::algebra::seqs::lemma_filter_map(all, made, test);
    assert(all.map_values(made) =~= found);
    let places = |n: int| condition_met(found[n].asked, lines);
    let mapped = |n: int| test(made(n));
    assert(all.filter(places) == all.filter(mapped)) by {
        assert(places =~= mapped);
    }
}

/// The rows of a query that groups are those of the groups that the condition keeps.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_groups_found(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    grouped: bool,
    m: int,
    w: World,
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, Term, ByteSpan)>,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    p: means::Plan,
    at: Scope,
) -> (source: (means::Plan, Scope))
    requires
// What the lowering makes of the lines of `outcome` and `condition` (`clauses`).

        steps_through(steps, ctx.query.outcome@, grouped, true),
        grouped || m == ctx.query.outcome@.len(),
        proved_in(steps.at[0]),
        columns == steps.made[ctx.query.outcome@.len() as int].after,
        comes_before(steps.at[ctx.query.outcome@.len() as int], l),
        are_conditions(
            steps.at[ctx.query.outcome@.len() as int],
            l,
            Ctx::Grouped,
            filters,
            of,
            ctx.query.condition@,
        ),
        // What stands over the `group` (`Lowering::over_rows`).
        stands_over(j, from, columns, filters),
        says_plan(j, p),
    ensures
        says_plan(from, source.0),
        within(source.1, at),
        table(w, source.0, source.1) matches Err(stop) ==> table(w, p, at) == Err::<Table, Stop>(
            stop,
        ),
        table(w, source.0, source.1) matches Ok(rows) ==> forall|
            groups: Seq<Group>,
            names: Seq<Text>,
            aggs: Seq<means::Aggregate>,
            aims: Seq<Aim>,
        | #[trigger]
            are_shown(steps, l, ctx, m, w, at, names, aggs, aims, rows, groups) ==> (table(
                w,
                p,
                at,
            ) matches Ok(out) && are_kept(l, ctx, m, w, at, groups, out)),
{
    hide(steps_through);
    hide(are_conditions);
    hide(stands_over);
    hide(is_named);
    hide(comes_before);
    hide(can_ask);
    hide(shows_group);
    hide(is_steady);
    hide(are_totals);
    hide(is_found);
    let lines = ctx.query.outcome@;
    let n = lines.len() as int;
    let first = steps.at[n];
    let told = told_from(lines, m);
    let condition = ctx.query.condition@;
    let source = lemma_found_rows(
        first,
        l,
        Ctx::Grouped,
        w,
        j,
        from,
        columns,
        told,
        filters,
        of,
        condition,
        p,
        at,
    );
    if let Ok(rows) = table(w, source.0, source.1) {
        assert forall|
            groups: Seq<Group>,
            names: Seq<Text>,
            aggs: Seq<means::Aggregate>,
            aims: Seq<Aim>,
        | #[trigger]
            are_shown(steps, l, ctx, m, w, at, names, aggs, aims, rows, groups) implies (table(
            w,
            p,
            at,
        ) matches Ok(out) && are_kept(l, ctx, m, w, at, groups, out)) by {
            let picks = |i: int|
                choose|totals: Map<ByteSpan, Value>| #[trigger]
                    are_totals(l, ctx, m, groups[i], rows[i].row, totals);
            let totals = Seq::new(rows.len(), picks);
            let asks = Seq::new(
                rows.len(),
                |i: int| asked_at(group_asked(ctx, groups[i], totals[i]), lines, m),
            );
            let found = found_by(ctx, groups, totals);
            assert forall|i: int| 0 <= i < rows.len() implies are_totals(
                l,
                ctx,
                m,
                groups[i],
                rows[i].row,
                #[trigger] totals[i],
            ) && is_found(
                first,
                l,
                Ctx::Grouped,
                w,
                at,
                sets_of(columns),
                told,
                condition,
                rows[i].row,
                asks[i],
            ) && ask_by(asks[i], told, told.len() as int) == found[i].asked by {
                let g = groups[i];
                assert(in_turn(lines, m)) by {
                    reveal(is_named);
                }
                let some = lemma_shown_asked(l, ctx, lines, m, names, aggs, aims, g, rows[i]);
                assert(are_totals(l, ctx, m, g, rows[i].row, some)) by {
                    reveal(are_totals);
                }
                assert(are_totals(l, ctx, m, g, rows[i].row, totals[i]));
                lemma_one_found(steps, l, ctx, grouped, m, w, at, g, rows[i].row, totals[i]);
            }
            assert(are_found(
                first,
                l,
                Ctx::Grouped,
                w,
                at,
                sets_of(columns),
                told,
                condition,
                rows,
                asks,
            )) by {
                assert forall|i: int| 0 <= i < rows.len() implies is_found(
                    first,
                    l,
                    Ctx::Grouped,
                    w,
                    at,
                    sets_of(columns),
                    told,
                    condition,
                    (#[trigger] rows[i]).row,
                    asks[i],
                ) by {
                    assert(are_totals(l, ctx, m, groups[i], rows[i].row, totals[i]));
                }
            }
            let out = rows_left(sets_of(columns), told, condition, rows, asks);
            assert(table(w, p, at) == Ok::<Table, Stop>(out));
            lemma_left_fits(
                first,
                l,
                Ctx::Grouped,
                ctx,
                w,
                at,
                sets_of(columns),
                told,
                rows,
                asks,
                found,
            );
            assert forall|i: int| 0 <= i < groups.len() implies totals_allowed(
                ctx,
                lines,
                m,
                groups[i],
                #[trigger] totals[i],
            ) by {
                assert(are_totals(l, ctx, m, groups[i], rows[i].row, totals[i]));
                reveal(are_totals);
            }
            assert(found == found_by(ctx, groups, totals));
        }
    }
    source
}

/// The rows that are left fit what is asked of them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_left_fits(
    first: Lowering,
    l: Lowering,
    above: Ctx,
    ctx: Pages,
    w: World,
    at: Scope,
    set: Seq<(String, Term)>,
    told: Seq<super::found::Assigned>,
    rows: Table,
    asks: Seq<Asked>,
    found: Seq<Found>,
)
    requires
        found.len() == rows.len(),
        are_found(first, l, above, w, at, set, told, ctx.query.condition@, rows, asks),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] ask_by(asks[i], told, told.len() as int)
                == found[i].asked,
    ensures
        rows_fit(
            l,
            above,
            w,
            at,
            rows_left(set, told, ctx.query.condition@, rows, asks),
            found.filter(|f: Found| condition_met(f.asked, ctx.query.condition@)),
        ),
{
    hide(fits);
    hide(condition_met);
    hide(turned_told);
    hide(lines_ready);
    let lines = ctx.query.condition@;
    let last = told.len() as int;
    let all = Seq::new(asks.len(), |n: int| n);
    let met = |n: int| condition_met(ask_by(asks[n], told, last), lines);
    let kept = |n: int| condition_met(found[n].asked, lines);
    let places = places_met(asks, told, lines);
    lemma_kept_found(found, lines);
    assert(all.filter(met) == all.filter(kept)) by {
        assert forall|i: int| 0 <= i < all.len() implies met(#[trigger] all[i]) == kept(all[i]) by {
            assert(ask_by(asks[i], told, last) == found[i].asked);
        }
        lemma_same_kept(all, met, kept);
    }
    assert(Seq::new(found.len(), |n: int| n) =~= all);
    let left = found.filter(|f: Found| condition_met(f.asked, lines));
    assert(left == places.map_values(|n: int| found[n]));
    let out = rows_left(set, told, lines, rows, asks);
    assert forall|i: int, here: Scope|
        #![trigger fits(l, above, left[i].asked, w, here)]
        0 <= i < out.len() && within(here, at) && here.row == out[i].row implies fits(
        l,
        above,
        left[i].asked,
        w,
        here,
    ) by {
        let n = places[i];
        opentide_semantics::algebra::seqs::lemma_filter_has(all, met, n);
        assert(places.contains(n));
        let k = choose|k: int| 0 <= k < all.len() && all[k] == n;
        assert(all[k] == k);
        assert(is_found(first, l, above, w, at, set, told, lines, rows[n].row, asks[n]));
        assert(out[i] == with_values(set, told, rows[n], asks[n]));
        assert(left[i] == found[n]);
        assert(ask_by(asks[n], told, last) == found[n].asked);
    }
}

// ---- Which groups
/// The groups that the pages make have the values that their keys are made of.
pub(super) proof fn lemma_of_match(ctx: Pages, span: Option<Span>, members: Seq<Member>)
    requires
        !is_by_events(ctx),
    ensures
        forall|h: int|
            0 <= h < grouped(ctx, span, members).len() ==> is_of_match(
                ctx,
                #[trigger] grouped(ctx, span, members)[h],
            ),
    decreases members.len(),
{
    if members.len() > 0 {
        lemma_of_match(ctx, span, members.drop_last());
        let before = grouped(ctx, span, members.drop_last());
        if let Some((key, values)) = key_of(ctx, span, members.last()) {
            assert(is_of_match(ctx, Group { key, values, members: seq![members.last()] })) by {
                assert(as_keys(Seq::<Value>::empty()) =~= Seq::empty());
            }
            lemma_with_member(ctx, before, key, values, members.last());
        }
    }
}

proof fn lemma_with_member(
    ctx: Pages,
    groups: Seq<Group>,
    key: GroupKey,
    values: Seq<Value>,
    m: Member,
)
    requires
        forall|h: int| 0 <= h < groups.len() ==> is_of_match(ctx, #[trigger] groups[h]),
        is_of_match(ctx, Group { key, values, members: seq![m] }),
    ensures
        forall|h: int|
            0 <= h < with_member(groups, key, values, m).len() ==> is_of_match(
                ctx,
                #[trigger] with_member(groups, key, values, m)[h],
            ),
    decreases groups.len(),
{
    let all = with_member(groups, key, values, m);
    if groups.len() > 0 {
        let rest = groups.drop_last();
        let last = groups[groups.len() - 1];
        assert(is_of_match(ctx, last));
        assert forall|h: int| 0 <= h < rest.len() implies is_of_match(ctx, #[trigger] rest[h]) by {
            assert(is_of_match(ctx, groups[h]));
        }
        if last.key == key {
            assert forall|h: int| 0 <= h < all.len() implies is_of_match(
                ctx,
                #[trigger] all[h],
            ) by {
                if h < rest.len() {
                    assert(all[h] == rest[h]);
                }
            }
        } else {
            lemma_with_member(ctx, rest, key, values, m);
            let less = with_member(rest, key, values, m);
            assert forall|h: int| 0 <= h < all.len() implies is_of_match(
                ctx,
                #[trigger] all[h],
            ) by {
                if h < less.len() {
                    assert(all[h] == less[h]);
                } else {
                    assert(all[h] == last);
                }
            }
        }
    } else {
        assert(all.len() == 1 && all[0] == Group { key, values, members: seq![m] });
    }
}

/// Whether some groups are those that the pages make of the joined rows in their windows, one
/// for each row of the `group` and each of them once.
pub(super) open spec fn are_the_groups(
    ctx: Pages,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    groups: Seq<Group>,
    first: Seq<int>,
) -> bool {
    &&& groups.len() == first.len()
    &&& forall|n: int|
        0 <= n < groups.len() ==> 0 <= first[n] < windows.len() && pages(
            ctx,
            windows,
            members,
            windows[first[n]],
        ).contains(#[trigger] groups[n]) && groups[n].key == key_at(ctx, windows, members, first[n])
    &&& forall|n: int, k: int|
        0 <= n < k < groups.len() ==> windows[first[n]] != windows[first[k]] || (
        #[trigger] groups[n]).key != (#[trigger] groups[k]).key
    &&& forall|span: Option<Span>, h: int|
        0 <= h < pages(ctx, windows, members, span).len() ==> groups.contains(
            #[trigger] pages(ctx, windows, members, span)[h],
        )
}

/// Where every joined row has a key, the rows of the `group` show the groups of the pages, one
/// for each.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_groups_shown(
    ctx: Pages,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    out: Table,
    first: Seq<int>,
) -> (groups: Seq<Group>)
    requires
        one_each(ctx, names, aggs, aims, windows, members, rows, values, out, first),
        windows.len() == rows.len() && members.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] keyed_in(ctx, windows, members, i),
        !is_by_events(ctx),
    ensures
        are_the_groups(ctx, windows, members, groups, first),
        forall|n: int|
            0 <= n < out.len() ==> shows_group(ctx, names, aggs, aims, #[trigger] groups[n], out[n])
                && is_of_match(ctx, groups[n]),
{
    hide(shows_group);
    hide(is_odd);
    hide(key_of);
    hide(is_of_match);
    let all = |n: int| pages(ctx, windows, members, windows[first[n]]);
    let key = |n: int| key_at(ctx, windows, members, first[n]);
    let groups = Seq::new(
        out.len(),
        |n: int|
            all(n)[choose|h: int|
                0 <= h < all(n).len() && (#[trigger] all(n)[h]).key == key(n) && shows_group(
                    ctx,
                    names,
                    aggs,
                    aims,
                    all(n)[h],
                    out[n],
                )],
    );
    assert forall|n: int| 0 <= n < out.len() implies all(n).contains(#[trigger] groups[n])
        && groups[n].key == key(n) && shows_group(ctx, names, aggs, aims, groups[n], out[n])
        && is_of_match(ctx, groups[n]) by {
        assert(keyed_in(ctx, windows, members, first[n]));
        assert(shows_keyed(ctx, names, aggs, aims, all(n), key(n), out[n]));
        let some = super::grouped::members_at(windows, members, members.len(), windows[first[n]]);
        lemma_of_match(ctx, windows[first[n]], some);
    }
    assert forall|span: Option<Span>, h: int|
        0 <= h < pages(ctx, windows, members, span).len() implies groups.contains(
        #[trigger] pages(ctx, windows, members, span)[h],
    ) by {
        let mine = pages(ctx, windows, members, span);
        assert(have_rows(ctx, windows, members, span, first, mine));
        assert(has_row(ctx, windows, members, span, first, mine[h].key));
        let n = choose|n: int|
            0 <= n < first.len() && has_key_at(
                ctx,
                windows,
                members,
                #[trigger] first[n],
                span,
                mine[h].key,
            );
        lemma_grouped(ctx, span, windows, members, members.len());
        assert(all(n) == mine);
        assert(groups[n].key == mine[h].key);
        let k = choose|k: int| 0 <= k < mine.len() && mine[k] == groups[n];
        assert(k == h) by {
            assert(mine[k].key == mine[h].key);
        }
        assert(groups[n] == mine[h]);
    }
    assert forall|n: int, k: int| 0 <= n < k < groups.len() implies windows[first[n]]
        != windows[first[k]] || (#[trigger] groups[n]).key != (#[trigger] groups[k]).key by {
        assert(keyed_in(ctx, windows, members, first[n]) && keyed_in(
            ctx,
            windows,
            members,
            first[k],
        ));
    }
    groups
}

// ---- From the joined rows
/// Whether aggregates read this of the joined rows, and the `first` and `last` among them in the
/// order of this.
pub(super) open spec fn reads_placed(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
) -> bool {
    read_on(w, all_any(aggs), at, read, only, good) && ends_on(w, aggs, at, placed, good)
}

/// Whether some aggregates, as a module reads them, are those that the query names and the
/// pages speak of ([`Aim`]), on the joined rows.
pub(super) open spec fn are_aims(
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    names: Seq<Text>,
    aims: Seq<Aim>,
    members: Seq<Member>,
    rows: Table,
    good: spec_fn(Record) -> bool,
    aggs: Seq<means::Aggregate>,
) -> bool {
    &&& is_named(l, ctx, ctx.query.outcome@, m, names, aggs, aims)
    &&& exists|
        read: Seq<Option<spec_fn(Record) -> Value>>,
        placed: Seq<spec_fn(Record) -> Seq<Value>>,
        only: Seq<Option<spec_fn(Record) -> bool>>,
    | #[trigger]
        reads_placed(w, aggs, at, read, placed, only, good) && forall|k: int|
            0 <= k < aggs.len() ==> reads_aim(
                ctx,
                members,
                rows,
                w,
                aims[k],
                #[trigger] aggs[k],
                read[k],
                placed[k],
                only[k],
            )
}

/// Whether the rows below the `group` are the joined rows of the pages: each with the values of
/// its keys, and with what the aggregates read. The theorem is of the rows and the windows that it
/// is given: that these are all that the pages have of the events is of what stands below. A row without a value of a key is of no group
/// in either (`grouped_by` drops it), and the theorem is of the others.
pub(super) open spec fn are_joined(
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    by: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    rows: Table,
) -> bool {
    &&& by.len() > 0 || rows.len() > 0
    &&& super::grouped::rows_fit(ctx, windows, members, match_by(ctx.query).len(), rows, values)
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] keyed_in(ctx, windows, members, i)
    &&& forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row)
    &&& forall|i: int| 0 <= i < rows.len() ==> !lacks(ones(values((#[trigger] rows[i]).row)))
    &&& forall|row: Record| (#[trigger] values(row)).len() == by.len()
    &&& forall|here: Scope, k: int|
        within(here, at) && good(here.row) && 0 <= k < by.len() ==> #[trigger] worth(
            w,
            by[k].1,
            here,
            values(here.row)[k],
        )
    &&& forall|aggs: Seq<means::Aggregate>|
        aggs.len() == made.len() && (forall|k: int|
            0 <= k < made.len() ==> says_aggregate((#[trigger] made[k]).formal(), aggs[k]))
            ==> #[trigger] are_aims(l, ctx, m, w, at, names_of(by), aims, members, rows, good, aggs)
}

/// Whether each row that shows a group of the joined rows, under the names of the query, is one
/// that what stands above the `group` can be asked of.
pub(super) open spec fn groups_ask(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    names: Seq<Text>,
    aims: Seq<Aim>,
) -> bool {
    forall|span: Option<Span>, g: Group, aggs: Seq<means::Aggregate>, t: Tuple| #[trigger]
        pages(ctx, windows, members, span).contains(g) && #[trigger] shows_group(
            ctx,
            names,
            aggs,
            aims,
            g,
            t,
        ) && is_named(l, ctx, ctx.query.outcome@, m, names, aggs, aims) ==> is_steady(
            l,
            ctx,
            ctx.query.outcome@,
            m,
            g,
            t.row,
        ) && can_ask(steps, l, ctx, m, w, at, g, t.row)
}

/// Whether some rows are what the pages give for the groups of the joined rows.
pub(super) open spec fn are_found_of(
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    out: Table,
) -> bool {
    exists|groups: Seq<Group>, first: Seq<int>| #[trigger]
        are_the_groups(ctx, windows, members, groups, first) && are_kept(
            l,
            ctx,
            m,
            w,
            at,
            groups,
            out,
        )
}

/// The rows of a query that groups, from its joined rows: a `group` by the keys, the columns of
/// `outcome` and the filters of `condition` give a row for each group of the pages for which
/// the condition is met, and no other, and each fits what the pages ask after `condition`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_query_groups(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    grouped: bool,
    m: int,
    w: World,
    j: formal::Json,
    from: formal::Json,
    below: formal::Json,
    by: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    columns: Seq<(String, Term, ByteSpan)>,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    p: means::Plan,
    at: Scope,
) -> (source: (means::Plan, Scope))
    requires
        steps_through(steps, ctx.query.outcome@, grouped, true),
        grouped || m == ctx.query.outcome@.len(),
        proved_in(steps.at[0]),
        columns == steps.made[ctx.query.outcome@.len() as int].after,
        comes_before(steps.at[ctx.query.outcome@.len() as int], l),
        are_conditions(
            steps.at[ctx.query.outcome@.len() as int],
            l,
            Ctx::Grouped,
            filters,
            of,
            ctx.query.condition@,
        ),
        stands_over(j, from, columns, filters),
        groups_by(from, below, by, made),
        says_plan(j, p),
        w.env == ctx.base.env,
        !is_by_events(ctx),
    ensures
        says_plan(below, source.0),
        within(source.1, at),
        table(w, source.0, source.1) is Err ==> table(w, p, at) is Err,
        table(w, source.0, source.1) matches Ok(rows) ==> forall|
            windows: Seq<Option<Span>>,
            members: Seq<Member>,
            values: spec_fn(Record) -> Seq<Value>,
            good: spec_fn(Record) -> bool,
        | #[trigger]
            are_joined(l, ctx, m, w, at, by, made, aims, windows, members, values, good, rows)
                && groups_ask(steps, l, ctx, m, w, at, windows, members, names_of(by), aims) ==> (
            table(w, p, at) matches Ok(out) && are_found_of(
                l,
                ctx,
                m,
                w,
                at,
                windows,
                members,
                out,
            )),
{
    hide(steps_through);
    hide(are_conditions);
    hide(stands_over);
    hide(comes_before);
    hide(is_group);
    hide(proved_in);
    hide(names_of);
    hide(are_found_of);
    hide(is_by_events);
    hide(are_joined);
    hide(groups_ask);
    hide(are_kept);
    hide(are_shown);
    let upper = lemma_groups_found(
        steps,
        l,
        ctx,
        grouped,
        m,
        w,
        j,
        from,
        columns,
        filters,
        of,
        p,
        at,
    );
    let (group, there) = upper;
    assert(is_group(group, below, by, made));
    let source = (*group->Group_input, there.part(0));
    assert(says_plan(below, source.0)) by {
        reveal(is_group);
    }
    assert(group is Group) by {
        reveal(is_group);
    }
    lemma_group_fails(w, group, there);
    if let Ok(rows) = table(w, source.0, source.1) {
        assert forall|
            windows: Seq<Option<Span>>,
            members: Seq<Member>,
            values: spec_fn(Record) -> Seq<Value>,
            good: spec_fn(Record) -> bool,
        | #[trigger]
            are_joined(l, ctx, m, w, at, by, made, aims, windows, members, values, good, rows)
                && groups_ask(
                steps,
                l,
                ctx,
                m,
                w,
                at,
                windows,
                members,
                names_of(by),
                aims,
            ) implies (table(w, p, at) matches Ok(out) && are_found_of(
            l,
            ctx,
            m,
            w,
            at,
            windows,
            members,
            out,
        )) by {
            lemma_joined_found(
                steps,
                l,
                ctx,
                m,
                w,
                below,
                by,
                made,
                aims,
                windows,
                members,
                values,
                good,
                rows,
                group,
                there,
                p,
                at,
            );
        }
    }
    source
}

/// A `group` over what has no table has none.
proof fn lemma_group_fails(w: World, group: means::Plan, at: Scope)
    requires
        group is Group,
    ensures
        table(w, *group->Group_input, at.part(0)) is Err ==> table(w, group, at) is Err,
{
    reveal(table);
}

/// The same of one way to take the joined rows.
#[verifier::spinoff_prover]
proof fn lemma_joined_found(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    below: formal::Json,
    by: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    rows: Table,
    group: means::Plan,
    there: Scope,
    p: means::Plan,
    at: Scope,
)
    requires
        is_group(group, below, by, made),
        within(there, at),
        w.env == ctx.base.env,
        !is_by_events(ctx),
        table(w, *group->Group_input, there.part(0)) == Ok::<Table, Stop>(rows),
        table(w, group, there) matches Ok(out) ==> forall|
            groups: Seq<Group>,
            names: Seq<Text>,
            aggs: Seq<means::Aggregate>,
            aims: Seq<Aim>,
        | #[trigger]
            are_shown(steps, l, ctx, m, w, at, names, aggs, aims, out, groups) ==> (table(
                w,
                p,
                at,
            ) matches Ok(out) && are_kept(l, ctx, m, w, at, groups, out)),
        are_joined(l, ctx, m, w, at, by, made, aims, windows, members, values, good, rows),
        groups_ask(steps, l, ctx, m, w, at, windows, members, names_of(by), aims),
    ensures
        table(w, p, at) matches Ok(out) && are_found_of(l, ctx, m, w, at, windows, members, out),
{
    hide(is_group);
    hide(is_by_events);
    hide(are_joined);
    hide(groups_ask);
    hide(are_kept);
    hide(are_shown);
    hide(are_the_groups);
    let (groups, first) = lemma_joined_groups(
        steps,
        l,
        ctx,
        m,
        w,
        below,
        by,
        made,
        aims,
        windows,
        members,
        values,
        good,
        rows,
        group,
        there,
        at,
    );
    let out = table(w, group, there)->Ok_0;
    assert(are_shown(
        steps,
        l,
        ctx,
        m,
        w,
        at,
        group->Group_names,
        group->Group_aggs,
        aims,
        out,
        groups,
    ));
}

/// The rows of the `group` show the groups of the joined rows, each of which can be asked.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_joined_groups(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    below: formal::Json,
    by: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    aims: Seq<Aim>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    values: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
    rows: Table,
    group: means::Plan,
    there: Scope,
    at: Scope,
) -> (found: (Seq<Group>, Seq<int>))
    requires
        is_group(group, below, by, made),
        within(there, at),
        w.env == ctx.base.env,
        !is_by_events(ctx),
        table(w, *group->Group_input, there.part(0)) == Ok::<Table, Stop>(rows),
        are_joined(l, ctx, m, w, at, by, made, aims, windows, members, values, good, rows),
        groups_ask(steps, l, ctx, m, w, at, windows, members, names_of(by), aims),
    ensures
        are_the_groups(ctx, windows, members, found.0, found.1),
        table(w, group, there) matches Ok(out) && are_shown(
            steps,
            l,
            ctx,
            m,
            w,
            at,
            group->Group_names,
            group->Group_aggs,
            aims,
            out,
            found.0,
        ),
{
    hide(is_named);
    hide(is_by_events);
    hide(shows_group);
    hide(is_steady);
    hide(is_of_match);
    hide(can_ask);
    hide(super::grouped::rows_fit);
    hide(keyed_in);
    hide(reads_aim);
    hide(pages);
    let names = names_of(by);
    let (keys, aggs) = (group->Group_keys, group->Group_aggs);
    assert(are_aims(l, ctx, m, w, at, names, aims, members, rows, good, aggs));
    let (read, placed, only) = choose|
        read: Seq<Option<spec_fn(Record) -> Value>>,
        placed: Seq<spec_fn(Record) -> Seq<Value>>,
        only: Seq<Option<spec_fn(Record) -> bool>>,
    | #[trigger]
        reads_placed(w, aggs, at, read, placed, only, good) && forall|k: int|
            0 <= k < aggs.len() ==> reads_aim(
                ctx,
                members,
                rows,
                w,
                aims[k],
                #[trigger] aggs[k],
                read[k],
                placed[k],
                only[k],
            );
    assert(reads_placed(w, aggs, there, read, placed, only, good)) by {
        assert forall|here: Scope| #[trigger] within(here, there) implies within(here, at) by {}
    }
    assert forall|here: Scope, k: int|
        within(here, there) && good(here.row) && 0 <= k < keys.terms.len() implies #[trigger] gives(
        w,
        keys.terms[k],
        here,
        values(here.row)[k],
    ) by {
        assert(within(here, at));
        assert(worth(w, by[k].1, here, values(here.row)[k]));
        assert(says_term(by[k].1.formal(), keys.terms[k]));
    }
    assert(aims.len() == aggs.len()) by {
        reveal(is_named);
    }
    assert(windows.len() == rows.len() && members.len() == rows.len()) by {
        reveal(super::grouped::rows_fit);
    }
    lemma_group_gives(
        ctx,
        windows,
        members,
        match_by(ctx.query).len(),
        w,
        group,
        there,
        values,
        aims,
        read,
        placed,
        only,
        good,
        rows,
    );
    let out = table(w, group, there)->Ok_0;
    let first = choose|first: Seq<int>|
        #![trigger first.len()]
        one_each(ctx, names, aggs, aims, windows, members, rows, values, out, first);
    let groups = lemma_groups_shown(
        ctx,
        names,
        aggs,
        aims,
        windows,
        members,
        rows,
        values,
        out,
        first,
    );
    assert forall|i: int| 0 <= i < out.len() implies {
        let g = #[trigger] groups[i];
        &&& shows_group(ctx, names, aggs, aims, g, out[i])
        &&& is_of_match(ctx, g)
        &&& is_steady(l, ctx, ctx.query.outcome@, m, g, out[i].row)
        &&& can_ask(steps, l, ctx, m, w, at, g, out[i].row)
    } by {
        assert(pages(ctx, windows, members, windows[first[i]]).contains(groups[i]));
        assert(is_named(l, ctx, ctx.query.outcome@, m, names, aggs, aims));
    }
    (groups, first)
}

/// The rows of a query that groups as the lowering puts it together (`plans::gathered`): over the
/// joined rows a `group` by what `match` lists and its window (`are_keys`), with the aggregates
/// of `outcome` and then the counts, and over it the columns and the filters. They are what
/// [`lemma_query_groups`] says.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_gathered_groups(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    grouped: bool,
    m: int,
    w: World,
    by_then: Lowering,
    j: formal::Json,
    below: formal::Json,
    keys: Seq<(String, Term)>,
    window: Option<(int, WindowKind, int)>,
    counts: Seq<Aggregate>,
    outcomes: Outcomes,
    aims: Seq<Aim>,
    filters: Seq<(Predicate, ByteSpan)>,
    of: Seq<Part>,
    p: means::Plan,
    at: Scope,
) -> (r: (Seq<(String, Term)>, means::Plan, Scope))
    requires
        steps_through(steps, ctx.query.outcome@, grouped, true),
        grouped || m == ctx.query.outcome@.len(),
        proved_in(steps.at[0]),
        columns_of(outcomes) == steps.made[ctx.query.outcome@.len() as int],
        comes_before(steps.at[ctx.query.outcome@.len() as int], l),
        are_conditions(
            steps.at[ctx.query.outcome@.len() as int],
            l,
            Ctx::Grouped,
            filters,
            of,
            ctx.query.condition@,
        ),
        are_gathered(by_then, j, below, Some((keys, window, counts)), outcomes, filters),
        says_plan(j, p),
        w.env == ctx.base.env,
        !is_by_events(ctx),
    ensures
        are_keys(by_then, keys, window, r.0),
        says_plan(below, r.1),
        within(r.2, at),
        table(w, r.1, r.2) is Err ==> table(w, p, at) is Err,
        table(w, r.1, r.2) matches Ok(rows) ==> forall|
            windows: Seq<Option<Span>>,
            members: Seq<Member>,
            values: spec_fn(Record) -> Seq<Value>,
            good: spec_fn(Record) -> bool,
        | #[trigger]
            are_joined(
                l,
                ctx,
                m,
                w,
                at,
                r.0,
                outcomes.aggregates@ + counts,
                aims,
                windows,
                members,
                values,
                good,
                rows,
            ) && groups_ask(steps, l, ctx, m, w, at, windows, members, names_of(r.0), aims) ==> (
            table(w, p, at) matches Ok(out) && are_found_of(
                l,
                ctx,
                m,
                w,
                at,
                windows,
                members,
                out,
            )),
{
    hide(are_conditions);
    hide(stands_over);
    hide(comes_before);
    hide(are_keys);
    hide(are_found_of);
    hide(are_joined);
    hide(groups_ask);
    let made = outcomes.aggregates@ + counts;
    let from = choose|from: formal::Json| #[trigger]
        is_summed(by_then, from, below, keys, window, made) && stands_over(
            j,
            from,
            outcomes.after@,
            filters,
        );
    let by = choose|by: Seq<(String, Term)>| #[trigger]
        groups_by(from, below, by, made) && are_keys(by_then, keys, window, by);
    let source = lemma_query_groups(
        steps,
        l,
        ctx,
        grouped,
        m,
        w,
        j,
        from,
        below,
        by,
        made,
        aims,
        outcomes.after@,
        filters,
        of,
        p,
        at,
    );
    (by, source.0, source.1)
}

} // verus!
