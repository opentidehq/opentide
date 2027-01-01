//! The columns of a rule's `group` are named as the query names them, each once: what `match`
//! lists, the bounds of its window, and the variables of `outcome`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value};
use opentide_yaral::reading::{Kind, Query};
use vstd::prelude::*;

use super::aggs_read::leaves_none;
use super::entire::rows_of_members;
use super::fits::{has_counted, proved_in, result_column, widens};
use super::found_groups::{are_aims, groups_ask, reads_placed};
use super::group_row::{comes_before, in_turn, is_flat, lemma_before_on, lemma_steps_before};
use super::grouped::{Aim, reads_aim};
use super::grouping::{adds_bounds, names_of};
use super::keyed::names_parts;
use super::lines::{Steps, are_lines, assigned, steps_through};
use super::meaning::stages::events::{Ctx as Pages, Member};
use super::meaning::stages::groups::Span;
use super::meaning::stages::reads::match_by;
use super::query::{Read, WindowKind, is_read, read_by};
use super::row_keys::{is_of_some, totals_read};
use super::shown::{are_apart, columns_named, is_named, is_variable, name_in, part_in};
use super::started::{
    has_named, in_match, is_new, keys_said, keys_told, line_assigns, lines_assign, may_name,
    names_apart, names_field, names_first, starts_plainly, window_kept,
};
use super::stood::assigns;
use super::totalled::{
    aims_of, arguments_ready, lemma_aims_read, lemma_are_proved, lemma_no_more, rows_fitted,
    totals_alone,
};
use super::{Ctx, Lowering};
use crate::form::{Aggregate, Term, Value as _};
use crate::made::nodes::says_aggregate;

verus! {

/// Whether the names of a query's columns are apart, as a writer gives them: each line of
/// `outcome` assigns a variable of its own, without a dot, and none that `match` lists or a name
/// that a bound of the window has; no aggregate is written where another is; and no field that
/// `match` lists is written as a variable of `events`.
pub(super) open spec fn names_stand_apart(query: Query) -> bool {
    let (by, lines) = (match_by(query), query.outcome@);
    &&& forall|k: int| 0 <= k < lines.len() ==> is_own_name(name_in(#[trigger] lines[k]))
    &&& forall|i: int, j: int|
        0 <= i < j < lines.len() ==> name_in(#[trigger] lines[i]) != name_in(#[trigger] lines[j])
    &&& forall|i: int, j: int|
        0 <= i < j < lines.len() ==> part_in(#[trigger] lines[i]).at != part_in(#[trigger] lines[j]).at
    &&& forall|c: int, v: Text|
        0 <= c < by.len() && #[trigger] may_name(by[c], v) ==> !is_bound(v) && (by[c].is is Variable
            ==> is_flat(v)) && (by[c].is is Field ==> !assigns(query, v)) && forall|k: int|
            0 <= k < lines.len() ==> name_in(#[trigger] lines[k]) != v
}

/// Whether a name is one of the two that the bounds of a window have.
pub(super) open spec fn is_bound(v: Text) -> bool {
    v == "window_start"@ || v == "window_end"@
}

/// Whether it is a name that no such column has, without a dot.
pub(super) open spec fn is_own_name(v: Text) -> bool {
    is_flat(v) && !is_bound(v)
}

/// Whether the names that a lowering has for `outcome` are those that its lines assign.
pub(super) open spec fn outcomes_said(l: Lowering, query: Query) -> bool {
    forall|v: Text| #[trigger] l.outcomes.has(v) ==> lines_assign(query.outcome@, v)
}

/// Whether the keys that the code makes of `match` have the names of what it lists, each once.
pub(super) open spec fn keys_headed(keys: Seq<(String, Term)>, query: Query) -> bool {
    &&& keys.len() == match_by(query).len()
    &&& forall|c: int|
        0 <= c < keys.len() ==> may_name(match_by(query)[c], (#[trigger] keys[c]).0@)
    &&& forall|c: int, d: int|
        0 <= c < d < keys.len() ==> (#[trigger] keys[c]).0@ != (#[trigger] keys[d]).0@
}

/// What is read of a query has these names.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_headed(before: Lowering, query: Query, after: Lowering, read: Read)
    requires
        is_read(before, query, after, read),
        is_new(before),
        starts_plainly(query),
        names_apart(query),
        window_kept(query, read.rest),
    ensures
        keys_headed(read.rest.keys@, query),
{
    hide(super::query::are_sorted);
    hide(super::started::are_found);
    hide(super::keyed::keys_covered);
    hide(super::fits::proved_in);
    hide(super::fits::grows);
    let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
        read_by(before, first, then, query, after, read);
    let (names, keys) = (read.names@, read.rest.keys@);
    let by = match_by(query);
    assert(names_first(before, query, first, names));
    assert(names_parts(names, by));
    assert(keys_told(then, Lowering { rows: then.rows, ..after }, names, keys));
    assert forall|c: int| 0 <= c < keys.len() implies may_name(by[c], (#[trigger] keys[c]).0@) by {
        assert(keys[c].0@ == names[c].0@);
        assert(super::keyed::names_part(names[c], by[c]));
        assert(has_named(query, names[c]));
    }
    assert forall|c: int, d: int| 0 <= c < d < keys.len() implies (#[trigger] keys[c]).0@ != (
    #[trigger] keys[d]).0@ by {
        assert(keys[c].0@ == names[c].0@ && keys[d].0@ == names[d].0@);
    }
}

/// A variable that the groups are asked of by its name is one of `match` or of `outcome`.
proof fn lemma_named_whence(l: Lowering, query: Query, m: int, name: Text) -> (r: (
    Option<int>,
    Option<int>,
))
    requires
        in_turn(query.outcome@, m),
        names_stand_apart(query),
        outcomes_said(l, query),
        keys_said(l, query),
        l.placeholders.at(name) is Some ==> assigns(query, name),
        result_column(l, name, Ctx::Grouped),
    ensures
        is_flat(name),
        r.0 is Some || r.1 is Some,
        r.0 matches Some(c) ==> 0 <= c < match_by(query).len() && is_variable(
            match_by(query)[c],
            name,
        ),
        r.1 matches Some(k) ==> 0 <= k < query.outcome@.len() && name_in(query.outcome@[k]) == name,
{
    let (by, lines) = (match_by(query), query.outcome@);
    if l.outcomes.has(name) {
        assert(lines_assign(lines, name));
        let k = choose|i: int| 0 <= i < lines.len() && line_assigns(#[trigger] lines[i], name);
        assert(assigned(lines[k]) is Some);
        assert(name_in(lines[k]) == name);
        (None, Some(k))
    } else {
        assert(l.keys.has(name));
        if names_field(query, name) {
            let i = choose|i: int|
                0 <= i < by.len() && (#[trigger] by[i]).is is Field && may_name(by[i], name);
            assert(may_name(by[i], name));
        }
        assert(in_match(query, name));
        let c = choose|i: int|
            0 <= i < by.len() && ((#[trigger] by[i]).is matches Kind::Variable(x) && x@ == name);
        assert(is_variable(by[c], name));
        assert(may_name(by[c], name));
        (Some(c), None)
    }
}

/// The columns of the `group` of a rule whose names are apart are named as the query names them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_group_named(
    l: Lowering,
    ctx: Pages,
    m: int,
    of: Lowering,
    window: (int, WindowKind, int),
    keys: Seq<(String, Term)>,
    by: Seq<(String, Term)>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
)
    requires
        0 < match_by(ctx.query).len(),
        in_turn(ctx.query.outcome@, m),
        names_stand_apart(ctx.query),
        outcomes_said(l, ctx.query),
        keys_said(l, ctx.query),
        forall|name: Text| #[trigger]
            l.placeholders.at(name) is Some ==> assigns(ctx.query, name),
        forall|name: Text| !#[trigger] has_counted(l, name),
        keys_headed(keys, ctx.query),
        adds_bounds(of, window.0, window.1, window.2, keys, by),
        aggs.len() == m,
        forall|k: int| 0 <= k < m ==> (#[trigger] aggs[k]).name == name_in(ctx.query.outcome@[k]),
        aims == aims_of(ctx.query.outcome@, m),
    ensures
        is_named(l, ctx, ctx.query.outcome@, m, names_of(by), aggs, aims),
{
    let query = ctx.query;
    let (listed, lines) = (match_by(query), query.outcome@);
    let n = keys.len() as int;
    let names = names_of(by);
    let all = columns_named(names, aggs);
    assert forall|c: int| 0 <= c < n implies #[trigger] names[c] == keys[c].0@ && may_name(
        listed[c],
        names[c],
    ) by {
        assert(by.take(n)[c] == by[c]);
    }
    assert(names[n] == "window_start"@ && names[n + 1] == "window_end"@);
    assert("window_start"@ != "window_end"@) by {
        reveal_strlit("window_start");
        reveal_strlit("window_end");
        assert("window_start"@.len() != "window_end"@.len());
    }
    assert forall|k: int| 0 <= k < m implies #[trigger] all[n + 2 + k] == name_in(lines[k]) by {
        assert(all[n + 2 + k] == aggs[k].name);
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies all[i] != all[j] by {
        if i < n + 2 {
            assert(all[i] == names[i]);
        } else {
            assert(all[n + 2 + (i - n - 2)] == name_in(lines[i - n - 2]));
        }
        if j < n + 2 {
            assert(all[j] == names[j]);
        } else {
            assert(all[n + 2 + (j - n - 2)] == name_in(lines[j - n - 2]));
        }
        if i < n {
            assert(may_name(listed[i], names[i]));
        }
    }
    assert(all.no_duplicates());
    assert forall|c: int, name: Text|
        0 <= c < listed.len() && #[trigger] is_variable(listed[c], name) implies names[c]
        == name by {
        assert(may_name(listed[c], names[c]));
    }
    assert forall|name: Text| #[trigger] result_column(l, name, Ctx::Grouped) implies is_flat(name)
        && ((exists|c: int| 0 <= c < listed.len() && #[trigger] is_variable(listed[c], name)) || (
    exists|k: int| 0 <= k < m && name_in(#[trigger] lines[k]) == name) || !all.contains(name)) by {
        let (c, k) = lemma_named_whence(l, query, m, name);
        if c is None && k->0 >= m && all.contains(name) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == name;
            if i < n {
                assert(may_name(listed[i], names[i]));
            } else if i >= n + 2 {
                assert(all[n + 2 + (i - n - 2)] == name_in(lines[i - n - 2]));
            }
            assert(false);
        }
    }
}

/// Whether what stands above the `group` can be asked of each group of the joined rows, with the
/// values that the pages have for its aggregates.
pub(super) open spec fn groups_asked(
    steps: Steps,
    last: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    by: Seq<(String, Term)>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
) -> bool {
    forall|windows: Seq<Option<Span>>, members: Seq<Member>, rows: Table| #[trigger]
        rows_of_members(ctx, own, windows, members, rows) ==> groups_ask(
            steps,
            last,
            ctx,
            m,
            w,
            at,
            windows,
            members,
            names_of(by),
            aims_of(ctx.query.outcome@, m),
        )
}

/// What is named so and read so is what the query aims at.
proof fn lemma_are_aims(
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
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
)
    requires
        is_named(l, ctx, ctx.query.outcome@, m, names, aggs, aims),
        reads_placed(w, aggs, at, read, placed, only, good),
        forall|k: int|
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
            ),
    ensures
        are_aims(l, ctx, m, w, at, names, aims, members, rows, good, aggs),
{
    hide(is_named);
    hide(reads_placed);
    hide(reads_aim);
}

/// So the `group` reads of the joined rows what the pages total of their events, where they fit
/// what is asked of these and the arguments and the groups can be asked.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_totals_read(
    steps: Steps,
    last: Lowering,
    below: Lowering,
    of: Lowering,
    window: (int, WindowKind, int),
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    keys: Seq<(String, Term)>,
    by: Seq<(String, Term)>,
    made: Seq<Aggregate>,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
)
    requires
        0 < match_by(ctx.query).len(),
        !ctx.base.search,
        in_turn(ctx.query.outcome@, m),
        totals_alone(ctx.query),
        names_stand_apart(ctx.query),
        // The lowering.
        steps_through(steps, ctx.query.outcome@, true, true),
        made == steps.made[ctx.query.outcome@.len() as int].aggregates,
        proved_in(steps.at[0]),
        are_lines(steps.at[0], ctx.query.outcome@, true),
        leaves_none(steps.at[0]),
        comes_before(steps.at[ctx.query.outcome@.len() as int], last),
        comes_before(last, below),
        !below.rows,
        !below.search,
        outcomes_said(last, ctx.query),
        keys_said(last, ctx.query),
        forall|name: Text| #[trigger]
            last.placeholders.at(name) is Some ==> assigns(ctx.query, name),
        forall|name: Text| !#[trigger] has_counted(last, name),
        keys_headed(keys, ctx.query),
        adds_bounds(of, window.0, window.1, window.2, keys, by),
        // The world.
        rows_fitted(below, ctx, w, at, own),
        arguments_ready(steps, ctx, m, own),
        groups_asked(steps, last, ctx, m, w, at, by, own),
    ensures
        totals_read(
            steps,
            last,
            ctx,
            m,
            w,
            at,
            by,
            made,
            aims_of(ctx.query.outcome@, m),
            own,
        ),
{
    hide(steps_through);
    hide(are_lines);
    hide(leaves_none);
    hide(proved_in);
    hide(comes_before);
    hide(in_turn);
    hide(totals_alone);
    hide(names_stand_apart);
    hide(outcomes_said);
    hide(keys_said);
    hide(keys_headed);
    hide(adds_bounds);
    hide(rows_fitted);
    hide(arguments_ready);
    hide(rows_of_members);
    hide(groups_ask);
    hide(is_named);
    hide(reads_placed);
    hide(reads_aim);
    hide(super::totalled::are_proved);
    let lines = ctx.query.outcome@;
    let n = lines.len() as int;
    let aims = aims_of(lines, m);
    let (names, good) = (names_of(by), is_of_some(ctx, own));
    assert(0 <= m <= n) by {
        reveal(in_turn);
    }
    lemma_no_more(steps, ctx.query, m, n);
    lemma_are_proved(steps, ctx.query, m);
    assert forall|k: int| 0 <= k < m implies widens(
        #[trigger] steps.mid[k],
        Lowering { defined: steps.mid[k].defined, ..below },
    ) by {
        lemma_steps_before(steps, lines, true, true, k, n);
        lemma_before_on(steps.mid[k], steps.at[n], last);
        lemma_before_on(steps.mid[k], last, below);
        reveal(comes_before);
    }
    assert forall|windows: Seq<Option<Span>>, members: Seq<Member>, rows: Table| #[trigger]
        rows_of_members(ctx, own, windows, members, rows) implies (forall|
        aggs: Seq<means::Aggregate>,
    |
        aggs.len() == made.len() && (forall|k: int|
            0 <= k < made.len() ==> says_aggregate((#[trigger] made[k]).formal(), aggs[k]))
            ==> #[trigger] are_aims(
            last,
            ctx,
            m,
            w,
            at,
            names,
            aims,
            members,
            rows,
            good,
            aggs,
        )) && groups_ask(steps, last, ctx, m, w, at, windows, members, names, aims) by {
        assert forall|aggs: Seq<means::Aggregate>|
            aggs.len() == made.len() && (forall|k: int|
                0 <= k < made.len() ==> says_aggregate(
                    (#[trigger] made[k]).formal(),
                    aggs[k],
                )) implies #[trigger] are_aims(
            last,
            ctx,
            m,
            w,
            at,
            names,
            aims,
            members,
            rows,
            good,
            aggs,
        ) by {
            assert forall|k: int| 0 <= k < m implies says_aggregate(
                steps.made[n].aggregates[k].formal(),
                #[trigger] aggs[k],
            ) by {
                assert(says_aggregate(made[k].formal(), aggs[k]));
            }
            let (read, placed, only) = lemma_aims_read(
                steps,
                below,
                ctx,
                m,
                w,
                at,
                own,
                windows,
                members,
                rows,
                aggs,
            );
            lemma_group_named(last, ctx, m, of, window, keys, by, aggs, aims);
            lemma_are_aims(
                last,
                ctx,
                m,
                w,
                at,
                names,
                aims,
                members,
                rows,
                good,
                aggs,
                read,
                placed,
                only,
            );
        }
    }
}

} // verus!
