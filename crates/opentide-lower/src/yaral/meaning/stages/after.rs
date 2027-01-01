//! The rows of a rule or a search: a row for each group that the condition keeps, then `dedup`,
//! `order`, `limit`, `select` and `unselect`; the rows that `export` writes; and named stages.
//!
//! - "Detection Rules (required): Serves as the trigger logic. An alert only triggers if the
//!   conditions resolve to `true` for a given `match` window"; for Search, "Acts as a
//!   post-filter, only returning and rendering records that satisfy the specified expressions"
//!   (condition syntax).
//! - "Adding UDM fields to this section makes sure that the query returns a single result for
//!   each distinct combination of values" (deduplication); which row of each is kept the engine
//!   picks.
//! - `order` sorts the rows and `limit` cuts them (profile, "order"); a rule states no order, and
//!   rows that tie stand as the engine picks. Where a value that is missing stands in an
//!   ascending order no page says (open `missing_order`).
//! - "These keywords only alter how data is displayed; they don't change the underlying search
//!   logic" (select and unselect): a stage's rows are not cut by them.
//! - "Stage fields correspond with the stage's `match` and `outcome` variables"; "The
//!   `window_start` and `window_end` are integer fields expressed in seconds since the Unix
//!   epoch"; "Each stage can reference stages defined earlier in the query"; "A query must have a
//!   root stage, which is processed after all named stages" (multi-stage queries).
//!
//! [`rule_gives`] and [`search_gives`] are relations: where the engine picks (a row of `dedup`,
//! the order of ties, an array's elements past its cap, the blocks of a tumbling window it looks
//! at), several lists of rows are given.
//!
//! What is the vendor's, and so any rows ([`is_vendors`]): a `left join` or `right join`,
//! `graph_append` and `graph_override` (profile, "section" and "setup"), `suppression_window`
//! (profile, "option"), a window that no page has, a window over the rows of a stage, whose
//! time no page gives, a search that windows the entity graph (the tree does not keep `first`),
//! a window anchored to a detection, and a `limit`, a `dedup` or an option written more than
//! once, of which no page says which counts.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Run, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{joined, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, keys, with};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{
    Argument, Kind, Line, Listed, Part, Path, Query, Sorted, WindowKind, Write,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conditions::{condition_met, countable, counts_of};
#[cfg(verus_keep_ghost)]
use super::data::{Data, Source, data_of};
#[cfg(verus_keep_ghost)]
use super::events::{Ctx, Member, events_of, none_held, rows_of, source_of, with_groups};
#[cfg(verus_keep_ghost)]
use super::groups::{Group, GroupKey, Span, groups_of, is_empty_block, window_of};
#[cfg(verus_keep_ghost)]
use super::outcomes::{assign_all, assignment, is_aggregated, totals_fit};
#[cfg(verus_keep_ghost)]
use super::reads::{is_table, match_by, variables};
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, From, Step};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::{
    field_key, field_value, is_list, looked, named, record, rootless, seen, steps_of, whole,
};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::functions::{folded, search_ignores};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::{boxed, typing, value};

verus! {

/// The row of one group.
pub ghost struct Found {
    /// The events it is of, where no `match` or aggregate made it of many.
    pub events: Map<Text, nat>,
    /// The identities of the events of all its rows.
    pub behind: Set<Text>,
    /// What its outcomes, its condition, `dedup`, `order` and `select` are asked of.
    pub asked: Asked,
    /// The `match` and outcome variables and the window's bounds.
    pub columns: Record,
}

/// A row of the result, and the events it is of: "the event sample uses `event_original`"
/// (repeated fields).
pub ghost struct Shown {
    /// What it shows.
    pub row: Record,
    /// The identities of its events.
    pub behind: Set<Text>,
}

/// The name of a field's column: its names behind the source, with dots.
pub open spec fn field_name(path: Path) -> Text {
    named(rootless(steps_of(path)))
}

/// A field's column has its path as its name, "after its event variable where the same path of
/// another event is one too, which no page names" (profile, "match").
pub open spec fn column_name(among: Seq<Part>, path: Path) -> Text {
    let clashes = exists|i: int|
        0 <= i < among.len() && ((#[trigger] among[i]).is matches Kind::Field(other) && other.of@
            != path.of@ && field_name(other) == field_name(path));
    if clashes && path.of@.len() > 0 {
        path.of@ + seq!['.'] + field_name(path)
    } else {
        field_name(path)
    }
}

/// The column of a thing that `match`, `select` or `unselect` names.
pub open spec fn name_of(among: Seq<Part>, part: Part) -> Text {
    match part.is {
        Kind::Field(path) => column_name(among, path),
        Kind::Variable(x) => x@,
        Kind::Bound(start) => if start {
            "window_start"@
        } else {
            "window_end"@
        },
        _ => Seq::empty(),
    }
}

/// What the `match` variables hold in a group.
pub open spec fn match_held(by: Seq<Part>, values: Seq<Value>) -> Map<Text, Value>
    decreases by.len(),
{
    if by.len() == 0 || by.len() > values.len() {
        Map::empty()
    } else {
        let before = match_held(by.drop_last(), values);
        match by.last().is {
            Kind::Variable(x) => before.insert(x@, values[by.len() - 1]),
            _ => before,
        }
    }
}

/// What a group has of the fields that `match` names, as the meaning of a field looks them up.
pub open spec fn match_fields(by: Seq<Part>, values: Seq<Value>) -> Map<(Text, Seq<Step>), Value>
    decreases by.len(),
{
    if by.len() == 0 || by.len() > values.len() {
        Map::empty()
    } else {
        let before = match_fields(by.drop_last(), values);
        match by.last().is {
            Kind::Field(path) => before.insert(field_key(path), values[by.len() - 1]),
            _ => before,
        }
    }
}

/// Whether the parts beside an aggregate are asked of the group, and not of an event: where
/// `match` groups, and in a search that aggregates without it. A rule without `match` is asked
/// of its event: "Scalar event fields, scalar event placeholders, and constants can be wrapped in
/// aggregation functions in queries that don't include a `match` section" (outcome syntax).
pub open spec fn of_groups(ctx: Ctx) -> bool {
    match_by(ctx.query).len() > 0 || (ctx.base.search && is_aggregated(ctx.query))
}

/// The first row of a group, or none.
pub open spec fn first_of(g: Group) -> Member {
    if g.members.len() > 0 {
        g.members[0]
    } else {
        Member { picks: Map::empty(), groups: Map::empty(), held: none_held() }
    }
}

/// What the outcomes and the condition of a group are asked of, before its outcomes: the events
/// and placeholders of its first row where nothing made it of many, what `match` and the
/// window say, the counts and the aggregates. A rule's window has its bounds as times:
/// "`window_start`: The beginning boundary of the time bucket" (windowing logic).
pub open spec fn group_asked(ctx: Ctx, g: Group, totals: Map<ByteSpan, Value>) -> Asked {
    let by = match_by(ctx.query);
    let first = first_of(g);
    Asked {
        of: with_groups(events_of(ctx, variables(ctx.query), first.picks), first.groups),
        held: if by.len() > 0 {
            match_held(by, g.values)
        } else {
            first.held.values
        },
        typed: first.held.typed,
        counts: counts_of(ctx, g.members, countable(ctx.query)),
        totals,
        grouped: of_groups(ctx),
        fields: match_fields(by, g.values),
        bounds: match g.key.span {
            Some(s) => Some((Value::Time(s.start), Value::Time(end_shown(ctx.base.env, s)))),
            None => None,
        },
        ..ctx.base
    }
}

/// The value of `window_end`: "`window_end`: The closing boundary of the time bucket", and the
/// page draws a block as "`[00:00:00-00:59:59]`" (windowing logic), so whether it is the end of
/// the window or the last second in it no page says (open `window_end`: the end, or a second
/// before it).
pub open spec fn end_shown(env: Env, s: Span) -> int {
    if second(env, "yaral:window_end"@) {
        s.end - 1_000_000_000
    } else {
        s.end
    }
}

/// The columns of `match`.
pub open spec fn match_columns(by: Seq<Part>, values: Seq<Value>, n: nat) -> Record
    decreases n,
{
    if n == 0 || n > by.len() || n > values.len() {
        Seq::empty()
    } else {
        with(match_columns(by, values, (n - 1) as nat), name_of(by, by[n - 1]), values[n - 1])
    }
}

/// With the column of each outcome variable.
pub open spec fn outcome_columns(row: Record, held: Map<Text, Value>, lines: Seq<Line>) -> Record
    decreases lines.len(),
{
    if lines.len() == 0 {
        row
    } else {
        let before = outcome_columns(row, held, lines.drop_last());
        match assignment(lines.last()) {
            Some((x, _)) => if held.contains_key(x) {
                with(before, x, held[x])
            } else {
                before
            },
            None => before,
        }
    }
}

/// The identities of the events of some variables of one row.
pub open spec fn ids_in(ctx: Ctx, m: Member, vars: Seq<Text>) -> Set<Text>
    decreases vars.len(),
{
    if vars.len() == 0 {
        Set::empty()
    } else {
        let before = ids_in(ctx, m, vars.drop_last());
        let v = vars.last();
        if m.picks.contains_key(v) && m.picks[v].row < rows_of(ctx, v).len() && rows_of(
            ctx,
            v,
        )[m.picks[v].row as int].id is Some {
            before.insert(rows_of(ctx, v)[m.picks[v].row as int].id->Some_0)
        } else {
            before
        }
    }
}

/// The identities of the events of some rows.
pub open spec fn ids_all(ctx: Ctx, members: Seq<Member>) -> Set<Text>
    decreases members.len(),
{
    if members.len() == 0 {
        Set::empty()
    } else {
        ids_all(ctx, members.drop_last()) + ids_in(ctx, members.last(), variables(ctx.query))
    }
}

/// The identities of the events of all the rows of a group.
pub open spec fn behind_of(ctx: Ctx, g: Group) -> Set<Text> {
    ids_all(ctx, g.members)
}

/// The row of a group.
pub open spec fn found_of(ctx: Ctx, g: Group, totals: Map<ByteSpan, Value>) -> Found {
    let q = group_asked(ctx, g, totals);
    let held = assign_all(q, ctx.query.outcome@);
    let by = match_by(ctx.query);
    let grouped = outcome_columns(match_columns(by, g.values, by.len()), held, ctx.query.outcome@);
    let columns = match g.key.span {
        Some(s) => with(
            with(grouped, "window_start"@, Value::Time(s.start)),
            "window_end"@,
            Value::Time(end_shown(ctx.base.env, s)),
        ),
        None => grouped,
    };
    Found { events: g.key.rows, behind: behind_of(ctx, g), asked: Asked { held, ..q }, columns }
}

/// The rows of the groups that the condition keeps, where `totals` picks what each aggregate
/// gives and `empty` the blocks without an event that the engine looks at.
pub open spec fn kept_of(
    ctx: Ctx,
    empty: Seq<Group>,
    totals: spec_fn(GroupKey) -> Map<ByteSpan, Value>,
) -> Seq<Found> {
    (groups_of(ctx) + empty).map_values(|g: Group| found_of(ctx, g, totals(g.key))).filter(
        |f: Found| condition_met(f.asked, ctx.query.condition@),
    )
}

/// Whether these are rows of the groups: "Tumbling windows ... Evaluates fixed time blocks even
/// if zero events occur" (windowing logic), and which blocks the engine looks at no page says.
pub open spec fn is_kept(ctx: Ctx, rows: Seq<Found>) -> bool {
    exists|empty: Seq<Group>, totals: spec_fn(GroupKey) -> Map<ByteSpan, Value>|
        {
            let all = groups_of(ctx) + empty;
            &&& forall|i: int| 0 <= i < empty.len() ==> is_empty_block(ctx, #[trigger] empty[i])
            &&& empty.map_values(|g: Group| g.key).no_duplicates()
            &&& forall|i: int|
                0 <= i < all.len() ==> totals_fit(
                    ctx,
                    (#[trigger] all[i]).members,
                    totals(all[i].key),
                )
            &&& rows == #[trigger] kept_of(ctx, empty, totals)
        }
}

/// Every part that some sections list.
pub open spec fn listed_of(sections: Seq<Listed>) -> Seq<Part> {
    sections.map_values(|s: Listed| s.of@).flatten()
}

/// The steps of a path before its first key or place.
pub open spec fn before_index(steps: Seq<Step>) -> Seq<Step>
    decreases steps.len(),
{
    if steps.len() == 0 || steps[0] is Key || steps[0] is Place {
        Seq::empty()
    } else {
        seq![steps[0]] + before_index(steps.skip(1))
    }
}

/// What a field of a row shows: "Of a map and of a repeated field it is the whole, also where
/// one key or place is written" (profile, "select"). The whole is that of the original event;
/// a field that is no list is what its copy has.
pub open spec fn whole_field(q: Asked, path: Path) -> Value {
    let steps = steps_of(path);
    let cut = before_index(rootless(steps));
    if cut.len() < rootless(steps).len() {
        looked(record(seen(q, path.of@)), named(cut))
    } else if is_list(q, path) {
        Value::List(whole(q, path))
    } else {
        field_value(q, path)
    }
}

/// The value of a thing that `select` shows on a row: of a field of an event, what
/// [`whole_field`] says; of anything else what it is there.
pub open spec fn listed_value(f: Found, part: Part) -> Value {
    match part.is {
        Kind::Field(path) => if !f.asked.grouped && f.asked.of.contains_key(path.of@) {
            whole_field(f.asked, path)
        } else {
            value(f.asked, part, 0)
        },
        _ => value(f.asked, part, 0),
    }
}

/// The key of the values of some parts on a row, by which `order` sorts: each is the value of
/// the expression, also of one key of a map. That the whole of a map or of a repeated field is
/// taken ([`whole_field`]) the page says of what `select` and `unselect` show.
pub open spec fn key_on(f: Found, parts: Seq<Part>) -> Seq<Key> {
    as_keys(parts.map_values(|p: Part| value(f.asked, p, 0)))
}

/// Whether a part is a repeated field of an event on a row.
pub open spec fn is_list_of_event(f: Found, part: Part) -> bool {
    part.is matches Kind::Field(path) && !f.asked.grouped && f.asked.of.contains_key(path.of@)
        && is_list(f.asked, path)
}

/// The value of a thing that `dedup` lists on a row. "To deduplicate UDM searches, add these
/// fields to the dedup section: Any non-repeated, non-array, and non-grouped event fields"
/// (deduplication): a repeated field of an event is the vendor's box. Whether two texts that
/// differ in letter case are one value is on no page: it goes by the search's own setting
/// (open `search_case`), as its comparisons do.
pub open spec fn unique_value(f: Found, part: Part) -> Value {
    if is_list_of_event(f, part) {
        boxed(f.asked, part)
    } else if search_ignores(f.asked) && typing(f.asked, part) is Text {
        folded(value(f.asked, part, 0))
    } else {
        value(f.asked, part, 0)
    }
}

/// The key of what `dedup` lists on a row.
pub open spec fn unique_on(f: Found, parts: Seq<Part>) -> Seq<Key> {
    as_keys(parts.map_values(|p: Part| unique_value(f, p)))
}

/// Whether `at` picks one row of each key.
pub open spec fn one_of_each(found: Seq<Seq<Key>>, at: Seq<int>) -> bool {
    &&& forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < found.len()
    &&& forall|i: int, j: int|
        0 <= i < j < at.len() ==> found[#[trigger] at[i]] != found[#[trigger] at[j]]
    &&& forall|k: int| 0 <= k < found.len() ==> has_picked(found, at, #[trigger] found[k])
}

/// Whether one of the rows that `at` picks has this key.
pub open spec fn has_picked(found: Seq<Seq<Key>>, at: Seq<int>, one: Seq<Key>) -> bool {
    exists|i: int| 0 <= i < at.len() && found[#[trigger] at[i]] == one
}

/// What `dedup` may give: the engine picks the row of each key.
pub open spec fn is_deduped(ctx: Ctx, before: Seq<Found>, after: Seq<Found>) -> bool {
    let parts = listed_of(ctx.query.dedup@);
    if parts.len() == 0 {
        after == before
    } else {
        let found = before.map_values(|f: Found| unique_on(f, parts));
        exists|at: Seq<int>| #[trigger]
            one_of_each(found, at) && after == at.map_values(|i: int| before[i])
    }
}

/// What `order` sorts by, and whether the greatest comes first: "If the order (`asc` or `desc`)
/// is not specified, it defaults to `asc`" (statistics in search).
pub open spec fn sorts(query: Query) -> Seq<(Part, bool)> {
    query.order@.map_values(|s: Sorted| s.by@).flatten()
}

/// Which of two rows comes first by the values they are sorted by: the first that differ decide.
/// A value that is missing is less than each other, so it is last where the greatest comes
/// first: no page says so, it is GoogleSQL's order. In an ascending order no page says where it stands: before the others, or behind
/// them (open `missing_order`).
pub open spec fn stands(env: Env, a: Seq<Key>, b: Seq<Key>, down: Seq<bool>) -> Order
    decreases down.len(),
{
    if down.len() == 0 || a.len() == 0 || b.len() == 0 {
        Order::Tied
    } else {
        let here = keys(a[0], b[0]);
        if here is Tied {
            stands(env, a.skip(1), b.skip(1), down.skip(1))
        } else if down[0] || ((a[0] is Missing || b[0] is Missing) && second(
            env,
            "yaral:missing_order"@,
        )) {
            opentide_semantics::value::turned(here)
        } else {
            here
        }
    }
}

/// Whether rows with these sort values are in order when taken as `at` says.
pub open spec fn is_sorted_by(
    env: Env,
    found: Seq<Seq<Key>>,
    down: Seq<bool>,
    at: Seq<int>,
) -> bool {
    forall|i: int, j: int|
        0 <= i < j < at.len() ==> !(stands(
            env,
            found[#[trigger] at[i]],
            found[#[trigger] at[j]],
            down,
        ) is After)
}

/// What `order` may give: rows that are tied, and all rows without it, stand as the engine picks.
pub open spec fn is_in_order(ctx: Ctx, before: Seq<Found>, after: Seq<Found>) -> bool {
    let by = sorts(ctx.query);
    let parts = by.map_values(|s: (Part, bool)| s.0);
    let down = by.map_values(|s: (Part, bool)| s.1);
    let found = before.map_values(|f: Found| key_on(f, parts));
    exists|at: Seq<int>| #[trigger]
        is_order(at, before.len()) && is_sorted_by(ctx.base.env, found, down, at) && after
            == at.map_values(|i: int| before[i])
}

/// The first rows that each `limit` leaves.
pub open spec fn limited<T>(rows: Seq<T>, limits: Seq<opentide_yaral::reading::Limited>) -> Seq<T>
    decreases limits.len(),
{
    if limits.len() == 0 {
        rows
    } else {
        let before = limited(rows, limits.drop_last());
        if limits.last().most < before.len() {
            before.take(limits.last().most as int)
        } else {
            before
        }
    }
}

/// Whether a variable of a query is read from the rows of a source.
pub open spec fn reads_from(ctx: Ctx, kind: spec_fn(From) -> bool) -> bool {
    let vars = variables(ctx.query);
    exists|i: int| 0 <= i < vars.len() && kind(source_of(ctx, #[trigger] vars[i]))
}

/// Whether a variable of a query is read from the rows of a stage.
pub open spec fn reads_a_stage(ctx: Ctx) -> bool {
    reads_from(ctx, |f: From| f is Stage)
}

/// Whether a search windows the entity graph. "By default, if you omit the `first` keyword, the
/// query evaluates the entire time range of the record", and with `first` over its start
/// (statistics in search, "Group data sources over time ranges"); the query's tree does not keep
/// `first`.
pub open spec fn windows_the_graph(ctx: Ctx) -> bool {
    ctx.base.search && window_of(ctx.query) is Some && reads_from(ctx, |f: From| f is Graph)
}

/// Whether a window is anchored to a detection, which is over a time window and not at one time.
pub open spec fn pivots_on_a_detection(ctx: Ctx) -> bool {
    match window_of(ctx.query) {
        Some(w) => match w.kind {
            WindowKind::After(pivot) | WindowKind::Before(pivot) => source_of(
                ctx,
                pivot@,
            ) is Detections,
            _ => false,
        },
        None => false,
    }
}

/// Whether a query has what is not translated, whose rows are the vendor's: a `left join` or
/// `right join`, `graph_append` or `graph_override`, `suppression_window`, a window that no page
/// has, a window over the rows of a stage, which have no time a page gives, a search that windows
/// the entity graph, and a window anchored to a detection. So are the rows of a query that
/// writes `limit`, `dedup` or one option twice: no page says which of them counts.
pub open spec fn is_vendors(ctx: Ctx) -> bool {
    let query = ctx.query;
    ||| exists|i: int| 0 <= i < query.events@.len() && (#[trigger] query.events@[i]).says is Outer
    ||| exists|i: int|
        0 <= i < query.setup@.len() && ((#[trigger] query.setup@[i]).does is Override
            || query.setup@[i].does is Append)
    ||| exists|i: int|
        0 <= i < query.options@.len() && (#[trigger] query.options@[i]).name@
            == "suppression_window"@
    ||| window_of(query) matches Some(w) && (w.kind is Other || (!(w.kind is Tumbling)
        && w.seconds is None) || reads_a_stage(ctx))
    ||| windows_the_graph(ctx)
    ||| pivots_on_a_detection(ctx)
    ||| query.limit@.len() + (if query.limit_unsaid {
        1int
    } else {
        0int
    }) > 1
    ||| query.dedup@.len() > 1
    ||| exists|i: int, j: int|
        0 <= i < j < query.options@.len() && (#[trigger] query.options@[i]).name@ == (
        #[trigger] query.options@[j]).name@
}

/// Whether these may be the rows of a rule, search or stage before `select` and `unselect`.
pub open spec fn is_found(ctx: Ctx, rows: Seq<Found>) -> bool {
    exists|kept: Seq<Found>, once: Seq<Found>, ordered: Seq<Found>|
        {
            &&& #[trigger] is_kept(ctx, kept)
            &&& #[trigger] is_deduped(ctx, kept, once)
            &&& #[trigger] is_in_order(ctx, once, ordered)
            &&& rows == limited(ordered, ctx.query.limit@)
        }
}

/// The fields that `select` and `unselect` keep whatever they list: "Google SecOps always returns
/// the following core metadata fields, even if you omit them from `select` or include them in
/// `unselect`: UDM events: `metadata.id`, `metadata.event_timestamp`, `metadata.enrichment_state`;
/// ECG entities: `graph.metadata.entity_type`, `graph.metadata.interval.start_time`" (UDM search).
/// The first two are the event's identity and its time. No UDM event has the fields of an entity.
pub open spec fn is_mandatory(name: Text) -> bool {
    name == "$id"@ || name == "$time"@ || is_kept_field(name)
}

/// Those of them that are fields with a column of their own name.
pub open spec fn is_kept_field(name: Text) -> bool {
    name == "metadata.enrichment_state"@ || name == "metadata.entity_type"@ || name
        == "metadata.interval.start_time"@
}

/// The names of a path, dotted.
pub open spec fn dotted_names(names: Seq<Text>) -> Text {
    joined(names, seq!['.'])
}

/// A record without what is at a dotted name or under it.
pub open spec fn without(r: Record, name: Text) -> Record {
    r.filter(
        |c: (Text, Value)|
            name.len() == 0 || !(c.0 == name || starts(c.0, name + seq!['.'])) || is_mandatory(c.0),
    )
}

/// A record without the fields that `unselect` lists: the whole field also where a key or a
/// place of it is written.
pub open spec fn unselected(r: Record, parts: Seq<Part>) -> Record
    decreases parts.len(),
{
    if parts.len() == 0 {
        r
    } else {
        let before = unselected(r, parts.drop_last());
        match parts.last().is {
            Kind::Field(path) => without(before, named(before_index(rootless(steps_of(path))))),
            _ => before,
        }
    }
}

/// With what each of the listed things shows.
pub open spec fn selected(ctx: Ctx, f: Found, row: Record, parts: Seq<Part>) -> Record
    decreases parts.len(),
{
    if parts.len() == 0 {
        row
    } else {
        let before = selected(ctx, f, row, parts.drop_last());
        let part = parts.last();
        let name = name_of(listed_of(ctx.query.select@), part);
        match part.is {
            Kind::Field(_) => with(before, name, listed_value(f, part)),
            _ => if f.asked.held.contains_key(name) {
                with(before, name, f.asked.held[name])
            } else {
                before
            },
        }
    }
}

/// With the fields of the events of some variables, each name after its variable where there are
/// several.
pub open spec fn event_fields(ctx: Ctx, f: Found, vars: Seq<Text>, many: bool) -> Record
    decreases vars.len(),
{
    if vars.len() == 0 {
        Seq::empty()
    } else {
        let before = event_fields(ctx, f, vars.drop_last(), many);
        let var = vars.last();
        if f.events.contains_key(var) && f.asked.of.contains_key(var) {
            let parts = listed_of(ctx.query.unselect@).filter(
                |p: Part| p.is matches Kind::Field(path) && path.of@ == var,
            );
            let kept = unselected(f.asked.of[var].event, parts);
            let named = if many {
                kept.map_values(|c: (Text, Value)| (var + seq!['.'] + c.0, c.1))
            } else {
                kept
            };
            opentide_semantics::value::over(before, named)
        } else {
            before
        }
    }
}

/// Whether the rows are those of events: a search with no `match` and no aggregate, "single
/// event searches" (select and unselect), that is not the root of a multi-stage query: "All
/// multi-stage queries behave like statistics Search queries (the output consists of aggregated
/// statistics rather than unaggregated events or data table rows)" (multi-stage queries).
pub open spec fn is_of_events(ctx: Ctx) -> bool {
    &&& ctx.base.search
    &&& match_by(ctx.query).len() == 0
    &&& !is_aggregated(ctx.query)
    &&& ctx.data.stages == Map::<Text, Seq<Source>>::empty()
}

/// Whether some listed thing has this column.
pub open spec fn lists(parts: Seq<Part>, among: Seq<Part>, name: Text) -> bool {
    exists|i: int| 0 <= i < parts.len() && name_of(among, #[trigger] parts[i]) == name
}

/// What a row of the result shows: of a search of events, the events' fields with the outcomes;
/// of groups, the `match` and outcome variables and the window. `select` "Specifies the list of
/// UDM fields, `outcome` variables, or `match` variables to include in the query results", and
/// `unselect` those to leave out (select and unselect).
///
/// Beside a data table "the results reference the data table rows that are linked to the matching
/// events", and the reader of the results picks the table's columns to display (UDM search). Which
/// those are is no part of the query, so they are not here; the lowering has those that it reads.
pub open spec fn shown(ctx: Ctx, f: Found) -> Shown {
    let select = listed_of(ctx.query.select@);
    let unselect = listed_of(ctx.query.unselect@);
    let by = match_by(ctx.query);
    let row = if is_of_events(ctx) {
        let vars = variables(ctx.query).filter(|v: Text| !is_table(v));
        if select.len() > 0 {
            let mandatory = event_fields(ctx, f, vars, vars.len() > 1).filter(
                |c: (Text, Value)| is_mandatory(c.0),
            );
            selected(ctx, f, mandatory, select)
        } else {
            opentide_semantics::value::over(
                event_fields(ctx, f, vars, vars.len() > 1),
                f.columns.filter(|c: (Text, Value)| !lists(unselect, unselect, c.0)),
            )
        }
    } else if select.len() > 0 {
        f.columns.filter(|c: (Text, Value)| lists(select, by, c.0))
    } else {
        f.columns.filter(|c: (Text, Value)| !lists(unselect, by, c.0))
    };
    Shown { row, behind: f.behind }
}

/// Whether these may be the rows of the result.
pub open spec fn gives(ctx: Ctx, rows: Seq<Shown>) -> bool {
    ||| is_vendors(ctx)
    ||| exists|found: Seq<Found>| #[trigger]
        is_found(ctx, found) && rows == found.map_values(|f: Found| shown(ctx, f))
}

/// What a query is asked with before anything is read: the environment, its text, the time of
/// the run and the vendor's answers for its boxes.
pub open spec fn base_of(
    text: Text,
    env: Env,
    run: Run,
    said: spec_fn(Text, Seq<Value>) -> Value,
    search: bool,
) -> Asked {
    Asked {
        env,
        own: Map::empty(),
        query: text,
        now: run.now,
        search,
        said,
        of: Map::empty(),
        held: Map::empty(),
        typed: Map::empty(),
        counts: Map::empty(),
        totals: Map::empty(),
        grouped: false,
        fields: Map::empty(),
        bounds: None,
    }
}

/// Whether a rule may give these rows: one detection for each group that its condition keeps.
/// `text` is the text of the query, which a box is told a part of, and `said` what the vendor
/// answers for each box.
pub open spec fn rule_gives(
    text: Text,
    rule: Query,
    env: Env,
    run: Run,
    said: spec_fn(Text, Seq<Value>) -> Value,
    rows: Seq<Shown>,
) -> bool {
    gives(
        Ctx { base: base_of(text, env, run, said, false), data: data_of(env, run), query: rule },
        rows,
    )
}

/// The row that a later stage reads: its columns, the window's bounds as whole seconds. It has
/// no time and is no event.
pub open spec fn stage_row(f: Found) -> Source {
    Source {
        record: f.columns.map_values(
            |c: (Text, Value)|
                if c.0 == "window_start"@ || c.0 == "window_end"@ {
                    match c.1 {
                        Value::Time(n) => (c.0, Value::Int(n / 1_000_000_000)),
                        _ => c,
                    }
                } else {
                    c
                },
        ),
        time: None,
        id: None,
    }
}

/// Whether the named stages, in their order, may leave these rows to read. A stage's rows are
/// those before `select` and `unselect`.
pub open spec fn is_staged(
    base: Asked,
    data: Data,
    stages: Seq<(String, Query)>,
    after: Data,
) -> bool
    decreases stages.len(),
{
    if stages.len() == 0 {
        after == data
    } else {
        exists|before: Data, found: Seq<Found>|
            {
                &&& #[trigger] is_staged(base, data, stages.drop_last(), before)
                &&& (is_vendors(Ctx { base, data: before, query: stages.last().1 })
                    || #[trigger] is_found(
                    Ctx { base, data: before, query: stages.last().1 },
                    found,
                ))
                &&& after == Data {
                    stages: before.stages.insert(
                        stages.last().0@,
                        found.map_values(|f: Found| stage_row(f)),
                    ),
                    ..before
                }
            }
    }
}

/// Whether a search may give these rows: the named stages in their order, then the search itself.
pub open spec fn search_gives(
    text: Text,
    stages: Seq<(String, Query)>,
    query: Query,
    env: Env,
    run: Run,
    said: spec_fn(Text, Seq<Value>) -> Value,
    rows: Seq<Shown>,
) -> bool {
    let base = base_of(text, env, run, said, true);
    exists|staged: Data| #[trigger]
        is_staged(base, data_of(env, run), stages, staged) && gives(
            Ctx { base, data: staged, query },
            rows,
        )
}

/// The row that a `write_row` writes of a row of the result: each column of the table with its
/// value.
pub open spec fn written(f: Found, args: Seq<Argument>) -> Record
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        let before = written(f, args.drop_last());
        let arg = args.last();
        match (arg.name, arg.value) {
            (Some(name), Some(v)) => with(before, name@, value(f.asked, v, 0)),
            _ => before,
        }
    }
}

/// What a `write_row` writes to its table of the rows of a result.
pub open spec fn exported(found: Seq<Found>, write: Write) -> Seq<Record> {
    found.map_values(|f: Found| written(f, write.args@))
}

} // verus!
