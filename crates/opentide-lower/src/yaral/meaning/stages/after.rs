//! The rows of a rule or a search: a row for each group that the condition keeps, then `dedup`,
//! `order`, `limit`, `select` and `unselect`; the rows that `export` writes; and named stages.
//!
//! - "Deduplication occurs after outcomes are determined" and gives "a single result for each
//!   distinct combination of values" (deduplication).
//! - "Sorts results … If the order (`asc` or `desc`) is not specified, it defaults to `asc`";
//!   "`limit`: the maximum number of rows" (statistics in search).
//! - "`select` and `unselect` … only alter how data is displayed; they don't change the underlying
//!   search logic" (select and unselect): a stage's rows are not cut by them.
//! - "Stage fields correspond with the stage's match and outcome variables"; "`window_start` and
//!   `window_end` are integer fields expressed in seconds"; "each stage can reference stages
//!   defined earlier"; "the root stage is processed after all named stages" (multi-stage queries).
//!
//! [`rule_gives`] and [`search_gives`] are relations: where an engine picks, several lists of rows
//! are given.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::starts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, keys, with};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{
    Does, Kind, Part, Path, Query, Says, WindowKind, Write,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conditions::{condition_met, countable, counts_of};
#[cfg(verus_keep_ghost)]
use super::data::{Data, Source, dotted, whole, zero_of};
#[cfg(verus_keep_ghost)]
use super::events::{
    Ctx, Held, Member, events_of, rows_of, source_of, typing_of,
};
#[cfg(verus_keep_ghost)]
use super::given::value;
#[cfg(verus_keep_ghost)]
use super::groups::{Group, GroupKey, groups_of, is_empty_block, window_of};
#[cfg(verus_keep_ghost)]
use super::outcomes::{assign_all, assignment, is_aggregated, totals_fit};
#[cfg(verus_keep_ghost)]
use super::reads::{
    behind_root, is_plain, is_table, match_by, names_of, parts_of, steps_of, variables,
};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, From, Step, Typing, schema_field, root_message};

verus! {

/// The row of one group.
pub ghost struct Found {
    /// The events it is of, where no `match` or aggregate made it of many.
    pub events: Map<Text, nat>,
    /// What is asked of the group.
    pub asked: Asked,
    /// The `match` and outcome variables and the window's bounds.
    pub columns: Record,
}

/// A row of the result.
pub ghost struct Shown {
    /// The events it is of, where it is of one of each variable.
    pub events: Map<Text, nat>,
    /// What it shows.
    pub row: Record,
}

/// The name of a field's column.
pub open spec fn field_name(path: Path) -> Text {
    dotted(names_of(behind_root(path.steps@)))
}

/// A field's column has its path as its name, "after its event variable where the same path of
/// another event is one too" (profile, "match").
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

/// What a group has of the fields that `match` names.
pub open spec fn match_fields(by: Seq<Part>, values: Seq<Value>) -> Map<(Text, Seq<Step>), Value>
    decreases by.len(),
{
    if by.len() == 0 || by.len() > values.len() {
        Map::empty()
    } else {
        let before = match_fields(by.drop_last(), values);
        match by.last().is {
            Kind::Field(path) => before.insert(
                (path.of@, steps_of(path.steps@)),
                values[by.len() - 1],
            ),
            _ => before,
        }
    }
}

/// What the rest of a query is asked of for a group, before its outcomes: the events and
/// placeholders of its first row where nothing made it of many, what `match` and the window say,
/// the counts and the aggregates.
pub open spec fn group_asked(ctx: Ctx, g: Group, totals: Map<ByteSpan, Value>) -> Asked {
    let by = match_by(ctx.query);
    let first = if g.members.len() > 0 {
        g.members[0]
    } else {
        Member {
            picks: Map::empty(),
            held: Held { values: Map::empty(), typed: Map::empty(), by: Set::empty() },
        }
    };
    Asked {
        of: events_of(ctx, variables(ctx.query), first.picks),
        held: if by.len() > 0 {
            match_held(by, g.values)
        } else {
            first.held.values
        },
        typed: first.held.typed,
        counts: counts_of(ctx, g.members, countable(ctx.query)),
        totals,
        grouped: by.len() > 0 || is_aggregated(ctx.query),
        fields: match_fields(by, g.values),
        bounds: match g.key.span {
            Some(s) => Some((Value::Time(s.start), Value::Time(s.end))),
            None => None,
        },
        ..ctx.base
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
pub open spec fn outcome_columns(
    row: Record,
    held: Map<Text, Value>,
    lines: Seq<opentide_yaral::reading::Line>,
) -> Record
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

/// The row of a group.
pub open spec fn found_of(ctx: Ctx, g: Group, totals: Map<ByteSpan, Value>) -> Found {
    let q = group_asked(ctx, g, totals);
    let held = assign_all(q, ctx.query.outcome@);
    let by = match_by(ctx.query);
    let grouped = outcome_columns(
        match_columns(by, g.values, by.len()),
        held,
        ctx.query.outcome@,
    );
    let columns = match g.key.span {
        Some(s) => with(
            with(grouped, "window_start"@, Value::Time(s.start)),
            "window_end"@,
            Value::Time(s.end),
        ),
        None => grouped,
    };
    Found { events: g.key.rows, asked: Asked { held, ..q }, columns }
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

/// Whether these are rows of the groups.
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
pub open spec fn listed_of(sections: Seq<opentide_yaral::reading::Listed>) -> Seq<Part> {
    sections.map_values(|s: opentide_yaral::reading::Listed| s.of@).flatten()
}

/// The value of a thing that `dedup` or `order` names on a row: of a whole field of an event, the
/// whole of it, and of anything else what it is there.
pub open spec fn listed_value(ctx: Ctx, f: Found, part: Part) -> Value {
    match part.is {
        Kind::Field(path) => if is_plain(path.steps@) && !f.asked.fields.contains_key(
            (path.of@, steps_of(path.steps@)),
        ) && f.asked.of.contains_key(path.of@) {
            match whole(f.asked.of[path.of@].event, names_of(behind_root(path.steps@))) {
                Some(v) => v,
                None => value(f.asked, part, 0),
            }
        } else {
            value(f.asked, part, 0)
        },
        _ => value(f.asked, part, 0),
    }
}

/// The key of the values of some parts on a row.
pub open spec fn key_on(ctx: Ctx, f: Found, parts: Seq<Part>) -> Seq<Key> {
    as_keys(parts.map_values(|p: Part| listed_value(ctx, f, p)))
}

/// Whether `at` picks one row of each key.
pub open spec fn one_of_each(found: Seq<Seq<Key>>, at: Seq<int>) -> bool {
    &&& forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < found.len()
    &&& forall|i: int, j: int|
        0 <= i < j < at.len() ==> found[#[trigger] at[i]] != found[#[trigger] at[j]]
    &&& forall|k: int|
        0 <= k < found.len() ==> exists|i: int|
            0 <= i < at.len() && found[#[trigger] at[i]] == #[trigger] found[k]
}

/// What `dedup` may give: the engine picks the row of each key.
pub open spec fn is_deduped(ctx: Ctx, before: Seq<Found>, after: Seq<Found>) -> bool {
    let parts = listed_of(ctx.query.dedup@);
    if parts.len() == 0 {
        after == before
    } else {
        let found = before.map_values(|f: Found| key_on(ctx, f, parts));
        exists|at: Seq<int>|
            #[trigger] one_of_each(found, at) && after == at.map_values(|i: int| before[i])
    }
}

/// What `order` sorts by, and whether the greatest comes first.
pub open spec fn sorts(query: Query) -> Seq<(Part, bool)> {
    query.order@.map_values(|s: opentide_yaral::reading::Sorted| s.by@).flatten()
}

/// Which of two rows comes first by the values they are sorted by: the first that differ decide.
pub open spec fn stands(a: Seq<Key>, b: Seq<Key>, down: Seq<bool>) -> Order
    decreases down.len(),
{
    if down.len() == 0 || a.len() == 0 || b.len() == 0 {
        Order::Tied
    } else {
        let here = keys(a[0], b[0]);
        if here is Tied {
            stands(a.skip(1), b.skip(1), down.skip(1))
        } else if down[0] {
            opentide_semantics::value::turned(here)
        } else {
            here
        }
    }
}

/// Whether rows with these sort values are in order when taken as `at` says.
pub open spec fn is_sorted_by(found: Seq<Seq<Key>>, down: Seq<bool>, at: Seq<int>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < at.len() ==> !(stands(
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
    let found = before.map_values(|f: Found| key_on(ctx, f, parts));
    exists|at: Seq<int>|
        #[trigger] is_order(at, before.len()) && is_sorted_by(found, down, at) && after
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

/// Whether a query has what is not translated, whose rows are the vendor's: a `left join` or
/// `right join`, `graph_append` or `graph_override`, `suppression_window`, or a window that no
/// page has.
pub open spec fn is_vendors(query: Query) -> bool {
    ||| exists|i: int|
        0 <= i < query.events@.len() && (#[trigger] query.events@[i]).says is Outer
    ||| exists|i: int|
        0 <= i < query.setup@.len() && ((#[trigger] query.setup@[i]).does is Override
            || query.setup@[i].does is Append)
    ||| exists|i: int|
        0 <= i < query.options@.len() && (#[trigger] query.options@[i]).name@
            == "suppression_window"@
    ||| window_of(query) matches Some(w) && (w.kind is Other || (!(w.kind is Tumbling)
        && w.seconds is None))
}

/// Whether these may be the rows of a rule, search or stage before `select` and `unselect`.
pub open spec fn is_found(ctx: Ctx, rows: Seq<Found>) -> bool {
    ||| is_vendors(ctx.query)
    ||| exists|kept: Seq<Found>, once: Seq<Found>, ordered: Seq<Found>|
        {
            &&& #[trigger] is_kept(ctx, kept)
            &&& #[trigger] is_deduped(ctx, kept, once)
            &&& #[trigger] is_in_order(ctx, once, ordered)
            &&& rows == limited(ordered, ctx.query.limit@)
        }
}

/// The fields that `select` and `unselect` keep whatever they list: "Google SecOps always returns
/// the following core metadata fields" (search, "select and unselect").
pub open spec fn is_mandatory(name: Text) -> bool {
    name == "metadata.id"@ || name == "metadata.event_timestamp"@ || name
        == "metadata.enrichment_state"@ || name == "metadata.entity_type"@ || name
        == "metadata.interval.start_time"@
}

/// How many names of a path, fewer than all, a field's name is.
pub open spec fn prefix_named(name: Text, names: Seq<Text>, k: nat) -> Option<nat>
    decreases names.len() + 1 - k,
{
    if k == 0 || k >= names.len() {
        None
    } else if dotted(names.take(k as int)) == name {
        Some(k)
    } else {
        prefix_named(name, names, k + 1)
    }
}

/// A record without what is at a path or under it, in each element of the lists on the way.
pub open spec fn without(r: Record, names: Seq<Text>) -> Record
    decreases names.len(), 1nat,
{
    let path = dotted(names);
    r.filter(
        |c: (Text, Value)|
            names.len() == 0 || !(c.0 == path || starts(c.0, path + seq!['.'])) || is_mandatory(c.0),
    ).map_values(
        |c: (Text, Value)|
            match prefix_named(c.0, names, 1) {
                Some(k) => if 0 < k < names.len() {
                    (c.0, pruned(c.1, names.skip(k as int)))
                } else {
                    c
                },
                None => c,
            },
    )
}

/// The same inside a value.
pub open spec fn pruned(v: Value, names: Seq<Text>) -> Value
    decreases names.len(), 2nat,
{
    match v {
        Value::Map(r) => Value::Map(without(r, names)),
        Value::List(items) => Value::List(
            items.map_values(
                |item: Value|
                    match item {
                        Value::Map(r) => Value::Map(without(r, names)),
                        _ => item,
                    },
            ),
        ),
        _ => v,
    }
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
            Kind::Field(path) => without(before, names_of(behind_root(path.steps@))),
            _ => before,
        }
    }
}

/// Whether the field at a path of the schema is repeated.
pub open spec fn is_repeated(message: Text, names: Seq<Text>) -> bool
    decreases names.len(),
{
    if names.len() == 0 {
        false
    } else {
        match schema_field(message, names[0]) {
            None => false,
            Some((of, repeated)) => repeated || (of matches Typing::Message(below) && is_repeated(
                below,
                names.skip(1),
            )),
        }
    }
}

/// What a selected field of an event shows: the whole of it; without it an empty list where it is
/// repeated, else the zero value, where its type has one.
pub open spec fn selected_field(ctx: Ctx, f: Found, path: Path) -> Option<Value> {
    let names = names_of(behind_root(path.steps@));
    let event = if f.asked.of.contains_key(path.of@) {
        f.asked.of[path.of@].event
    } else {
        Seq::empty()
    };
    let message = root_message(super::reads::root_of(path.steps@));
    match whole(event, names) {
        Some(v) => Some(v),
        None => if source_of(ctx, path.of@) is Stage {
            None
        } else if is_repeated(message, names) {
            Some(Value::List(Seq::empty()))
        } else {
            zero_of(super::data::typing_at(message, names))
        },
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
            Kind::Field(path) => match selected_field(ctx, f, path) {
                Some(v) => with(before, name, v),
                None => before,
            },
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

/// Whether the rows are those of events: a search with no `match` and no aggregate.
pub open spec fn is_of_events(ctx: Ctx) -> bool {
    ctx.base.search && match_by(ctx.query).len() == 0 && !is_aggregated(ctx.query)
}

/// Whether some listed thing has this column.
pub open spec fn lists(parts: Seq<Part>, among: Seq<Part>, name: Text) -> bool {
    exists|i: int| 0 <= i < parts.len() && name_of(among, #[trigger] parts[i]) == name
}

/// What a row of the result shows.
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
    Shown { events: f.events, row }
}

/// Whether these may be the rows of the result.
pub open spec fn gives(ctx: Ctx, rows: Seq<Shown>) -> bool {
    ||| is_vendors(ctx.query)
    ||| exists|found: Seq<Found>|
        #[trigger] is_found(ctx, found) && rows == found.map_values(|f: Found| shown(ctx, f))
}

/// Whether a rule may give these rows. `base` says what it is asked with.
pub open spec fn rule_gives(base: Asked, data: Data, rule: Query, rows: Seq<Shown>) -> bool {
    gives(Ctx { base: Asked { search: false, ..base }, data, query: rule }, rows)
}

/// The row that a later stage reads: the window's bounds as whole seconds.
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
        // No page says when a row of a stage is: at the start of its window.
        time: match f.asked.bounds {
            Some((Value::Time(start), _)) => Some(start),
            _ => None,
        },
    }
}

/// Whether the named stages, in their order, may leave these rows to read.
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
                &&& #[trigger] is_found(Ctx { base, data: before, query: stages.last().1 }, found)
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
/// The two are the fields of the reader's search.
pub open spec fn search_gives(
    base: Asked,
    data: Data,
    stages: Seq<(String, Query)>,
    query: Query,
    rows: Seq<Shown>,
) -> bool {
    let base = Asked { search: true, ..base };
    exists|staged: Data|
        #[trigger] is_staged(base, data, stages, staged) && gives(
            Ctx { base, data: staged, query },
            rows,
        )
}

/// The row that a `write_row` writes of a row of the result: each column of the table with its
/// value ("this results in the outcome variables being written to the data table").
pub open spec fn written(
    f: Found,
    args: Seq<opentide_yaral::reading::Argument>,
) -> Record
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
