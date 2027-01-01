//! Which events meet the `events` section together: one row of its source and one copy of it for
//! each variable, the value of each placeholder, and every line.
//!
//! - "All event variables used in a rule must be joined with every other event variable"
//!   (events syntax): a row has one event of each variable, and every line holds of it.
//! - "`$e1.source.ip = $ip`, `$e2.target.ip = $ip` are equivalent to `$e1.source.ip = $ip`,
//!   `$e1.source.ip = $e2.target.ip`" (events syntax): the first line that can assigns a
//!   placeholder, and every other one that names it compares with that value.
//! - "Placeholders are assigned to each element of each repeated field, not the entire list"
//!   (repeated fields): a placeholder is read on the copy of the row.
//! - "All filters on a data table are applied first, and then the filtered rows from the data
//!   table are joined" (data tables): a table is one variable, so one row meets every line.
//! - "A UDM event will be correlated with an entity context record only when the timestamp of the
//!   UDM event falls within the time interval of the entity context record" (context-aware
//!   analytics). The interval is "a Timestamp start (inclusive) and a Timestamp end (exclusive)",
//!   and "when both start and end are unspecified, the interval matches any time" (the API's
//!   `Interval`). Whether an entity is held to an event of the row that no line joins it with is
//!   open (`interval_events`).
//! - "`graph_exclude`: Remove the rows in the entity graph that match the `join` condition"
//!   (data tables).
//! - A variable that the condition lets have no event is there only where none joins
//!   ([`joined`]): "Unbounded conditions allow the associated event variable to not exist
//!   (non-existence queries), which means it is possible that no occurrence of the event appears
//!   in a detection and any reference to fields on the event variable yields a zero value"
//!   (condition syntax). A line that reads such a variable asks nothing of a row without it.
//! - No page says whether one event can be the event of two variables of a row (open
//!   `same_event`): the known issues page's "combination of events" of three events has none
//!   that is both, beside a join that none of its pairs meets.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Does, Part, Query, Says};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conditions::may_lack;
#[cfg(verus_keep_ghost)]
use super::copies::{
    Copy, copies_from, copies_of, group_copies, groups_read, unnested, unnested_of,
};
#[cfg(verus_keep_ghost)]
use super::data::{Data, Source};
#[cfg(verus_keep_ghost)]
use super::groups::passes_zero;
#[cfg(verus_keep_ghost)]
use super::reads::{
    Use, from_of, is_table, named, share_a_line, sides, table_var, uses, variables,
};
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, From, Seen, Typing};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::looked;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::{holds, typing, value};

verus! {

/// One query at work: what it is asked with, the rows it reads and its sections.
pub ghost struct Ctx {
    /// The environment, the query's text, the time, whether it is a search and the vendor's
    /// answers. The other parts of it are not read.
    pub base: Asked,
    /// The rows it reads.
    pub data: Data,
    /// The rule, search or stage.
    pub query: Query,
}

/// The row of its source that a variable has, and the copy of it.
pub ghost struct Bound {
    /// Its place in the source.
    pub row: nat,
    /// The element it has of each repeated field.
    pub copy: Copy,
}

/// The row of each variable that has one.
pub type Picks = Map<Text, Bound>;

/// What the placeholders hold.
pub ghost struct Held {
    /// Their values.
    pub values: Map<Text, Value>,
    /// Their types.
    pub typed: Map<Text, Typing>,
    /// The lines that assigned them, by their place in `events`.
    pub by: Set<int>,
}

/// Nothing held yet.
pub open spec fn none_held() -> Held {
    Held { values: Map::empty(), typed: Map::empty(), by: Set::empty() }
}

/// Rows that meet the `events` section together.
pub ghost struct Member {
    /// The row of each variable.
    pub picks: Picks,
    /// The value that each call of `group` has here.
    pub groups: Copy,
    /// What the placeholders hold.
    pub held: Held,
}

/// Where the rows of a variable come from.
pub open spec fn source_of(ctx: Ctx, var: Text) -> From {
    from_of(ctx.query, ctx.data.stages.dom(), var)
}

/// The rows of the source of a variable.
pub open spec fn rows_of(ctx: Ctx, var: Text) -> Seq<Source> {
    match source_of(ctx, var) {
        From::Events => ctx.data.events,
        From::Graph => ctx.data.graph,
        From::Detections => ctx.data.detections,
        From::Table(name) => (ctx.data.tables)(name),
        From::Stage(name) => if ctx.data.stages.contains_key(name) {
            ctx.data.stages[name]
        } else {
            Seq::empty()
        },
    }
}

/// What a variable is in some picks: its event and copy, or none.
pub open spec fn seen(ctx: Ctx, var: Text, picks: Picks) -> Seen {
    let rows = rows_of(ctx, var);
    if picks.contains_key(var) && picks[var].row < rows.len() {
        Seen {
            from: source_of(ctx, var),
            event: rows[picks[var].row as int].record,
            there: true,
            copy: picks[var].copy,
        }
    } else {
        Seen { from: source_of(ctx, var), event: Seq::empty(), there: false, copy: Map::empty() }
    }
}

/// The event of each of some variables.
pub open spec fn events_of(ctx: Ctx, vars: Seq<Text>, picks: Picks) -> Map<Text, Seen>
    decreases vars.len(),
{
    if vars.len() == 0 {
        Map::empty()
    } else {
        events_of(ctx, vars.drop_last(), picks).insert(vars.last(), seen(ctx, vars.last(), picks))
    }
}

/// With the value of each call of `group`, which the meaning of a call reads in the copy of the
/// variable `""`: a search's own where it has fields without a variable, else one that is not
/// there.
pub open spec fn with_groups(of: Map<Text, Seen>, groups: Copy) -> Map<Text, Seen> {
    if groups == Map::<Seq<Text>, nat>::empty() {
        of
    } else if of.contains_key(Seq::empty()) {
        of.insert(
            Seq::empty(),
            Seen { copy: of[Seq::empty()].copy.union_prefer_right(groups), ..of[Seq::empty()] },
        )
    } else {
        of.insert(
            Seq::empty(),
            Seen { from: From::Events, event: Seq::empty(), there: false, copy: groups },
        )
    }
}

/// What a line of `events`, the value a placeholder is assigned and an aggregate's argument
/// are asked of, on one joined row: the event and copy of each variable, the values of `group`
/// and of the placeholders, and no group.
pub open spec fn asked_at(ctx: Ctx, picks: Picks, groups: Copy, held: Held) -> Asked {
    Asked {
        of: with_groups(events_of(ctx, variables(ctx.query), picks), groups),
        held: held.values,
        typed: held.typed,
        counts: Map::empty(),
        totals: Map::<ByteSpan, Value>::empty(),
        grouped: false,
        fields: Map::empty(),
        bounds: None,
        ..ctx.base
    }
}

/// What is asked of a member.
pub open spec fn asked_of(ctx: Ctx, m: Member) -> Asked {
    asked_at(ctx, m.picks, m.groups, m.held)
}

/// Whether every variable that is read has an event.
pub open spec fn present(picks: Picks, read: Seq<Use>) -> bool {
    forall|i: int| 0 <= i < read.len() ==> picks.contains_key((#[trigger] read[i]).var)
}

/// Whether every placeholder that is named has a value.
pub open spec fn known(held: Held, names: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < names.len() ==> held.values.contains_key(#[trigger] names[i])
}

/// Whether what a placeholder is assigned can be computed: "You must assign every placeholder to
/// an expression that contains an event field" (expressions). Here a placeholder may also be
/// assigned from another one; the expressions page refuses a function of a placeholder that a
/// function assigned (`$ph2 = strings.concat($ph1, "bar")`), so this is wider than the vendor
/// only on queries that the vendor does not take.
pub open spec fn ready(picks: Picks, held: Held, other: Part) -> bool {
    let read = uses(other, false);
    let names = named(other);
    present(picks, read) && known(held, names) && (read.len() > 0 || names.len() > 0)
}

/// With a placeholder assigned by the line at `line`.
pub open spec fn assigned(held: Held, x: Text, v: Value, of: Typing, line: int) -> Held {
    Held {
        values: held.values.insert(x, v),
        typed: held.typed.insert(x, of),
        by: held.by.insert(line),
    }
}

/// What the line at `line` makes of what the placeholders hold, by the first of its ways that
/// assigns one that holds nothing yet.
pub open spec fn bind_ways(
    ctx: Ctx,
    picks: Picks,
    groups: Copy,
    held: Held,
    line: int,
    ways: Seq<(Text, Part)>,
) -> Held
    decreases ways.len(),
{
    if ways.len() == 0 {
        held
    } else {
        let (x, other) = ways[0];
        if !held.values.contains_key(x) && !held.by.contains(line) && ready(picks, held, other) {
            let q = asked_at(ctx, picks, groups, held);
            assigned(held, x, value(q, other, 0), typing(q, other), line)
        } else {
            bind_ways(ctx, picks, groups, held, line, ways.skip(1))
        }
    }
}

/// The assignments of the lines below `n`, in their order, after what `before` holds.
pub open spec fn bind_lines(ctx: Ctx, picks: Picks, groups: Copy, before: Held, n: nat) -> Held
    decreases n,
{
    if n == 0 || n > ctx.query.events@.len() {
        before
    } else {
        let done = bind_lines(ctx, picks, groups, before, (n - 1) as nat);
        match ctx.query.events@[n - 1].says {
            Says::Part(part) => bind_ways(ctx, picks, groups, done, n - 1, sides(part)),
            _ => done,
        }
    }
}

/// The same so many times over the lines: a placeholder may be assigned from one that a later
/// line assigns.
pub open spec fn bind_rounds(ctx: Ctx, picks: Picks, groups: Copy, rounds: nat) -> Held
    decreases rounds,
{
    if rounds == 0 {
        none_held()
    } else {
        bind_lines(
            ctx,
            picks,
            groups,
            bind_rounds(ctx, picks, groups, (rounds - 1) as nat),
            ctx.query.events@.len(),
        )
    }
}

/// What the placeholders hold for some picks.
pub open spec fn bindings(ctx: Ctx, picks: Picks, groups: Copy) -> Held {
    bind_rounds(ctx, picks, groups, ctx.query.events@.len())
}

/// Whether every line of `events` holds. A line that assigned a placeholder holds by that; one
/// that reads a variable with no event, or a placeholder that such a variable alone assigns, asks
/// nothing.
pub open spec fn lines_hold(ctx: Ctx, m: Member) -> bool {
    forall|i: int|
        0 <= i < ctx.query.events@.len() ==> match (#[trigger] ctx.query.events@[i]).says {
            Says::Part(part) => m.held.by.contains(i) || !(present(m.picks, uses(part, false))
                && known(m.held, named(part))) || holds(asked_of(ctx, m), part, 0),
            _ => true,
        }
}

/// When an entity's interval starts or ends: `metadata.interval.start_time` and `end_time`, each a
/// time, or a message of `seconds` and `nanos` as a detection's may be.
pub open spec fn interval_end(entity: Record, end: Text) -> Option<int> {
    super::groups::instant_of(looked(Value::Map(entity), "metadata.interval."@ + end))
}

/// Whether an entity applies at a time: "a Timestamp start (inclusive) and a Timestamp end
/// (exclusive)", each of which bounds it "if specified" (the API's `Interval`).
pub open spec fn applies_at(entity: Record, at: int) -> bool {
    &&& match interval_end(entity, "start_time"@) {
        Some(start) => start <= at,
        None => true,
    }
    &&& match interval_end(entity, "end_time"@) {
        Some(end) => at < end,
        None => true,
    }
}

/// Whether an entity is held to the time of an event of its row: one that a line joins it with,
/// and every other one too where `interval_events` takes its first candidate ("held to each" in
/// the cases; the second is "held to one").
pub open spec fn held_to(ctx: Ctx, entity: Text, event: Text) -> bool {
    share_a_line(ctx.query, entity, event) || !second(ctx.base.env, "yaral:interval_events"@)
}

/// Whether every UDM event is in the interval of every entity of the row that is held to it.
pub open spec fn times_fit(ctx: Ctx, picks: Picks) -> bool {
    let vars = variables(ctx.query);
    forall|g: int, e: int|
        0 <= g < vars.len() && 0 <= e < vars.len() && picks.contains_key(#[trigger] vars[g])
            && picks.contains_key(#[trigger] vars[e]) && source_of(ctx, vars[g]) is Graph
            && source_of(ctx, vars[e]) is Events && held_to(ctx, vars[g], vars[e])
            && picks[vars[g]].row < rows_of(ctx, vars[g]).len() && picks[vars[e]].row < rows_of(
            ctx,
            vars[e],
        ).len() ==> match rows_of(ctx, vars[e])[picks[vars[e]].row as int].time {
            Some(at) => applies_at(rows_of(ctx, vars[g])[picks[vars[g]].row as int].record, at),
            None => true,
        }
}

/// The data table that a part reads a column of.
pub open spec fn table_read(part: Part) -> Option<Text> {
    let read = uses(part, false).filter(|u: Use| is_table(u.var));
    if read.len() > 0 {
        Some(read[0].var.skip(1))
    } else {
        None
    }
}

/// Whether a copy of a row of the graph meets the condition of a `graph_exclude` on some row of a
/// data table.
pub open spec fn meets_a_row(
    ctx: Ctx,
    var: Text,
    row: Record,
    copy: Copy,
    table: Text,
    part: Part,
) -> bool {
    let rows = (ctx.data.tables)(table);
    exists|t: int|
        0 <= t < rows.len() && holds(
            Asked {
                of:
                    map![
                    var => Seen { from: From::Graph, event: row, there: true, copy },
                    table_var(table) => Seen {
                        from: From::Table(table),
                        event: (#[trigger] rows[t]).record,
                        there: true,
                        copy: Map::empty(),
                    },
                ],
                ..asked_at(ctx, Map::empty(), Map::empty(), none_held())
            },
            part,
            0,
        )
}

/// Whether a `graph_exclude` with this condition removes a copy of a row of the graph: "rows in
/// the entity graph that match the join condition are removed" (data tables).
///
/// The page's examples have one IP to each entity. Whether an entity with several loses all of
/// itself where one of them meets the condition, or only the copies that do, no page says (open
/// `exclude_copies`: the whole entity, or the copies). A copy that has no element of a field of
/// the condition, as the query does not read that field, stands for each of its elements: it is
/// removed only where they all meet the condition.
pub open spec fn excluded_by(ctx: Ctx, var: Text, row: Record, copy: Copy, part: Part) -> bool {
    match table_read(part) {
        Some(table) => {
            let read = unnested_of(uses(part, false), var);
            if second(ctx.base.env, "yaral:exclude_copies"@) {
                let within = copies_from(From::Graph, row, read, copy);
                forall|c: int|
                    0 <= c < within.len() ==> meets_a_row(
                        ctx,
                        var,
                        row,
                        #[trigger] within[c],
                        table,
                        part,
                    )
            } else {
                let all = copies_of(From::Graph, row, read);
                exists|c: int|
                    0 <= c < all.len() && meets_a_row(ctx, var, row, #[trigger] all[c], table, part)
            }
        },
        None => false,
    }
}

/// Whether `setup` removes a copy of a row of the source of a variable.
pub open spec fn excluded(ctx: Ctx, var: Text, row: Record, copy: Copy) -> bool {
    exists|i: int|
        0 <= i < ctx.query.setup@.len() && match (#[trigger] ctx.query.setup@[i]).does {
            Does::Exclude(Some(part)) => ctx.query.setup@[i].variable matches Some(v) && v@ == var
                && excluded_by(ctx, var, row, copy, part),
            _ => false,
        }
}

/// Every row and copy that a variable may be, among the rows that `keep` keeps.
pub open spec fn options(ctx: Ctx, var: Text, keep: spec_fn(Text, Source) -> bool) -> Seq<Bound> {
    let rows = rows_of(ctx, var);
    Seq::new(
        rows.len(),
        |i: int|
            if keep(var, rows[i]) {
                copies_of(source_of(ctx, var), rows[i].record, unnested(ctx.query, var)).filter(
                    |c: Copy| !excluded(ctx, var, rows[i].record, c),
                ).map_values(|c: Copy| Bound { row: i as nat, copy: c })
            } else {
                Seq::empty()
            },
    ).flatten()
}

/// Every way to give each variable one of its options, or none where it may lack one.
pub open spec fn picks_of(vars: Seq<Text>, of: spec_fn(Text) -> Seq<Bound>, lack: Set<Text>) -> Seq<
    Picks,
>
    decreases vars.len(),
{
    if vars.len() == 0 {
        seq![Map::empty()]
    } else {
        let var = vars.last();
        picks_of(vars.drop_last(), of, lack).map_values(
            |p: Picks|
                of(var).map_values(|b: Bound| p.insert(var, b)) + if lack.contains(var) {
                    seq![p]
                } else {
                    Seq::empty()
                },
        ).flatten()
    }
}

/// Whether two variables of some picks have one event: one row of the events, or of the
/// detections. What the pages count are combinations of events (`same_event`), so two variables of
/// the entity graph may have one entity.
pub open spec fn one_event(ctx: Ctx, picks: Picks, a: Text, b: Text) -> bool {
    &&& a != b
    &&& picks.contains_key(a)
    &&& picks.contains_key(b)
    &&& picks[a].row == picks[b].row
    &&& source_of(ctx, a) == source_of(ctx, b)
    &&& (source_of(ctx, a) is Events || source_of(ctx, a) is Detections)
}

/// Whether some picks may stand: where `same_event` takes its second candidate, no event is the
/// event of two variables; the first lets it be.
pub open spec fn apart(ctx: Ctx, picks: Picks) -> bool {
    second(ctx.base.env, "yaral:same_event"@) ==> forall|a: Text, b: Text|
        !(#[trigger] one_event(ctx, picks, a, b))
}

/// Those of some picks, with the values of `group` and what the placeholders hold, that meet
/// the section. The zero-value filter of `match` is one of its predicates.
pub open spec fn meeting(ctx: Ctx, all: Seq<Picks>) -> Seq<Member> {
    all.map_values(
        |p: Picks|
            group_copies(
                asked_at(ctx, p, Map::empty(), none_held()),
                groups_read(ctx.query),
                Map::empty(),
            ).map_values(
                |g: Copy| Member { picks: p, groups: g, held: bindings(ctx, p, g) },
            ).filter(
                |m: Member|
                    m.picks != Map::<Text, Bound>::empty() && apart(ctx, m.picks) && lines_hold(
                        ctx,
                        m,
                    ) && times_fit(ctx, m.picks) && passes_zero(ctx, m.held),
            ),
    ).flatten()
}

/// Whether one has all that the other has and one variable more.
pub open spec fn extends(big: Member, small: Member) -> bool {
    exists|v: Text|
        !small.picks.contains_key(v) && #[trigger] big.picks.contains_key(v) && big.picks.remove(v)
            == small.picks
}

/// Those that no other extends: a variable has no event only where none joins.
pub open spec fn unextended(all: Seq<Member>) -> Seq<Member> {
    all.filter(|m: Member| !exists|i: int| 0 <= i < all.len() && extends(#[trigger] all[i], m))
}

/// The rows that meet the `events` section together, among those that `keep` keeps.
pub open spec fn joined(ctx: Ctx, keep: spec_fn(Text, Source) -> bool) -> Seq<Member> {
    unextended(
        meeting(
            ctx,
            picks_of(variables(ctx.query), |v: Text| options(ctx, v, keep), may_lack(ctx.query)),
        ),
    )
}

} // verus!
