//! Which events meet the `events` section together: one row of its source and one copy of it for
//! each variable, the value of each placeholder, and every line.
//!
//! - "All filters on a data table are applied first, and then the filtered rows from the data table
//!   are joined" (data tables): a table is one variable, so one row meets every line.
//! - "A UDM event will be correlated with an entity context record only when the timestamp of the
//!   UDM event falls within the time interval of the entity context record" (context-aware
//!   analytics).
//! - "`graph_exclude`: Remove the rows in the entity graph that match the join condition"
//!   (data tables).
//! - A variable that the condition lets have no event is joined from the side of the others
//!   ([`joined`]): "Unbounded conditions allow the associated event variable to not exist"
//!   (condition syntax).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::different;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Does, Kind, Part, Query, Says};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conditions::may_lack;
#[cfg(verus_keep_ghost)]
use super::copies::{Copy, copies_of, unnested, unnested_of};
#[cfg(verus_keep_ghost)]
use super::data::{Data, Source, time_in, typing_at, whole};
#[cfg(verus_keep_ghost)]
use super::given::{holds, value};
#[cfg(verus_keep_ghost)]
use super::groups::passes_zero;
#[cfg(verus_keep_ghost)]
use super::reads::{
    Use, behind_root, from_of, is_table, named, names_of, root_of, sides, table_var, uses,
    variables,
};
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, From, Seen, Typing, root_message};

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

/// Rows that meet the `events` section together.
pub ghost struct Member {
    /// The row of each variable.
    pub picks: Picks,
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

/// What a part of the `events` section is asked of.
pub open spec fn asked_at(ctx: Ctx, picks: Picks, held: Held) -> Asked {
    Asked {
        of: events_of(ctx, variables(ctx.query), picks),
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

/// Whether every variable that is read has an event.
pub open spec fn present(picks: Picks, read: Seq<Use>) -> bool {
    forall|i: int| 0 <= i < read.len() ==> picks.contains_key((#[trigger] read[i]).var)
}

/// Whether every placeholder that is named has a value.
pub open spec fn known(held: Held, names: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < names.len() ==> held.values.contains_key(#[trigger] names[i])
}

/// Whether what a placeholder is assigned can be computed: "You must assign every placeholder to
/// an expression that contains an event field", through other placeholders too (expressions).
pub open spec fn ready(picks: Picks, held: Held, other: Part) -> bool {
    let read = uses(other, false);
    let names = named(other);
    present(picks, read) && known(held, names) && (read.len() > 0 || names.len() > 0)
}

/// The type of what a placeholder is assigned, where it is a field of the schema.
pub open spec fn typing_of(ctx: Ctx, other: Part) -> Typing {
    match other.is {
        Kind::Field(path) => if source_of(ctx, path.of@) is Stage {
            Typing::Unknown
        } else {
            typing_at(
                root_message(root_of(path.steps@)),
                names_of(behind_root(path.steps@)),
            )
        },
        _ => Typing::Unknown,
    }
}

/// The values that `group` of some fields has: "the function gathers all the IP addresses found
/// in the fields" (functions, "group"). Whether a value in two of them is there twice is open
/// (`group_twice`). With none, the one value is the empty text.
pub open spec fn group_values(ctx: Ctx, picks: Picks, args: Seq<Option<Part>>) -> Seq<Value> {
    let found = Seq::new(
        args.len(),
        |i: int|
            match args[i] {
                Some(arg) => match arg.is {
                    Kind::Field(path) => {
                        let at = seen(ctx, path.of@, picks);
                        match whole(at.event, names_of(behind_root(path.steps@))) {
                            Some(v) => listed(v),
                            None => Seq::empty(),
                        }
                    },
                    _ => Seq::empty(),
                },
                None => Seq::empty(),
            },
    ).flatten();
    let kept = if second(ctx.base.env, "yaral:group_twice"@) {
        found
    } else {
        different(found)
    };
    if kept.len() == 0 {
        seq![Value::Str(Seq::empty())]
    } else {
        kept
    }
}

/// With a placeholder assigned by the line at `line`.
pub open spec fn assigned(held: Held, x: Text, v: Value, of: Typing, line: int) -> Held {
    Held { values: held.values.insert(x, v), typed: held.typed.insert(x, of), by: held.by.insert(line) }
}

/// What the line at `line` makes of what the placeholders hold, by the first of its ways that
/// assigns one that holds nothing yet. A `group` gives a choice for each of its values.
pub open spec fn bind_ways(
    ctx: Ctx,
    picks: Picks,
    held: Held,
    line: int,
    ways: Seq<(Text, Part)>,
) -> Seq<Held>
    decreases ways.len(),
{
    if ways.len() == 0 {
        seq![held]
    } else {
        let (x, other) = ways[0];
        if !held.values.contains_key(x) && !held.by.contains(line) && ready(picks, held, other) {
            match other.is {
                Kind::Call(call) if call.name@ == "group"@ => group_values(
                    ctx,
                    picks,
                    call.args@.map_values(|a: opentide_yaral::reading::Argument| a.value),
                ).map_values(|v: Value| assigned(held, x, v, Typing::Unknown, line)),
                _ => seq![
                    assigned(
                        held,
                        x,
                        value(asked_at(ctx, picks, held), other, 0),
                        typing_of(ctx, other),
                        line,
                    ),
                ],
            }
        } else {
            bind_ways(ctx, picks, held, line, ways.skip(1))
        }
    }
}

/// The assignments of the lines below `n`, in their order, after what `before` holds.
pub open spec fn bind_lines(ctx: Ctx, picks: Picks, before: Seq<Held>, n: nat) -> Seq<Held>
    decreases n,
{
    if n == 0 || n > ctx.query.events@.len() {
        before
    } else {
        let done = bind_lines(ctx, picks, before, (n - 1) as nat);
        match ctx.query.events@[n - 1].says {
            Says::Part(part) => done.map_values(
                |h: Held| bind_ways(ctx, picks, h, n - 1, sides(part)),
            ).flatten(),
            _ => done,
        }
    }
}

/// The same so many times over the lines: a placeholder may be assigned from one that a later
/// line assigns.
pub open spec fn bind_rounds(ctx: Ctx, picks: Picks, rounds: nat) -> Seq<Held>
    decreases rounds,
{
    if rounds == 0 {
        seq![Held { values: Map::empty(), typed: Map::empty(), by: Set::empty() }]
    } else {
        bind_lines(ctx, picks, bind_rounds(ctx, picks, (rounds - 1) as nat), ctx.query.events@.len())
    }
}

/// What the placeholders may hold for some picks.
pub open spec fn bindings(ctx: Ctx, picks: Picks) -> Seq<Held> {
    bind_rounds(ctx, picks, ctx.query.events@.len())
}

/// Whether every line of `events` holds. A line that assigned a placeholder holds by that; one
/// that reads a variable with no event, or a placeholder that such a variable alone assigns, asks
/// nothing.
pub open spec fn lines_hold(ctx: Ctx, picks: Picks, held: Held) -> bool {
    forall|i: int|
        0 <= i < ctx.query.events@.len() ==> match (#[trigger] ctx.query.events@[i]).says {
            Says::Part(part) => held.by.contains(i) || !(present(picks, uses(part, false)) && known(
                held,
                named(part),
            )) || holds(asked_at(ctx, picks, held), part, 0),
            _ => true,
        }
}

/// The names of the two ends of an entity's interval.
pub open spec fn interval_end(end: Text) -> Seq<Text> {
    seq!["metadata"@, "interval"@, end]
}

/// Whether an entity applies at a time. Whether its ends are in it is open (`interval_edges`); an
/// end that is not there bounds nothing.
pub open spec fn applies_at(env: Env, entity: Record, at: int) -> bool {
    let open = second(env, "yaral:interval_edges"@);
    &&& match whole(entity, interval_end("start_time"@)) {
        Some(v) => time_in(v) matches Some(start) ==> start < at || (!open && start == at),
        None => true,
    }
    &&& match whole(entity, interval_end("end_time"@)) {
        Some(v) => time_in(v) matches Some(end) ==> at < end || (!open && at == end),
        None => true,
    }
}

/// Whether every event is in the interval of every entity beside it.
pub open spec fn times_fit(ctx: Ctx, picks: Picks) -> bool {
    let vars = variables(ctx.query);
    forall|g: int, e: int|
        0 <= g < vars.len() && 0 <= e < vars.len() && picks.contains_key(#[trigger] vars[g])
            && picks.contains_key(#[trigger] vars[e]) && source_of(ctx, vars[g]) is Graph && (
        source_of(ctx, vars[e]) is Events || source_of(ctx, vars[e]) is Detections) ==> match (
        rows_of(ctx, vars[e])[picks[vars[e]].row as int].time) {
            Some(at) => applies_at(
                ctx.base.env,
                rows_of(ctx, vars[g])[picks[vars[g]].row as int].record,
                at,
            ),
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

/// Whether a `graph_exclude` with this condition removes a row of the graph: some copy of it and
/// some row of the table meet the condition.
pub open spec fn excluded_by(ctx: Ctx, var: Text, row: Record, part: Part) -> bool {
    match table_read(part) {
        Some(table) => {
            let copies = copies_of(row, unnested_of(uses(part, false), var));
            let rows = (ctx.data.tables)(table);
            exists|c: int, t: int|
                0 <= c < copies.len() && 0 <= t < rows.len() && holds(
                    Asked {
                        of: map![
                            var => Seen {
                                from: From::Graph,
                                event: row,
                                there: true,
                                copy: #[trigger] copies[c],
                            },
                            table_var(table) => Seen {
                                from: From::Table(table),
                                event: (#[trigger] rows[t]).record,
                                there: true,
                                copy: Map::empty(),
                            },
                        ],
                        ..asked_at(
                            ctx,
                            Map::empty(),
                            Held { values: Map::empty(), typed: Map::empty(), by: Set::empty() },
                        )
                    },
                    part,
                    0,
                )
        },
        None => false,
    }
}

/// Whether `setup` removes a row of the source of a variable.
pub open spec fn excluded(ctx: Ctx, var: Text, row: Record) -> bool {
    exists|i: int|
        0 <= i < ctx.query.setup@.len() && match (#[trigger] ctx.query.setup@[i]).does {
            Does::Exclude(Some(part)) => ctx.query.setup@[i].variable matches Some(v) && v@ == var
                && excluded_by(ctx, var, row, part),
            _ => false,
        }
}

/// Every row and copy that a variable may be, among the rows that `keep` keeps.
pub open spec fn options(ctx: Ctx, var: Text, keep: spec_fn(Source) -> bool) -> Seq<Bound> {
    let rows = rows_of(ctx, var);
    Seq::new(
        rows.len(),
        |i: int|
            if keep(rows[i]) && !excluded(ctx, var, rows[i].record) {
                copies_of(rows[i].record, unnested(ctx.query, var)).map_values(
                    |c: Copy| Bound { row: i as nat, copy: c },
                )
            } else {
                Seq::empty()
            },
    ).flatten()
}

/// Every way to give each variable one of its options, or none where it may lack one.
pub open spec fn picks_of(
    vars: Seq<Text>,
    of: spec_fn(Text) -> Seq<Bound>,
    lack: Set<Text>,
) -> Seq<Picks>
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

/// Those of some picks, with what their placeholders may hold, that meet the section. The
/// zero-value filter of `match` is one of its predicates.
pub open spec fn meeting(ctx: Ctx, all: Seq<Picks>) -> Seq<Member> {
    all.map_values(
        |p: Picks|
            bindings(ctx, p).filter(
                |h: Held|
                    p != Map::<Text, Bound>::empty() && lines_hold(ctx, p, h) && times_fit(ctx, p)
                        && passes_zero(ctx, h),
            ).map_values(|h: Held| Member { picks: p, held: h }),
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
pub open spec fn joined(ctx: Ctx, keep: spec_fn(Source) -> bool) -> Seq<Member> {
    unextended(
        meeting(
            ctx,
            picks_of(
                variables(ctx.query),
                |v: Text| options(ctx, v, keep),
                may_lack(ctx.query),
            ),
        ),
    )
}

} // verus!
