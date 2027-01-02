//! What a hunt gives, apart from its lowering: the page of PowerQuery
//! (<https://app.scalyr.com/help/power-queries>) and the answers of the profile
//! (`data/catalogs/s1ql/mir/powerquery.toml`) as definitions.
//!
//! A table is a [`Flow`]: its rows, what each stands by in the order of the table, and
//! what is known of it. A command is a relation between the table before it and the one
//! after it ([`command`]): where SentinelOne picks among ties, each pick is allowed.
//! [`pipeline`] is a whole query, from where its rows come to what its commands leave; a
//! subquery and a query of a `join` or a `union` are ones too.
//!
//! The commands are said in three files, by authors who have not read the lowering:
//! - [`rows`]: `filter`, `columns`, `let`, `sort`, `limit`, `parse`, and what an expression
//!   reads of the whole table;
//! - [`groups`]: `group`, `top` and each aggregate;
//! - [`combine`]: `join`, `union`, `lookup`, `dataset`, and what a subquery found.
//!
//! # Names
//!
//! A name that begins with one `$` is not the query's. Of a table that a command makes only
//! the columns that a query can name are said ([`seen`]): [`alike`] is "the same row" here.
//! Within a command, `hunt` has columns of its own: `$table0` for what an expression reads
//! of the table, `$agg0` for an aggregate inside an assignment.
//!
//! # Boxes
//!
//! What no page says is a box: the table after it is what the engine answers when it is asked
//! the text of the command over the table before it ([`boxed`]), and not any other. Whether a
//! command is one is for the query to decide ([`is_box`]), never for the table that comes after.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::{Branch, Does, Hunt, Stage, Start, Unread, Within};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply, Run, Table as Tuples, Tuple, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{columns_of, present_rows, time_or_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::source;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, column, key, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clock, Dir, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, source_at};
#[cfg(verus_keep_ghost)]
use crate::told::rows::stands;

pub mod combine;
pub mod groups;
pub mod rows;

verus! {

// ---- The frame
/// What every command of a query is asked with.
pub ghost struct Hunted {
    /// What SentinelOne does where its pages do not say, its tables, and what its functions
    /// answer that a module does not compute.
    pub env: Env,
    /// The tokenizers of the module, which no operator reads.
    pub own: Map<Text, Text>,
    /// The text of the query.
    pub query: Text,
    /// The run: its time range, and the events that it selects.
    pub run: Run,
    /// "nolimit raises these", the limits, of each query inside too.
    pub nolimit: bool,
}

/// A row, and what it stands by in the order of the table: a value for each key.
pub ghost struct Row {
    /// Its columns.
    pub cols: Record,
    /// The values that it is ordered by.
    pub rank: Seq<Value>,
}

/// A table. The place of a row in `rows` says nothing: an order is [`in_turn`].
pub ghost struct Flow {
    /// The rows, each as often as the table has it.
    pub rows: Seq<Row>,
    /// How each value of a rank is ordered; none where the table has no order.
    pub ways: Seq<(Dir, Place)>,
    /// A `sort` or a `top` set that order: what `first` and `last` ask for.
    pub sorted: bool,
    /// The rows are still the events: what `oldest` and `newest` ask for. A `group`, `sort`,
    /// `limit` or any command that makes a new table ends it.
    pub events: bool,
    /// `timestamp` is still the event's own time, which the table has as `$time`.
    pub clock: bool,
}

/// What an expression of the query is asked of on a row, where the subqueries of its command
/// found these.
pub open spec fn on(s: Hunted, row: Record, found: Seq<Value>) -> Asked {
    Asked {
        env: s.env,
        own: s.own,
        language: "powerquery"@,
        query: s.query,
        row,
        run: s.run,
        elements: Map::empty(),
        found,
    }
}

/// Whether what the profile leaves open is the second of its two candidates.
pub open spec fn second(s: Hunted, name: Text) -> bool {
    (s.env.opened)("powerquery:"@ + name).nth == 1
}

// ---- Names
/// Whether a query can name a column: it is not the module's own. The event's time is, by
/// `timestamp`.
pub open spec fn seen(name: Text) -> bool {
    !own(name) || name == "$time"@
}

/// What a row has under a name, which may be of a part of a column (`a.b`).
pub open spec fn cell(row: Record, name: Text) -> Value {
    column(Value::Map(row), name)
}

/// Whether two rows are the same to a query: each column that it can name holds the same in both.
/// One that is `missing` is one that is not there.
pub open spec fn alike(a: Record, b: Record) -> bool {
    forall|name: Text| seen(name) ==> #[trigger] value_at(a, name) == value_at(b, name)
}

/// Where a query of this table finds what it calls by this name.
pub open spec fn place_of(f: Flow, name: Text) -> Text {
    if name == "timestamp"@ && f.clock {
        "$time"@
    } else {
        name
    }
}

// ---- An order
/// Whether these are the rows of a table in its order, as their numbers. Rows that tie come in
/// any order.
pub open spec fn in_turn(f: Flow, turn: Seq<int>) -> bool {
    &&& is_order(turn, f.rows.len())
    &&& forall|i: int, j: int|
        0 <= i < j < turn.len() ==> !(#[trigger] stands(
            f.ways,
            keys_of(f.rows[turn[i]].rank),
            keys_of(f.rows[turn[j]].rank),
            f.ways.len(),
        ) is After)
}

/// What the values of a rank are compared as.
pub open spec fn keys_of(rank: Seq<Value>) -> Seq<Key> {
    rank.map_values(|v: Value| key(v))
}

/// "limit reads the rows in the order of the table": its first `n`.
pub open spec fn first_rows(f: Flow, n: nat, after: Flow) -> bool {
    exists|turn: Seq<int>| #[trigger]
        in_turn(f, turn) && after == (Flow { rows: after.rows, ..f }) && same_rows(
            after.rows,
            taken(f.rows, turn, n),
        )
}

/// Whether two tables have the same rows at the same places.
pub open spec fn same_rows(a: Seq<Row>, b: Seq<Row>) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int|
        0 <= i < a.len() ==> alike((#[trigger] a[i]).cols, b[i].cols) && a[i].rank == b[i].rank
}

/// The rows with the first `n` of these numbers, all where there are fewer.
pub open spec fn taken(rows: Seq<Row>, turn: Seq<int>, n: nat) -> Seq<Row> {
    Seq::new(
        if n < turn.len() {
            n
        } else {
            turn.len()
        },
        |i: int| rows[turn[i]],
    )
}

// ---- Tables
/// The table of the events that a run selects: those of its time range. It has no order.
pub open spec fn of_events(s: Hunted) -> Flow {
    Flow {
        rows: source(
            s.run.events,
            seq!["events"@],
            Clock::Time,
            time_or_missing(s.run.start),
            time_or_missing(s.run.end),
            s.run.edges,
        ).map_values(|t: Tuple| Row { cols: t.row, rank: Seq::empty() }),
        ways: Seq::empty(),
        sorted: false,
        events: true,
        clock: true,
    }
}

/// Whether a table is a new one: its rows are not the events, it has no order, and its columns
/// are those that the command made.
pub open spec fn is_new(f: Flow) -> bool {
    &&& f.ways.len() == 0
    &&& forall|i: int| 0 <= i < f.rows.len() ==> (#[trigger] f.rows[i]).rank.len() == 0
    &&& !f.sorted
    &&& !f.events
    &&& !f.clock
}

/// Whether the rows of a module's table are those of this one.
pub open spec fn holds_table(rows: Tuples, of: Flow) -> bool {
    &&& rows.len() == of.rows.len()
    &&& forall|i: int| 0 <= i < rows.len() ==> (#[trigger] rows[i]).row == of.rows[i].cols
}

/// Whether the engine is asked the text at this place of the query, over these tables.
pub open spec fn asks(s: Hunted, at: ByteSpan, over: Seq<Flow>, a: Ask) -> bool {
    &&& a.args == seq![Value::Str(source_at(s.query, at))]
    &&& a.inputs.len() == over.len()
    &&& forall|i: int| 0 <= i < over.len() ==> holds_table(#[trigger] a.inputs[i], over[i])
}

/// A box: the rows that the engine answers when it is asked the text at this place over these
/// tables, in no order that is known.
pub open spec fn boxed(s: Hunted, at: ByteSpan, over: Seq<Flow>, after: Flow) -> bool {
    &&& is_new(after)
    &&& exists|a: Ask| #[trigger]
        asks(s, at, over, a) && ((s.env.boxes)(a) matches Reply::Gives(v) && after.rows
            == present_rows(v).map_values(
            |r: Value| Row { cols: columns_of(r), rank: Seq::empty() },
        ))
}

/// The tables that the box of a source is asked over: the events, but for a `datasource`, which
/// reads none.
pub open spec fn read_by(s: Hunted, of: Unread) -> Seq<Flow> {
    if of.name@ == "datasource"@ {
        Seq::empty()
    } else {
        seq![of_events(s)]
    }
}

/// Whether a command is a box after this table, which the query alone decides: what is known
/// of the table follows from its commands.
pub open spec fn is_box(of: Stage, before: Flow) -> bool {
    match of.does {
        // "savelookup": it gives a row of its own, and SentinelOne keeps to itself which.
        Does::Save(_) | Does::Unread(_) => true,
        Does::Filter(_) | Does::Sort(_) | Does::Limit(_) | Does::Unlimited => false,
        Does::Columns(sets) => rows::columns_is_box(sets@),
        Does::Let(sets, _) => rows::let_is_box(sets@),
        Does::Parse(_, pieces) => rows::parse_is_box(pieces@),
        Does::Group(group) => groups::group_is_box(group),
        Does::Top(top) => groups::top_is_box(top),
        Does::Lookup(lookup) => combine::lookup_is_box(lookup),
    }
}

// ---- Subqueries
// `pipeline`, `run`, `command` and what runs the queries inside call one another, so a
// quantifier in one of them may not be triggered by a call of another: these are its triggers.
/// True of every table.
pub open spec fn a_table(f: Flow) -> bool {
    true
}

/// True of every number of tables.
pub open spec fn some_tables(fs: Seq<Flow>) -> bool {
    true
}

/// True of all that subqueries may find.
pub open spec fn some_values(found: Seq<Value>) -> bool {
    true
}

/// Whether a list of tables goes through `n` commands: one before each, one after the last.
pub open spec fn through(flows: Seq<Flow>, n: nat) -> bool {
    flows.len() == n + 1
}

/// Whether the subqueries of a command may have found these values.
pub open spec fn all_found(s: Hunted, of: Seq<Within>, found: Seq<Value>) -> bool
    decreases of, 2nat,
{
    &&& found.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> one_found(s, #[trigger] of[i], found[i])
}

/// The same of one: what its query gives, all of it ("but not a subquery of in": the 1,000
/// rows are not a subquery's), and of that the values of its column.
pub open spec fn one_found(s: Hunted, of: Within, found: Value) -> bool
    decreases of, 1nat,
{
    exists|sub: Flow| #[trigger]
        a_table(sub) && pipeline(s, of.hunt, true, sub) && combine::values_found(
            s,
            of.column@,
            of.counted,
            sub,
            found,
        )
}

/// Whether the queries of a `join` or a `union` may give these tables.
pub open spec fn all_given(s: Hunted, of: Seq<Branch>, subs: Seq<Flow>) -> bool
    decreases of, 2nat,
{
    &&& subs.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> pipeline(s, (#[trigger] of[i]).hunt, false, subs[i])
}

// ---- A query
/// Where the rows of a query come from.
pub open spec fn start(s: Hunted, of: Start, after: Flow) -> bool
    decreases of, 3nat,
{
    match of {
        Start::Events(None, _) => after == of_events(s),
        Start::Events(Some(part), within) => exists|found: Seq<Value>| #[trigger]
            some_values(found) && all_found(s, within@, found) && after == rows::filtered(
                s,
                part,
                found,
                true,
                of_events(s),
            ),
        Start::Table(name, at, columns) => combine::dataset(s, name@, at, columns@, after),
        Start::Join(join) => if combine::join_is_box(join) {
            boxed(s, join.at, seq![of_events(s)], after)
        } else {
            exists|subs: Seq<Flow>| #[trigger]
                some_tables(subs) && all_given(s, join.queries@, subs) && combine::joined(
                    s,
                    join,
                    subs,
                    after,
                )
        },
        Start::Union(at, queries) => if queries@.len() == 0 {
            boxed(s, at, seq![of_events(s)], after)
        } else {
            exists|subs: Seq<Flow>| #[trigger]
                some_tables(subs) && all_given(s, queries@, subs) && combine::united(
                    s,
                    queries@,
                    subs,
                    after,
                )
        },
        Start::Unread(what, at) => boxed(s, at, read_by(s, what), after),
    }
}

/// What a command gives: whether `after` may come after it where the table before it is
/// `before`.
pub open spec fn command(s: Hunted, of: Stage, before: Flow, after: Flow) -> bool
    decreases of, 3nat,
{
    if is_box(of, before) {
        boxed(s, of.at, seq![before], after)
    } else {
        exists|found: Seq<Value>, wide: Flow| #[trigger]
            some_values(found) && #[trigger] a_table(wide) && all_found(s, of.within@, found)
                && rows::widened(s, of.windows@, found, before, wide) && does(
                s,
                of.does,
                found,
                wide,
                after,
            )
    }
}

/// The same once the subqueries have found their values, and each row of `wide` has beside it
/// what its expressions read of the whole table.
pub open spec fn does(s: Hunted, of: Does, found: Seq<Value>, wide: Flow, after: Flow) -> bool {
    match of {
        Does::Filter(part) => after == rows::filtered(s, part, found, true, wide),
        Does::Columns(sets) => rows::columns(s, sets@, found, wide, after),
        Does::Let(sets, expand) => rows::assigned(s, sets@, expand@, found, wide, after),
        Does::Group(group) => groups::grouped(s, group, found, wide, after),
        Does::Top(top) => groups::topped(s, top, found, wide, after),
        Does::Sort(keys) => rows::sorted(s, keys@, found, wide, after),
        Does::Limit(number) => rows::limited(s, number, wide, after),
        // "left out: it only raises the limits".
        Does::Unlimited => after == wide,
        Does::Parse(text, pieces) => rows::parsed(s, text, pieces@, found, wide, after),
        Does::Lookup(lookup) => combine::looked_up(s, lookup, found, wide, after),
        // Each is a box ([`is_box`]).
        Does::Save(_) | Does::Unread(_) => false,
    }
}

/// Whether tables follow one another through the first commands of a query.
pub open spec fn chained(s: Hunted, of: Hunt, flows: Seq<Flow>) -> bool
    decreases of, 1nat,
{
    &&& 0 < flows.len() <= of.stages@.len() + 1
    &&& start(s, of.start, flows[0])
    &&& forall|i: int|
        0 <= i < flows.len() - 1 ==> command(s, #[trigger] of.stages@[i], flows[i], flows[i + 1])
}

/// Whether the first `n` commands of a query may give `after`.
pub open spec fn run(s: Hunted, of: Hunt, n: nat, after: Flow) -> bool
    decreases of, 2nat,
{
    exists|flows: Seq<Flow>| #[trigger]
        through(flows, n) && chained(s, of, flows) && flows.last() == after
}

/// Whether a query says itself how many rows it gives: it has a `limit`, a `group` or a `top`,
/// also one that is not said ("A query with no limit and no group clause gives its first 1,000
/// rows").
pub open spec fn says_how_many(of: Hunt) -> bool {
    exists|i: int| 0 <= i < of.stages@.len() && limits(#[trigger] of.stages@[i])
}

/// Whether a command is one of those.
pub open spec fn limits(of: Stage) -> bool {
    match of.does {
        Does::Limit(_) | Does::Group(_) | Does::Top(_) => true,
        Does::Unread(Unread { name, .. }) => name@ == "limit"@ || name@ == "group"@ || name@
            == "top"@,
        _ => false,
    }
}

/// Whether a command may give more rows than it takes: an `expand` gives one for each element.
pub open spec fn spreads(of: Stage) -> bool {
    of.does matches Does::Let(_, expand) && expand@.len() > 0
}

/// Whether an `expand` comes after a command that says how many rows there are.
pub open spec fn spreads_late(of: Hunt) -> bool {
    exists|i: int, j: int|
        0 <= i < j < of.stages@.len() && limits(#[trigger] of.stages@[i]) && spreads(
            #[trigger] of.stages@[j],
        )
}

/// The most rows that a query gives: the first 1,000 where it does not say how many, and never
/// more than 100,000 ("PowerQuery results are limited to 100,000 rows"). Each `limit`, `group` and
/// `top` keeps to that itself, so that it is asked only of an `expand` after one.
pub open spec fn most_rows(of: Hunt) -> Option<nat> {
    if !says_how_many(of) {
        Some(1_000)
    } else if spreads_late(of) {
        Some(100_000)
    } else {
        None
    }
}

/// Whether a query is inside of so many that none of it is said.
pub open spec fn is_nested(of: Hunt) -> bool {
    of.start matches Start::Unread(Unread { name, .. }, _) && name@ == "nesting"@
}

/// Whether a whole query may give `after`. `whole` is a subquery of `in`, which [`most_rows`]
/// does not hold for, nor does it after `nolimit`.
pub open spec fn pipeline(s: Hunted, of: Hunt, whole: bool, after: Flow) -> bool
    decreases of, 3nat,
{
    if is_nested(of) {
        boxed(s, of.at, Seq::empty(), after)
    } else if whole || s.nolimit || most_rows(of) is None {
        run(s, of, of.stages@.len(), after)
    } else {
        exists|all: Flow| #[trigger]
            a_table(all) && run(s, of, of.stages@.len(), all) && first_rows(
                all,
                most_rows(of)->0,
                after,
            )
    }
}

/// One command more.
pub proof fn lemma_one_more(s: Hunted, of: Hunt, n: nat, mid: Flow, after: Flow)
    requires
        n < of.stages@.len(),
        run(s, of, n, mid),
        command(s, of.stages@[n as int], mid, after),
    ensures
        run(s, of, n + 1, after),
{
    let flows = choose|flows: Seq<Flow>| #[trigger]
        through(flows, n) && chained(s, of, flows) && flows.last() == mid;
    let more = flows.push(after);
    assert forall|i: int| 0 <= i < more.len() - 1 implies command(
        s,
        #[trigger] of.stages@[i],
        more[i],
        more[i + 1],
    ) by {
        if i < n {
            assert(more[i] == flows[i] && more[i + 1] == flows[i + 1]);
        } else {
            assert(more[i] == mid && more[i + 1] == after);
        }
    }
    assert(through(more, n + 1) && chained(s, of, more) && more.last() == after);
}

/// No command yet.
pub proof fn lemma_none_yet(s: Hunted, of: Hunt, after: Flow)
    requires
        start(s, of.start, after),
    ensures
        run(s, of, 0, after),
{
    let flows = seq![after];
    assert(through(flows, 0) && chained(s, of, flows) && flows.last() == after);
}

} // verus!
