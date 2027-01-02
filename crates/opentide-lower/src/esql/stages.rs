//! What each command and each aggregate of ES|QL gives, apart from its
//! lowering: Elastic's pages
//! (<https://www.elastic.co/docs/reference/query-languages/esql/>),
//! Elasticsearch 9.5.6's source, the measured cases of
//! `tests/cases/esql.json` and the profile (`data/catalogs/esql/mir/`), as
//! definitions over the plain tree of a query (`opentide_esql::reading`). What
//! each expression gives is [`super::meaning`]'s.
//!
//! A table is its rows in the order they come and what is known of its columns,
//! a [`Flow`]. A command is a relation between the table before it and the table
//! after it: where the engine promises no order, or picks among ties, the
//! relation allows each. A command, an aggregate or a part of one that nobody
//! here computes is asked of the engine, by a name and by what it reads.
//!
//! [`query`] is the whole query, from the events to its rows, as it is written
//! or as Elastic Security runs a rule.
//!
//! Only ghost code: a normal build has none of it.
//!
//! # What this leaves out
//!
//! Each of these is known. The end of the line says where an answer can differ.
//!
//! - The order of the columns, so which of `KEEP`'s patterns places a column
//!   (`Analyzer.java`, `keepResolver`): a row is a record.
//! - `FORK` gives every branch one and the same input table: after a `SORT` with
//!   ties or a `LIMIT` the engine may pick other rows for each branch.
//! - Two keys of a `STATS` that are one column under two names (`EVAL z = k | STATS … BY
//!   k, z`, `BY k, z = k`): the engine reads it once, so a row with a list is in one group
//!   for each value, and here in one for each pair of them.
//! - A list of a `keyword` column with a value twice: the engine stores it once, so
//!   `COUNT(k)` counts it once.
//! - A column that an `EVAL` set to a literal is not folded into an aggregate
//!   (`SubstituteSurrogateAggregations.java`): `AVG`, `SUM`, `MIN` and others
//!   of it over no rows.
//! - A sum of fractions is the exact sum rounded once, and the engine's is a
//!   compensated one: in the last bit. So is a `VARIANCE`, which the engine
//!   computes of doubles one value at a time (Welford): in the last bit, and of
//!   whole numbers past 2^53 by more (of 9007199254740993 and 9007199254740991
//!   it is 0.5, here 1.0). And a `STD_DEV`, its root.
//! - A `SUM` of a column whose type only the mapping says, where the sum of some of the
//!   rows passes a `long`: the engine gives null, and here it is the exact sum.
//! - An aggregate inside `IN`, `LIKE`, `RLIKE` or `MATCH` of a `STATS`: the
//!   engine is asked the whole of it by its text and the group's key.
//! - `CHANGE_POINT` with `BY`: the columns after `BY` are not told apart from
//!   the key, so which rows come and in which order is the engine's.
//! - A column of one name that two parts of a `FORK` or of a `FROM` with
//!   subqueries store under two names, as `@timestamp` after a `STATS` in one of
//!   them only: two columns here.
//! - Two types that [`Ty`] has one name for, as `long` and `unsigned_long`, or `text` and
//!   `keyword`, which two parts of a `FROM` with subqueries give one column: null to the
//!   engine, and here the values of both.
//! - Columns of an index that is joined or enriched which no query names: their
//!   names are the mapping's.
//! - The first `STATS` of a `TS`, `TOP` with an output column (but where it
//!   [`empties`] its `STATS`), and every command and aggregate that only the
//!   engine computes: any answer is allowed.
//! - A query the engine refuses, as a `FORK` of more than eight branches, an
//!   `IN (FROM …)` outside `WHERE`, a `LIMIT` before the first `STATS` of a
//!   `TS`, an aggregate of a constant that [`empties`] its `STATS` beside a
//!   `BY`, after `ROW`, `LIMIT` or `FORK`, or in a second `STATS` ("Does not
//!   support yet aggregations over constants"), or `DEDUP`, which 9.5.6 does not
//!   read ("mismatched input 'DEDUP'"): what is said of it here is never asked.
//! - A fault of Elasticsearch 9.5.6: a `WHERE` whose condition the engine folds
//!   to false or null, before a `STATS` without `BY`, gives every aggregate but
//!   `COUNT` null, also with an `EVAL` between them (`PropagateEmptyRelation`,
//!   `aggOutput`). Measured: `FROM t | WHERE false | STATS cd =
//!   COUNT_DISTINCT(v), p = PRESENT(v), a = ABSENT(v), c = COUNT(*), c2 =
//!   COUNT(v), s = SUM(v)` gives only `c` 0 and `c2` 0, where `WHERE id > 100`
//!   and `LIMIT 0` give `cd` 0, `p` false and `a` true, as here.
//! - A fault of the same version: `PRESENT(x) WHERE c` without a `BY` may take a row that meets
//!   `c` and has no `x` for a value, and `ABSENT` is its negation (`presentMasked` of
//!   `PresentAggregatorFunction`). Measured, where the one row with `id == 5` has no `a`: `STATS
//!   p = PRESENT(a) WHERE id == 5, n = COUNT(*)` gives `p` true, and false without the `n`, as
//!   the condition of every aggregate is then one of the rows before, and false with `BY g`. The
//!   lowering asks the engine for both, so this is what the pages say, and not what is asked
//!   (`stats_proof::field_ready`).
//! - Another: after `WHERE a IS NULL`, `STATS p = PRESENT(a)` is true, also where no row is
//!   left. With a `COUNT(*)` beside it, a `BY` or a `LIMIT` before it, it is false, as here.
//! - Where an `IN (FROM …)` stands below a function or a comparison, whether its
//!   query has a `SORT` is not looked for (`asks_ordered`): the order of a `TS`.
//! - `GROK` with `:int` or `:float` of digits that are not those of ASCII, which Java's
//!   `Integer.parseInt` reads (`٣` is 3): no number here. And the library's names that need
//!   another (`%{IP}`): the engine is asked ([`grok_pattern`]).
//! - A `TS` among the subqueries of a `FROM` that has a `STATS`: its limits are
//!   those of a query without one (`most_rows`).
//! - The columns of a rule's query that is not aggregating, which Kibana gives
//!   `METADATA _id` and a `KEEP` of it (`injectMetadataId`): the rows are the
//!   same but for those, unless a command reads every column.
//! - A `WHERE` on another name of `_ignored` before a `LIMIT` (`RENAME _ignored AS q`,
//!   `EVAL q = _ignored`), which Elasticsearch also runs on the index. Measured on 9.5.6:
//!   `q == "a"` keeps a document with the ignored fields `a` and `b`, and here the list
//!   gives null. A `WHERE` that writes `_ignored` itself is asked of the engine.
//! - A fault of Elasticsearch 9.5.6: a `STATS … BY` of `BUCKET(d, 1 month)` or
//!   `DATE_TRUNC(1 month, d)` where every `d` of the whole index falls in one
//!   bucket counts the rows that have no `d` in that bucket, and gives no null
//!   group (measured: `FROM t | STATS c = COUNT(*) BY b = BUCKET(d, 1 month)`
//!   gives 3 in 2024-01-01 and none null, where some of the 3 have no `d`;
//!   reported by the session that settled the meaning of values). With two
//!   buckets, or after a `WHERE` that changes what the index's statistics say,
//!   they are the null group, as here.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{
    Call, Command, Expr, Field, Given, Grok, Kind, Pipeline, Query, Says, Sign, Source, Stats,
    Title,
};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::{Does, Key as SortKey, Pattern, Rename, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{deviation, mean, percentile, total, variance};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Table, Tuple, behind, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{different, extreme, present, sorted};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, as_keys, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{event_row, named};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, RealFunction, arithmetic, divide, real_call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, fold, int_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, all, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, Text, Value, column, key, keys, listed, one, scaled, then, turned, two_to,
    value_at, with,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Case, Dialect, ListKey, Method, MissingKey, OfOne, Over, Quotient,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::esql::fits::everywhere;
#[cfg(verus_keep_ghost)]
use crate::esql::grok_terms::held;
#[cfg(verus_keep_ghost)]
use crate::esql::grokked::{Named, Number, Reading, grok_read};
#[cfg(verus_keep_ghost)]
use crate::esql::meaning::{
    Asked, Column, Columns, argument_ids, as_truth, as_value, call_of, called, case_value, cast_of,
    cast_type, column_name, compared, comparison, ecs_type, holds, is_casing, joined_type, kept,
    mapped, mapping_id, meet, negate_if, negated, of_row, one_column, opaque, operand_name,
    operate, order_id, row_free, row_with, single, source_at, stored, text_literal, type_of,
    uncased, unsigned_floor, upper, value, whole_type, written_unsigned,
};
#[cfg(verus_keep_ghost)]
use crate::esql::value::{Ty, doubled};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{is_grouped, keys_in};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, second};

verus! {

// The frame ----------------------------------------------------------------------
/// What every command of one run is asked with.
pub ghost struct Told {
    /// What the engine answers where nothing here does.
    pub env: Env,
    /// The tokenizers a module declares by itself.
    pub own: Map<Text, Text>,
    /// The time of the run.
    pub now: int,
    /// The text of the query.
    pub text: Text,
    /// The events the query runs on.
    pub events: Seq<opentide_semantics::env::Event>,
    /// Whether the query has no `SORT` and no `STATS` anywhere: in a branch, a
    /// subquery and the query of an `IN` too. [`query`] says it.
    pub unordered: bool,
    /// Whether the rows of this pipeline are put newest first before its first
    /// `LIMIT`: those of a `TS` in a query that is [`Told::unordered`]
    /// (`AddImplicitTimestampSort` of `Analyzer.java`). [`query`] says it of
    /// the query, [`step`] of a branch and a subquery.
    pub newest: bool,
}

/// A table: what is known of its columns, and its rows in the order they come.
/// A column that is null is one a row lacks.
pub ghost struct Flow {
    /// The columns.
    pub cols: Columns,
    /// The rows, each with the events behind it.
    pub rows: Table,
    /// Whether it comes from a `TS`.
    pub series: bool,
}

/// What an expression is asked of on a row.
pub open spec fn asked(t: Told, cols: Columns, row: Record) -> Asked {
    Asked { env: t.env, own: t.own, now: t.now, events: t.events, text: t.text, row, cols }
}

/// What an expression gives on a row.
pub open spec fn on(t: Told, cols: Columns, row: Record, of: Expr) -> Value {
    value(asked(t, cols, row), of)
}

/// What a command's text is.
pub open spec fn text_at(t: Told, at: ByteSpan) -> Value {
    Value::Str(source_at(t.text, at))
}

/// What the engine answers to a question, `Missing` where it gives none.
pub open spec fn ask(t: Told, name: Text, args: Seq<Value>) -> Value {
    answer(t.env, name, args)
}

/// The rows of a table as one value: what each shows.
pub open spec fn as_list(cols: Columns, rows: Table) -> Value {
    Value::List(rows.map_values(|r: Tuple| Value::Map(shown(cols, r.row))))
}

/// The record that a value is, empty where it is none.
pub open spec fn as_record(v: Value) -> Record {
    match v {
        Value::Map(r) => r,
        _ => Seq::empty(),
    }
}

/// A row with one column written, a null one being a column it lacks.
pub open spec fn put(row: Record, name: Text, v: Value) -> Record {
    if v is Missing {
        row.filter(|c: (Text, Value)| c.0 != name)
    } else {
        with(row, name, v)
    }
}

/// The same row behind the same events.
pub open spec fn of_events(r: Tuple, row: Record) -> Tuple {
    Tuple { row, behind: r.behind }
}

/// Whether the rows of `after` are those of `before` at these places, each
/// place taken once.
pub open spec fn picks(before: Table, after: Table, places: Seq<int>) -> bool {
    &&& places.len() == after.len()
    &&& forall|i: int| 0 <= i < places.len() ==> 0 <= #[trigger] places[i] < before.len()
    &&& places.no_duplicates()
    &&& forall|i: int| 0 <= i < places.len() ==> #[trigger] after[i] == before[places[i]]
}

/// Whether `after` has the rows of `before` in some order.
pub open spec fn rearranged(before: Table, after: Table) -> bool {
    after.len() == before.len() && exists|places: Seq<int>| #[trigger] picks(before, after, places)
}

/// Columns that nothing is known of but these, in a table that has no others.
pub open spec fn closed(known: Map<Text, Column>) -> Columns {
    Columns { known, open: false, ecs: false, clock: false }
}

/// A column by its name in the query, of a type the query says, or `Unknown`.
pub open spec fn column_of(name: Text, ty: Ty, single: bool) -> Column {
    Column { stored: doubled(name), ty, single }
}

/// The columns with these added, each of an unknown type.
pub open spec fn with_unknown(cols: Columns, names: Seq<Text>) -> Columns
    decreases names.len(),
{
    if names.len() == 0 {
        cols
    } else {
        let before = with_unknown(cols, names.drop_last());
        let name = names.last();
        Columns {
            known: before.known.insert(
                name,
                Column { stored: stored(before, name), ty: Ty::Unknown, single: false },
            ),
            ..before
        }
    }
}

/// A command that nothing here reads: the engine is asked, by the command's
/// text and the whole table, for the rows it gives. They have the events of the
/// whole table behind them, and any column.
pub open spec fn told_table(t: Told, at: ByteSpan, before: Flow, after: Flow) -> bool {
    let said = ask(t, "ESQL_COMMAND"@, seq![text_at(t, at), as_list(before.cols, before.rows)]);
    &&& after.cols == Columns {
        known: Map::empty(),
        open: true,
        ecs: false,
        clock: before.cols.clock,
    }
    &&& after.series == before.series
    &&& after.rows == listed(said).map_values(
        |v: Value| Tuple { row: as_record(v), behind: behind(before.rows) },
    )
}

/// The name of a field's column: "the text of the whole field" where it gives
/// none. `None` where the name has a parameter.
pub open spec fn title(t: Told, of: Field) -> Option<Text> {
    match of.name {
        Title::Name(n) => Some(n@),
        Title::Text => Some(source_at(t.text, of.at)),
        Title::Parameter => None,
    }
}

// FROM, TS, ROW and SHOW ---------------------------------------------------------
/// Whether an index of this name holds ECS documents, as `logs-*` do.
pub uninterp spec fn ecs_index(index: Text) -> bool;

/// The names that `METADATA` asks for, as columns: "`_id` and `_index` are $id
/// and $source".
pub open spec fn metadata_columns(names: Seq<Text>) -> Map<Text, Column> {
    Map::new(
        names.to_set(),
        |n: Text|
            Column {
                stored: if n == "_id"@ {
                    "$id"@
                } else if n == "_index"@ {
                    "$source"@
                } else {
                    doubled(n)
                },
                ty: if n == "_id"@ || n == "_index"@ {
                    Ty::Text
                } else {
                    Ty::Unknown
                },
                // `_ignored` holds a list (measured: `["a","b"]`); `_version`, `_score`,
                // `_index_mode` and `_source` are one value of each document.
                single: n != "_ignored"@,
            },
    )
}

/// The row of one event: its own, and each other piece of metadata asked of the
/// engine by its name and the event's id.
pub open spec fn read_row(t: Told, names: Seq<Text>, row: Record) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        let before = read_row(t, names.drop_last(), row);
        let name = names.last();
        if name == "_id"@ || name == "_index"@ {
            before
        } else {
            put(
                before,
                doubled(name),
                ask(t, "ESQL_METADATA"@, seq![Value::Str(name), value_at(row, "$id"@)]),
            )
        }
    }
}

/// What `FROM` and `TS` read of their indices: a row for each event of a source
/// they name (`from.md`), in any order, a `-` name leaving sources out.
pub open spec fn indexed(t: Told, indices: Seq<Text>, metadata: Seq<Text>, rows: Table) -> bool {
    let chosen = t.events.filter(|v: opentide_semantics::env::Event| named(indices, v.source));
    let all = chosen.map_values(
        |v: opentide_semantics::env::Event|
            Tuple { row: read_row(t, metadata, event_row(v)), behind: set![v.id] },
    );
    rearranged(all, rows)
}

/// The columns of a `FROM`: those of metadata, and whatever the indices have.
pub open spec fn source_columns(indices: Seq<Text>, metadata: Seq<Text>) -> Columns {
    Columns {
        known: metadata_columns(metadata),
        open: true,
        ecs: forall|i: int| 0 <= i < indices.len() ==> ecs_index(#[trigger] indices[i]),
        clock: true,
    }
}

/// The type that a part says its column of a name has: `Unknown` where the mapping says it.
pub open spec fn part_type(cols: Columns, name: Text) -> Ty {
    if cols.known.contains_key(name) {
        cols.known[name].ty
    } else if name == "@timestamp"@ && cols.clock {
        Ty::Time
    } else if cols.ecs {
        ecs_type(name)
    } else {
        Ty::Unknown
    }
}

/// Whether a part may have a column of a name.
pub open spec fn may_have(cols: Columns, name: Text) -> bool {
    cols.known.contains_key(name) || cols.open || (name == "@timestamp"@ && cols.clock)
}

/// Whether two parts say two types of a column of a name.
pub open spec fn two_types(parts: Seq<Columns>, name: Text) -> bool {
    exists|i: int, j: int|
        {
            &&& 0 <= i < j < parts.len()
            &&& may_have(#[trigger] parts[i], name)
            &&& may_have(#[trigger] parts[j], name)
            &&& !(part_type(parts[i], name) is Unknown)
            &&& !(part_type(parts[j], name) is Unknown)
            &&& part_type(parts[i], name) != part_type(parts[j], name)
        }
}

/// Whether two parts may have a column of a name, and one of them says no type of it.
pub open spec fn type_unsaid(parts: Seq<Columns>, name: Text) -> bool {
    exists|i: int, j: int|
        {
            &&& 0 <= i < j < parts.len()
            &&& may_have(#[trigger] parts[i], name)
            &&& may_have(#[trigger] parts[j], name)
            &&& part_type(parts[i], name) is Unknown || part_type(parts[j], name) is Unknown
        }
}

/// Whether each part that may have a column of a name says this type of it.
pub open spec fn all_typed(parts: Seq<Columns>, name: Text, ty: Ty) -> bool {
    forall|i: int|
        0 <= i < parts.len() && may_have(#[trigger] parts[i], name) ==> part_type(parts[i], name)
            == ty
}

/// The type that a union says a column of a name has: the one that each part says that may
/// have it, and otherwise none. In a `FROM` a column of two types is null (`nulls`), and a
/// `FORK` with one is refused.
pub open spec fn union_typed(parts: Seq<Columns>, nulls: bool, name: Text, ty: Ty) -> bool {
    if nulls && two_types(parts, name) {
        ty is Null
    } else {
        all_typed(parts, name, ty) || ty is Unknown && !exists|of: Ty| #[trigger]
            all_typed(parts, name, of)
    }
}

/// Whether a part says that its column of a name never holds a list.
pub open spec fn part_single(cols: Columns, name: Text) -> bool {
    if cols.known.contains_key(name) {
        cols.known[name].single
    } else {
        name == "@timestamp"@ && cols.clock
    }
}

/// Whether the query names a column of a part.
pub open spec fn is_named(cols: Columns, name: Text) -> bool {
    cols.known.contains_key(name) || name == "@timestamp"@ && cols.clock
}

/// What a union knows of its columns: it has each that a part has. The name that a column has
/// in the rows is free, as long as no two have one: nothing of a query shows it.
pub open spec fn unites(parts: Seq<Columns>, nulls: bool, of: Columns) -> bool {
    &&& of.open == exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).open
    &&& of.ecs == (of.open && forall|i: int|
        0 <= i < parts.len() && (#[trigger] parts[i]).open ==> parts[i].ecs)
    &&& forall|name: Text| #[trigger]
        is_named(of, name) == exists|i: int|
            0 <= i < parts.len() && is_named(#[trigger] parts[i], name)
    &&& forall|name: Text|
        may_have(of, name) ==> union_typed(parts, nulls, name, #[trigger] part_type(of, name))
    &&& forall|name: Text| #[trigger]
        part_single(of, name) ==> forall|i: int|
            0 <= i < parts.len() && may_have(#[trigger] parts[i], name) ==> part_single(
                parts[i],
                name,
            )
    &&& forall|a: Text, b: Text| #[trigger] stored(of, a) == #[trigger] stored(of, b) ==> a == b
}

/// The columns that are null in a union of a `FROM`: each that two parts give two types
/// (`PushDownFilterAndLimitIntoUnionAll.java` and `Analyzer.java`, whose union makes such a
/// column `unsupported`; measured of every two of ten types, where only `date` and
/// `date_nanos` mix). Where one part says no type, the mapping decides.
pub open spec fn nulled(parts: Seq<Columns>, names: Set<Text>) -> bool {
    &&& forall|name: Text| #[trigger] two_types(parts, name) ==> names.contains(name)
    &&& forall|name: Text| #[trigger]
        names.contains(name) ==> two_types(parts, name) || type_unsaid(parts, name)
}

/// What a row has of a column. "A list of one value is that value."
pub open spec fn cell(cols: Columns, row: Record, name: Text) -> Value {
    one(value_at(row, stored(cols, name)))
}

/// Whether a row of a union is this one of a part: it has each column of the part as the part
/// has it, "a column that a part lacks is null there", and so is one of `nulls`.
pub open spec fn row_united(
    part: Columns,
    row: Record,
    of: Columns,
    nulls: Set<Text>,
    out: Record,
) -> bool {
    forall|name: Text| #[trigger]
        cell(of, out, name) == if may_have(part, name) && !nulls.contains(name) {
            cell(part, row, name)
        } else {
            Value::Missing
        }
}

/// The same of each row of a part, in their order, behind the same events.
pub open spec fn table_united(part: Flow, of: Columns, nulls: Set<Text>, out: Table) -> bool {
    &&& out.len() == part.rows.len()
    &&& forall|k: int|
        0 <= k < out.len() ==> (#[trigger] out[k]).behind == part.rows[k].behind && row_united(
            part.cols,
            part.rows[k].row,
            of,
            nulls,
            out[k].row,
        )
}

/// The same of each part.
pub open spec fn all_united(
    parts: Seq<Flow>,
    of: Columns,
    nulls: Set<Text>,
    tables: Seq<Table>,
) -> bool {
    &&& tables.len() == parts.len()
    &&& forall|i: int|
        0 <= i < parts.len() ==> table_united(parts[i], of, nulls, #[trigger] tables[i])
}

/// The union of a `FROM`: the rows of each part in any order, with null in each column that
/// the parts give two types. The engine keeps the order of each part (measured); its page does
/// not say so, and neither does this.
pub open spec fn from_union(parts: Seq<Flow>, after: Flow) -> bool {
    let cols = parts.map_values(|p: Flow| p.cols);
    &&& unites(cols, true, after.cols)
    &&& exists|names: Set<Text>, tables: Seq<Table>|
        {
            &&& nulled(cols, names)
            &&& #[trigger] all_united(parts, after.cols, names, tables)
            &&& rearranged(tables.flatten(), after.rows)
        }
}

/// The tables of some parts, one after the other.
pub open spec fn all_rows(parts: Seq<Flow>) -> Table {
    parts.map_values(|p: Flow| p.rows).flatten()
}

/// The fields of `ROW` and `EVAL` set from left to right: a field reads those
/// before it, and "of two of one name the last wins" (`eval.md`).
pub open spec fn evaled(t: Told, fields: Seq<Field>, n: nat, cols: Columns, row: Record) -> (
    Columns,
    Record,
)
    decreases n,
{
    if n == 0 || n > fields.len() {
        (cols, row)
    } else {
        let (c, r) = evaled(t, fields, (n - 1) as nat, cols, row);
        let field = fields[n - 1];
        match title(t, field) {
            Some(name) => (
                set_column(c, name, type_of(c, field.value), single(c, field.value)),
                put(r, stored(c, name), on(t, c, r, field.value)),
            ),
            None => (c, r),
        }
    }
}

/// The columns once one is written.
pub open spec fn set_column(cols: Columns, name: Text, ty: Ty, single: bool) -> Columns {
    Columns {
        known: cols.known.insert(name, Column { stored: stored(cols, name), ty, single }),
        ..cols
    }
}

/// Whether every field has a name that is read.
pub open spec fn all_titled(t: Told, fields: Seq<Field>) -> bool {
    forall|i: int| 0 <= i < fields.len() ==> title(t, #[trigger] fields[i]) is Some
}

/// `ROW`: one row of the fields, behind no event (`row.md`).
pub open spec fn row_command(t: Told, fields: Seq<Field>, after: Flow) -> bool {
    let (cols, row) = evaled(t, fields, fields.len(), closed(Map::empty()), Seq::empty());
    &&& after.cols == cols
    &&& after.rows == seq![Tuple { row, behind: Set::empty() }]
    &&& !after.series
}

// WHERE and EVAL -------------------------------------------------------------------
/// `WHERE`: "the rows for which the condition is true", in their order
/// (`where.md`). What is true is [`kept`].
pub open spec fn where_command(t: Told, condition: Expr, before: Flow, after: Flow) -> bool {
    &&& after.cols == before.cols
    &&& after.series == before.series
    &&& after.rows == before.rows.filter(|r: Tuple| kept(asked(t, before.cols, r.row), condition))
}

/// `EVAL`: each row with its fields set, in the order of the rows (`eval.md`).
pub open spec fn eval_command(t: Told, fields: Seq<Field>, before: Flow, after: Flow) -> bool {
    &&& after.cols == evaled(t, fields, fields.len(), before.cols, Seq::empty()).0
    &&& after.series == before.series
    &&& after.rows == before.rows.map_values(
        |r: Tuple| of_events(r, evaled(t, fields, fields.len(), before.cols, r.row).1),
    )
}

// KEEP, DROP and RENAME --------------------------------------------------------
/// Whether a name has these texts between its stars: "`*` stands for any
/// characters" (`keep.md`), and a `*` in backquotes is one of the texts.
pub open spec fn fits_pieces(pieces: Seq<Text>, name: Text) -> bool
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        false
    } else if pieces.len() == 1 {
        name == pieces[0]
    } else {
        &&& pieces[0].len() <= name.len()
        &&& name.take(pieces[0].len() as int) == pieces[0]
        &&& exists|k: int|
            pieces[0].len() <= k <= name.len() && fits_pieces(
                pieces.skip(1),
                #[trigger] name.skip(k),
            )
    }
}

/// The texts between the stars of each pattern.
pub open spec fn piece_texts(patterns: Seq<Pattern>) -> Seq<Seq<Text>> {
    patterns.map_values(|p: Pattern| p.pieces@.map_values(|s: String| s@))
}

/// Whether one of some patterns takes a name.
pub open spec fn matched_by(patterns: Seq<Seq<Text>>, name: Text) -> bool {
    exists|i: int| 0 <= i < patterns.len() && fits_pieces(#[trigger] patterns[i], name)
}

/// Whether the column a row has under `s` is the one that `name` is.
pub open spec fn is_column(cols: Columns, s: Text, name: Text) -> bool {
    stored(cols, name) == s
}

/// Whether one of some patterns takes the column a row has under `s`.
pub open spec fn taken_column(cols: Columns, patterns: Seq<Seq<Text>>, s: Text) -> bool {
    exists|name: Text| #[trigger] is_column(cols, s, name) && matched_by(patterns, name)
}

/// The row with the columns that the patterns take, or those they do not.
pub open spec fn projected(
    cols: Columns,
    patterns: Seq<Seq<Text>>,
    keep: bool,
    row: Record,
) -> Record {
    row.filter(|c: (Text, Value)| taken_column(cols, patterns, c.0) == keep)
}

/// The columns after `KEEP`, or after `DROP`.
pub open spec fn projected_columns(cols: Columns, patterns: Seq<Seq<Text>>, keep: bool) -> Columns {
    let stays = |n: Text| matched_by(patterns, n) == keep;
    Columns {
        known: cols.known.restrict(cols.known.dom().filter(|n: Text| stays(n))),
        open: cols.open && (!keep || exists|i: int|
            0 <= i < patterns.len() && (#[trigger] patterns[i]).len() > 1),
        clock: cols.clock && stays("@timestamp"@),
        ..cols
    }
}

/// Whether every pattern is read.
pub open spec fn all_read(patterns: Seq<Pattern>) -> bool {
    forall|i: int| 0 <= i < patterns.len() ==> (#[trigger] patterns[i]).name is Some
}

/// `KEEP` and `DROP`: each row with the columns that a pattern takes, or with
/// the others (`keep.md`, `drop.md`).
pub open spec fn project_command(
    patterns: Seq<Seq<Text>>,
    keep: bool,
    before: Flow,
    after: Flow,
) -> bool {
    &&& after.cols == projected_columns(before.cols, patterns, keep)
    &&& after.series == before.series
    &&& after.rows == before.rows.map_values(
        |r: Tuple| of_events(r, projected(before.cols, patterns, keep, r.row)),
    )
}

/// One clause of `RENAME` on a row: the column `from` moves to `to`, and what
/// was at `to` is gone (`rename.md`).
pub open spec fn moved_to(row: Record, from: Text, to: Text) -> Record {
    put(put(put(row, from, Value::Missing), to, Value::Missing), to, value_at(row, from))
}

/// What is known of a column by its name.
pub open spec fn known_as(cols: Columns, name: Text) -> Column {
    if cols.known.contains_key(name) {
        cols.known[name]
    } else {
        Column {
            stored: stored(cols, name),
            ty: if name == "@timestamp"@ && cols.clock {
                Ty::Time
            } else if cols.ecs {
                ecs_type(name)
            } else {
                Ty::Unknown
            },
            single: name == "@timestamp"@ && cols.clock,
        }
    }
}

/// The columns once one is renamed.
pub open spec fn renamed_columns(cols: Columns, old: Text, new: Text) -> Columns {
    let was = known_as(cols, old);
    Columns {
        known: cols.known.remove(old).remove(new).insert(
            new,
            Column { stored: doubled(new), ..was },
        ),
        clock: cols.clock && old != "@timestamp"@ && new != "@timestamp"@,
        ..cols
    }
}

/// One clause of `RENAME` on a table. A name given to itself changes nothing.
pub open spec fn renamed_once(of: Flow, old: Text, new: Text) -> Flow {
    if old == new {
        of
    } else {
        Flow {
            cols: renamed_columns(of.cols, old, new),
            rows: of.rows.map_values(
                |r: Tuple| of_events(r, moved_to(r.row, stored(of.cols, old), doubled(new))),
            ),
            series: of.series,
        }
    }
}

/// `RENAME`: its clauses one after another, `a AS b, b AS c` giving `c`
/// (`Analyzer.java`, `projectionsForRename`).
pub open spec fn renamed_by(clauses: Seq<(Text, Text)>, of: Flow) -> Flow
    decreases clauses.len(),
{
    if clauses.len() == 0 {
        of
    } else {
        renamed_once(renamed_by(clauses.drop_last(), of), clauses.last().0, clauses.last().1)
    }
}

/// Whether every clause is read.
pub open spec fn all_named(of: Seq<Rename>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).names is Some
}

/// The old and the new name of each clause.
pub open spec fn clauses(of: Seq<Rename>) -> Seq<(Text, Text)> {
    of.map_values(
        |r: Rename|
            match r.names {
                Some((old, new)) => (old@, new@),
                None => (Seq::empty(), Seq::empty()),
            },
    )
}

// SORT ------------------------------------------------------------------------------
/// A value as it is ordered: "an IPv4 address is ordered as the IPv6 one it
/// maps to".
pub open spec fn as_sorted(v: Value) -> Value {
    match v {
        Value::Ip(six, n) => Value::Ip(true, mapped(six, n)),
        _ => v,
    }
}

/// The order of two values: numbers by value, texts by code point, `false`
/// before `true`.
pub open spec fn compared_values(a: Value, b: Value) -> Order {
    keys(key(as_sorted(a)), key(as_sorted(b)))
}

/// Whether the engine says how the values of an expression are ordered: a
/// `version`, and where only the mapping says the type and it is that.
pub open spec fn asks_order(t: Told, cols: Columns, of: Expr) -> bool {
    ||| type_of(cols, of) is Version
    ||| type_of(cols, of) is Unknown && second(t.env, mapping_id(asked(t, cols, Seq::empty()), of))
}

/// What a row is ordered by: of a list "the lowest value when sorting in
/// ascending order and the highest when descending" (`sort.md`). Where only the engine
/// knows the order of the type, it is what the engine answers of the whole value and of
/// the direction, the question that `Lower::sort` asks: which of a list's values counts
/// is then the engine's too.
pub open spec fn sort_value(
    t: Told,
    cols: Columns,
    row: Record,
    by: Expr,
    greatest: bool,
) -> Value {
    let v = one(on(t, cols, row, by));
    let found = extreme(listed(v).map_values(|x: Value| as_sorted(x)), greatest);
    if asks_order(t, cols, by) && !(found is Missing) {
        ask(
            t,
            "order of the field's type"@,
            seq![
                v,
                Value::Str(
                    if greatest {
                        "DESC"@
                    } else {
                        "ASC"@
                    },
                ),
            ],
        )
    } else {
        found
    }
}

/// Which of two values of one key comes first: "`null` values are treated as
/// being larger than any other value", unless `NULLS FIRST` or `NULLS LAST`
/// says where they go (`sort.md`).
pub open spec fn order_of(
    a: Value,
    b: Value,
    descending: bool,
    nulls_first: Option<bool>,
) -> Order {
    let first = match nulls_first {
        Some(first) => first,
        None => descending,
    };
    if a is Missing && b is Missing {
        Order::Tied
    } else if a is Missing {
        if first {
            Order::Before
        } else {
            Order::After
        }
    } else if b is Missing {
        if first {
            Order::After
        } else {
            Order::Before
        }
    } else if descending {
        turned(compared_values(a, b))
    } else {
        compared_values(a, b)
    }
}

/// Which of two rows comes first: by the first key that does not tie them.
pub open spec fn rows_order(t: Told, cols: Columns, by: Seq<SortKey>, a: Record, b: Record) -> Order
    decreases by.len(),
{
    if by.len() == 0 {
        Order::Tied
    } else {
        let k = by.last();
        then(
            rows_order(t, cols, by.drop_last(), a, b),
            order_of(
                sort_value(t, cols, a, k.by, k.is_descending),
                sort_value(t, cols, b, k.by, k.is_descending),
                k.is_descending,
                k.nulls_first,
            ),
        )
    }
}

/// Whether `after` has the rows of `before` with none behind one that it comes
/// before. Rows that tie stand in any order.
pub open spec fn in_order(
    before: Table,
    after: Table,
    order: spec_fn(Record, Record) -> Order,
) -> bool {
    &&& rearranged(before, after)
    &&& forall|i: int, j: int|
        0 <= i < j < after.len() ==> !(order(
            (#[trigger] after[i]).row,
            (#[trigger] after[j]).row,
        ) is After)
}

/// `SORT` (`sort.md`).
pub open spec fn sort_command(t: Told, by: Seq<SortKey>, before: Flow, after: Flow) -> bool {
    &&& after.cols == before.cols
    &&& after.series == before.series
    &&& in_order(
        before.rows,
        after.rows,
        |a: Record, b: Record| rows_order(t, before.cols, by, a, b),
    )
}

// LIMIT ------------------------------------------------------------------------------
/// The number a `LIMIT` writes; `None` where it is not read.
pub open spec fn row_limit(t: Told, cols: Columns, of: Expr) -> Option<int> {
    match one(on(t, cols, Seq::empty(), of)) {
        Value::Int(n) => if n >= 0 {
            Some(n)
        } else {
            None
        },
        _ => None,
    }
}

/// The first `n` rows.
pub open spec fn taken_first(rows: Table, n: int) -> Table {
    if 0 <= n < rows.len() {
        rows.take(n)
    } else {
        rows
    }
}

/// How many of some rows have this key.
pub open spec fn alike(rows: Table, of: spec_fn(Record) -> Seq<Value>, k: Seq<Value>) -> nat
    decreases rows.len(),
{
    if rows.len() == 0 {
        0
    } else {
        alike(rows.drop_last(), of, k) + if as_keys(of(rows.last().row)) == as_keys(k) {
            1nat
        } else {
            0nat
        }
    }
}

/// The first `n` rows of each key, in the order of the rows: a key is the values
/// as they are, a list as one and a null as one (`GroupKeyEncoder.java`).
pub open spec fn limited_by(rows: Table, of: spec_fn(Record) -> Seq<Value>, n: int) -> Table
    decreases rows.len(),
{
    if rows.len() == 0 {
        rows
    } else {
        let before = limited_by(rows.drop_last(), of, n);
        if alike(rows.drop_last(), of, of(rows.last().row)) < n {
            before.push(rows.last())
        } else {
            before
        }
    }
}

/// `LIMIT n` and `LIMIT n BY …` (`limit.md`). Where the number is not read,
/// some first rows.
pub open spec fn limit_command(
    t: Told,
    count: Expr,
    by: Seq<Expr>,
    before: Flow,
    after: Flow,
) -> bool {
    &&& after.cols == before.cols
    &&& after.series == before.series
    &&& match row_limit(t, before.cols, count) {
        Some(n) => after.rows == if by.len() == 0 {
            taken_first(before.rows, n)
        } else {
            limited_by(
                before.rows,
                |r: Record| by.map_values(|e: Expr| one(on(t, before.cols, r, e))),
                n,
            )
        },
        None => exists|k: int|
            0 <= k <= before.rows.len() && after.rows == #[trigger] before.rows.take(k),
    }
}

// MV_EXPAND --------------------------------------------------------------------------
/// The rows of one row: one for each value of the list it has under `name`, in
/// the list's order, and the row itself where it has no list
/// (`mv_expand.md`).
pub open spec fn expanded_row(r: Tuple, name: Text) -> Table {
    match one(value_at(r.row, name)) {
        Value::List(items) => items.map_values(|v: Value| of_events(r, put(r.row, name, one(v)))),
        _ => seq![r],
    }
}

/// Those of each row, in the order of the rows.
pub open spec fn expanded_rows(rows: Table, name: Text) -> Table
    decreases rows.len(),
{
    if rows.len() == 0 {
        rows
    } else {
        expanded_rows(rows.drop_last(), name) + expanded_row(rows.last(), name)
    }
}

/// `MV_EXPAND name`: those rows in any order. "`MV_EXPAND` does not preserve
/// the sort order from a preceding `SORT`. The output rows can be in any
/// order" (`mv_expand.md`), though 9.5.6 was measured to keep it.
pub open spec fn expand_command(name: Text, before: Flow, after: Flow) -> bool {
    let was = known_as(before.cols, name);
    &&& after.cols == set_column(before.cols, name, was.ty, true)
    &&& after.series == before.series
    &&& rearranged(expanded_rows(before.rows, stored(before.cols, name)), after.rows)
}

// FORK -----------------------------------------------------------------------------
/// The row of the branch with this number, from 0: `_fork` is `fork1` and on
/// (`fork.md`).
pub open spec fn forked(row: Record, branch: int) -> Record {
    put(row, doubled("_fork"@), Value::Str("fork"@ + int_text(branch + 1)))
}

/// What the branches give, each row with its branch in `_fork`, which is a column of its own
/// then.
pub open spec fn tagged(outs: Seq<Flow>) -> Seq<Flow> {
    Seq::new(
        outs.len(),
        |n: int|
            Flow {
                cols: set_column(outs[n].cols, "_fork"@, Ty::Text, true),
                rows: outs[n].rows.map_values(
                    |r: Tuple| of_events(r, forked(outs[n].cols, r.row, n)),
                ),
                series: outs[n].series,
            },
    )
}

/// The rows of some tables, each with the number of its table.
pub open spec fn numbered(tables: Seq<Table>) -> Seq<(int, Tuple)>
    decreases tables.len(),
{
    if tables.len() == 0 {
        Seq::empty()
    } else {
        let n = tables.len() - 1;
        numbered(tables.drop_last()) + tables.last().map_values(|r: Tuple| (n, r))
    }
}

/// The rows without their numbers.
pub open spec fn rows_of(parts: Seq<(int, Tuple)>) -> Table {
    parts.map_values(|p: (int, Tuple)| p.1)
}

/// Whether `after` has the rows of the branches mixed in any way that keeps the
/// order of each: "row order is preserved within each branch" (`fork.md`).
pub open spec fn mixed(parts: Seq<(int, Tuple)>, after: Table) -> bool {
    &&& after.len() == parts.len()
    &&& exists|places: Seq<int>|
        {
            &&& #[trigger] picks(rows_of(parts), after, places)
            &&& forall|i: int, j: int|
                0 <= i < j < places.len() && parts[#[trigger] places[i]].0
                    == parts[#[trigger] places[j]].0 ==> places[i] < places[j]
        }
}

/// The union of what the branches give. A branch has no `LIMIT` of its own
/// (`fork.md`, since 9.4; measured: one of 1,500 rows gives them all), and a
/// `FORK` of more than eight branches is refused.
pub open spec fn fork_union(before: Flow, outs: Seq<Flow>, after: Flow) -> bool {
    let parts = tagged(outs);
    &&& unites(parts.map_values(|p: Flow| p.cols), false, after.cols)
    &&& after.series == before.series
    &&& exists|tables: Seq<Table>|
        {
            &&& #[trigger] all_united(parts, after.cols, Set::empty(), tables)
            &&& mixed(numbered(tables), after.rows)
        }
}

// LOOKUP JOIN ------------------------------------------------------------------------
/// The columns that an index has, which its mapping says.
pub uninterp spec fn lookup_columns(index: Text) -> Set<Text>;

/// Whether a row of the index joins a row: each column of `ON` is equal in the
/// two, and "a null or a list matches nothing".
pub open spec fn joins(
    t: Told,
    cols: Columns,
    on_names: Seq<Text>,
    row: Record,
    other: Record,
) -> bool {
    forall|i: int|
        0 <= i < on_names.len() ==> meet(
            asked(t, cols, row),
            opentide_esql::reading::Compare::Eq,
            value_at(row, stored(cols, #[trigger] on_names[i])),
            value_at(other, on_names[i]),
        ) is True
}

/// Whether the index writes over the column a row has under `s`.
pub open spec fn written_over(cols: Columns, index: Text, on_names: Seq<Text>, s: Text) -> bool {
    exists|name: Text| #[trigger]
        is_column(cols, s, name) && lookup_columns(index).contains(name) && !on_names.contains(name)
}

/// What the index writes of one of its rows: every column but those of `ON`.
pub open spec fn brought(on_names: Seq<Text>, other: Record) -> Record {
    other.filter(|c: (Text, Value)| !on_names.contains(c.0)).map_values(
        |c: (Text, Value)| (doubled(c.0), c.1),
    )
}

/// The rows of one row: one for each row of the index that joins it, and itself
/// where none does. The columns of the index are its own, "also where they are
/// null" (`lookup-join.md`).
pub open spec fn joined_rows(
    t: Told,
    cols: Columns,
    index: Text,
    on_names: Seq<Text>,
    left: Tuple,
    table: Seq<Record>,
) -> Table {
    let cleared = left.row.filter(|c: (Text, Value)| !written_over(cols, index, on_names, c.0));
    let found = table.filter(|other: Record| joins(t, cols, on_names, left.row, other));
    if found.len() == 0 {
        seq![of_events(left, cleared)]
    } else {
        found.map_values(
            |other: Record|
                of_events(left, opentide_semantics::value::over(cleared, brought(on_names, other))),
        )
    }
}

/// The columns after a join.
pub open spec fn joined_columns(cols: Columns, index: Text, on_names: Seq<Text>) -> Columns {
    Columns {
        known: cols.known.union_prefer_right(
            Map::new(
                lookup_columns(index).filter(|n: Text| !on_names.contains(n)),
                |n: Text| column_of(n, Ty::Unknown, false),
            ),
        ),
        ..cols
    }
}

/// `LOOKUP JOIN index ON …`: the rows of each row, in any order: the rows "can
/// be in any order and may not respect preceding SORTs".
pub open spec fn lookup_command(
    t: Told,
    index: Text,
    on_names: Seq<Text>,
    before: Flow,
    after: Flow,
) -> bool {
    &&& after.cols == joined_columns(before.cols, index, on_names)
    &&& after.series == before.series
    &&& rearranged(
        before.rows.map_values(
            |r: Tuple| joined_rows(t, before.cols, index, on_names, r, (t.env.references)(index)),
        ).flatten(),
        after.rows,
    )
}

// What a row is asked of -----------------------------------------------------------
/// What a part of a command is asked with: its value on the row, or its text.
pub open spec fn part_value(t: Told, cols: Columns, row: Record, part: Given) -> Value {
    match part {
        Given::Value(e) => on(t, cols, row, e),
        Given::Text(at) => text_at(t, at),
    }
}

/// What the engine answers of a command for one row: asked by the command's
/// name, its text and the value of each of its parts.
pub open spec fn of_one_row(
    t: Told,
    cols: Columns,
    name: Text,
    at: ByteSpan,
    parts: Seq<Given>,
    row: Record,
) -> Value {
    ask(
        t,
        upper(name),
        seq![text_at(t, at)] + parts.map_values(|p: Given| part_value(t, cols, row, p)),
    )
}

/// The row with each of these columns set to what the answer has under its name,
/// or gone where it has none: "no match sets every name to null".
pub open spec fn filled(row: Record, cols: Columns, names: Seq<Text>, said: Record) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        let name = names.last();
        put(filled(row, cols, names.drop_last(), said), stored(cols, name), value_at(said, name))
    }
}

/// `DISSECT`, `GROK`, `ENRICH` and the commands that split a value into columns:
/// each row, in its order, with the columns the command sets. Where the query
/// does not say which, those of the answer, and any column after.
pub open spec fn columns_command(
    said: spec_fn(Record) -> Value,
    names: Option<Seq<Text>>,
    before: Flow,
    after: Flow,
) -> bool {
    &&& after.cols == match names {
        Some(names) => with_unknown(before.cols, names),
        None => Columns { open: true, ..before.cols },
    }
    &&& after.series == before.series
    &&& after.rows == before.rows.map_values(
        |r: Tuple|
            of_events(
                r,
                match names {
                    Some(names) => filled(r.row, before.cols, names, as_record(said(r.row))),
                    None => opentide_semantics::value::over(r.row, as_record(said(r.row))),
                },
            ),
    )
}

/// What the pattern of a `GROK` says, where it is a text that can be read: with its library's
/// names written out it is a regular expression that the definition of modules reads.
pub open spec fn grok_pattern(of: Grok) -> Option<Reading> {
    match text_literal(of.pattern) {
        Some(text) => match grok_read(text) {
            Some(read) => if opentide_semantics::text::read_pattern(
                Dialect::Oniguruma,
                read.pattern,
                Seq::empty(),
                Case::Exact,
                Asks::First,
            ) is Some {
                Some(read)
            } else {
                None
            },
            None => None,
        },
        None => None,
    }
}

/// The columns that a pattern sets, in the order of its groups.
pub open spec fn group_columns(groups: Seq<Named>) -> Seq<Text> {
    groups.map_values(|g: Named| g.column)
}

/// The columns with those of a pattern's groups, each of the type that the pattern says.
/// `single` is whether they are known to hold no list.
pub open spec fn with_groups(cols: Columns, groups: Seq<Named>, single: bool) -> Columns
    decreases groups.len(),
{
    if groups.len() == 0 {
        cols
    } else {
        let before = with_groups(cols, groups.drop_last(), single);
        let name = groups.last().column;
        Columns {
            known: before.known.insert(
                name,
                Column { stored: stored(before, name), ty: group_type(groups.last().to), single },
            ),
            ..before
        }
    }
}

/// The type of the column of a group.
pub open spec fn group_type(to: Option<Number>) -> Ty {
    match to {
        None => Ty::Text,
        Some(Number::Int) => Ty::Int,
        Some(Number::Real) => Ty::Double,
    }
}

/// What the groups of a pattern have for a value, each under its column's name.
pub open spec fn grokked(t: Told, read: Reading, v: Value) -> Value {
    Value::Map(
        Seq::new(
            read.groups.len(),
            |k: int| (read.groups[k].column, held(t.env, read.pattern, read.groups, k, v)),
        ),
    )
}

/// Whether an expression is the name of a column that is known to hold no list.
pub open spec fn is_single(cols: Columns, e: Expr) -> bool {
    (e.says matches Says::Name(Some(_))) && single(cols, e)
}

/// `GROK` with a pattern that is read: each row, in its order, with the columns of the
/// pattern's groups. "The pattern matches a string"; a group that has nothing makes its column
/// null. Its columns are known to hold no list where the value is a column that is.
pub open spec fn grok_command(t: Told, of: Expr, read: Reading, before: Flow, after: Flow) -> bool {
    &&& after.cols == with_groups(before.cols, read.groups, is_single(before.cols, of))
    &&& after.series == before.series
    &&& after.rows == before.rows.map_values(
        |r: Tuple|
            of_events(
                r,
                filled(
                    r.row,
                    before.cols,
                    group_columns(read.groups),
                    as_record(grokked(t, read, on(t, before.cols, r.row, of))),
                ),
            ),
    )
}

/// `COMPLETION` and `RERANK`: each row, in its order, with what the engine
/// answers in one column.
pub open spec fn value_command(
    said: spec_fn(Record) -> Value,
    name: Text,
    ty: Ty,
    before: Flow,
    after: Flow,
) -> bool {
    &&& after.cols == set_column(before.cols, name, ty, true)
    &&& after.series == before.series
    &&& after.rows == before.rows.map_values(
        |r: Tuple| of_events(r, put(r.row, stored(before.cols, name), said(r.row))),
    )
}

/// The column that `COMPLETION` and `RERANK` write: the one before `=`, else
/// their own.
pub open spec fn written_to(target: Option<String>, is_assigned: bool, else_to: Text) -> Text {
    match target {
        Some(name) => if is_assigned {
            name@
        } else {
            else_to
        },
        None => else_to,
    }
}

// CHANGE_POINT, SAMPLE and DEDUP ----------------------------------------------------
/// The order of the rows by `@timestamp`, ascending with nulls last.
pub open spec fn by_key(cols: Columns) -> spec_fn(Record, Record) -> Order {
    |a: Record, b: Record|
        order_of(
            value_at(a, stored(cols, "@timestamp"@)),
            value_at(b, stored(cols, "@timestamp"@)),
            false,
            Some(false),
        )
}

/// The rows that `CHANGE_POINT` reads. "The output is sorted by the key,
/// ascending … Any values beyond the first 1,000 are ignored"
/// (`change-point.md`): the rows sorted by the key, ascending with nulls last,
/// and the first 1,000 of them; with `BY`, by the columns of `BY` and then the
/// key, and the first 1,000 of each group (`ChangePoint.java`, `surrogate`:
/// `OrderBy`, then `Limit` or `LimitBy` of 1,001, the command and 1,000). Where
/// the command is its value alone, the key is `@timestamp`; where it says more,
/// the plain tree does not tell `ON` from `BY`, so the rows are some of them in
/// any order, all of them up to 1,000 and never fewer than 1,000. Not measured:
/// 9.5.6 runs it only with a platinum licence.
pub open spec fn change_point_reads(parts: Seq<Given>, before: Flow, kept_rows: Table) -> bool {
    if parts.len() == 1 {
        exists|sorted: Table|
            {
                &&& #[trigger] in_order(before.rows, sorted, by_key(before.cols))
                &&& kept_rows == taken_first(sorted, 1000)
            }
    } else {
        exists|places: Seq<int>|
            {
                &&& #[trigger] picks(before.rows, kept_rows, places)
                &&& kept_rows.len() >= if before.rows.len() < 1000 {
                    before.rows.len() as int
                } else {
                    1000
                }
            }
    }
}

/// `CHANGE_POINT`: the rows it reads ([`change_point_reads`]), each with the
/// columns that the engine answers, asked by the command's text, the rows and
/// which of them it is.
pub open spec fn change_point_command(
    t: Told,
    at: ByteSpan,
    parts: Seq<Given>,
    before: Flow,
    after: Flow,
) -> bool {
    exists|kept_rows: Table|
        {
            &&& #[trigger] change_point_reads(parts, before, kept_rows)
            &&& after.cols == Columns { open: true, ..before.cols }
            &&& after.series == before.series
            &&& after.rows == Seq::new(
                kept_rows.len(),
                |i: int|
                    of_events(
                        kept_rows[i],
                        opentide_semantics::value::over(
                            kept_rows[i].row,
                            as_record(
                                ask(
                                    t,
                                    "CHANGE_POINT"@,
                                    seq![
                                        text_at(t, at),
                                        as_list(before.cols, kept_rows),
                                        Value::Int(i),
                                    ],
                                ),
                            ),
                        ),
                    ),
            )
        }
}

/// `SAMPLE p`: some of the rows, which ones and in what order the engine says.
pub open spec fn sample_command(before: Flow, after: Flow) -> bool {
    &&& after.cols == before.cols
    &&& after.series == before.series
    &&& exists|places: Seq<int>| #[trigger] picks(before.rows, after.rows, places)
}

/// What `DEDUP` tells rows apart by: the value of each of these columns.
pub open spec fn row_key(cols: Columns, names: Seq<Text>) -> spec_fn(Record) -> Seq<Value> {
    |r: Record| names.map_values(|name: Text| one(column(Value::Map(r), stored(cols, name))))
}

/// Whether these are the names that the query knows, in some order.
pub open spec fn lists_all(names: Seq<Text>, cols: Columns) -> bool {
    &&& forall|i: int| 0 <= i < names.len() ==> cols.known.contains_key(#[trigger] names[i])
    &&& forall|name: Text| #[trigger] cols.known.contains_key(name) ==> names.contains(name)
}

/// `DEDUP`: `LIMIT 1 BY` every column of the result, so the first of each in
/// the order of the rows (`Dedup.java`). Where the query does not know every column, its
/// columns are those that the row has.
pub open spec fn dedup_command(before: Flow, after: Flow) -> bool {
    &&& after.cols == before.cols
    &&& after.series == before.series
    &&& if before.cols.open {
        after.rows == limited_by(
            before.rows,
            |r: Record| seq![Value::Map(shown(before.cols, r))],
            1,
        )
    } else {
        exists|names: Seq<Text>| #[trigger]
            lists_all(names, before.cols) && after.rows == limited_by(
                before.rows,
                row_key(before.cols, names),
                1,
            )
    }
}

// Aggregates -------------------------------------------------------------------------
/// What an aggregate reads of the values of its rows: each value of each list,
/// and no null. "Null values are not considered."
pub open spec fn read_values(values: Seq<Value>) -> Seq<Value>
    decreases values.len(),
{
    if values.len() == 0 {
        values
    } else {
        let v = one(values.last());
        read_values(values.drop_last()) + if v is Missing {
            Seq::empty()
        } else {
            listed(v)
        }
    }
}

/// What holds some values: null for none, the value for one, else the list.
pub open spec fn shaped(values: Seq<Value>) -> Value {
    if values.len() == 0 {
        Value::Missing
    } else if values.len() == 1 {
        values[0]
    } else {
        Value::List(values)
    }
}

/// Whether `arranged` has these values in some order.
pub open spec fn reordered(values: Seq<Value>, arranged: Seq<Value>) -> bool {
    exists|places: Seq<int>| #[trigger]
        is_order(places, values.len()) && arranged == places.map_values(|i: int| values[i])
}

/// Whether `v` holds these values, in an order that the engine picks.
pub open spec fn in_any_order(values: Seq<Value>, v: Value) -> bool {
    exists|arranged: Seq<Value>| #[trigger] reordered(values, arranged) && v == shaped(arranged)
}

/// The values in their order, which a question that reads them all is asked
/// with, so that it does not turn on the order of the rows.
pub open spec fn in_rank(values: Seq<Value>) -> Seq<Value> {
    sorted(values, |a: Value, b: Value| compared_values(a, b))
}

/// `SUM`: of whole numbers a `long`, "null with a warning" past it
/// (`sum.md`), of no value null.
pub open spec fn sum_of(values: Seq<Value>, whole: bool) -> Value {
    if values.len() == 0 {
        Value::Missing
    } else {
        match total(values) {
            Value::Int(n) => if whole && !(-0x8000_0000_0000_0000 <= n < 0x8000_0000_0000_0000) {
                Value::Missing
            } else {
                Value::Int(n)
            },
            v => v,
        }
    }
}

/// The sum of the whole numbers above 0 among some values, or below it.
pub open spec fn signed_sum(values: Seq<Value>, above: bool) -> int
    decreases values.len(),
{
    if values.len() == 0 {
        0
    } else {
        signed_sum(values.drop_last(), above) + match values.last() {
            Value::Int(n) => if (above && n > 0) || (!above && n < 0) {
                n
            } else {
                0
            },
            _ => 0,
        }
    }
}

/// `SUM` as the engine adds whole numbers, one at a time with `Math.addExact`,
/// in an order it picks: a partial sum past a `long` is null with a warning,
/// even where the whole sum is one. So where some order passes it (those above
/// 0 together, or those below), the sum is null or the exact one (measured:
/// `SUM` of 9223372036854775807, 1 and -1 is null).
pub open spec fn is_sum(values: Seq<Value>, whole: bool, v: Value) -> bool {
    let exact = sum_of(values, whole);
    if whole && (signed_sum(values, true) > 0x7fff_ffff_ffff_ffff || signed_sum(values, false)
        < -0x8000_0000_0000_0000) {
        v == exact || v is Missing
    } else {
        v == exact
    }
}

/// `AVG`: their mean, a `double` (`Avg.java`).
pub open spec fn mean_of(values: Seq<Value>) -> Value {
    if values.len() == 0 {
        Value::Missing
    } else {
        mean(values)
    }
}

/// `VARIANCE`: that of the population, 0 of one value (`WelfordAlgorithm.java`).
pub open spec fn variance_of(values: Seq<Value>) -> Value {
    if values.len() == 0 {
        Value::Missing
    } else {
        variance(values, Over::Population, OfOne::Zero)
    }
}

/// `STD_DEV`: the root of the exact variance of the population, rounded once.
/// Elasticsearch's may differ in the last bit, as its `SUM` of doubles does: it
/// takes the root of a variance that it computed one value at a time.
pub open spec fn deviation_of(values: Seq<Value>) -> Value {
    if values.len() == 0 {
        Value::Missing
    } else {
        deviation(values, Over::Population, OfOne::Zero)
    }
}

/// Whether `v` is the least of these values, or the greatest.
pub open spec fn is_extreme(values: Seq<Value>, greatest: bool, v: Value) -> bool {
    if values.len() == 0 {
        v is Missing
    } else {
        exists|i: int|
            0 <= i < values.len() && v == #[trigger] values[i] && forall|j: int|
                0 <= j < values.len() ==> !(compared_values(#[trigger] values[j], v)
                    == if greatest {
                    Order::After
                } else {
                    Order::Before
                })
    }
}

/// `COUNT_DISTINCT`: "the approximate number of distinct values"
/// (`count_distinct.md`), counted by the hashes of the values (HyperLogLog++,
/// `HyperLogLogPlusPlus.java`). No value is 0, and one is 1. Up to its
/// precision, 3,000 where the query says none and never over 40,000, "counts
/// have been accurate up to the configured threshold. Although not
/// guaranteed": the exact number or what the engine answers, which values of one
/// hash can move (measured: 2,999 of 3,000 keywords `v1` to `v3000`, and 39,998
/// of 39,999 longs at precision 40,000). Past it an estimate, which is asked of
/// the engine.
pub open spec fn is_distinct(t: Told, values: Seq<Value>, precision: int, v: Value) -> bool {
    let found = different(values);
    let said = ask(t, "COUNT_DISTINCT"@, seq![Value::List(in_rank(found)), Value::Int(precision)]);
    if found.len() <= 1 {
        v == Value::Int(found.len() as int)
    } else if found.len() <= precision {
        v == Value::Int(found.len() as int) || v == said
    } else {
        v == said
    }
}

/// The precision a `COUNT_DISTINCT` is held to.
pub open spec fn precision_of(written: Value) -> int {
    match written {
        Value::Int(n) => if n > 40000 {
            40000
        } else {
            n
        },
        _ => 3000,
    }
}

/// Whether a `p` of `PERCENTILE` is out of range, a whole number or a fraction:
/// "`percentile < 0 || percentile > 100`" is an error, which gives null with a
/// warning (`MvPercentile.java`, `Percentile.java`). Measured: `PERCENTILE(1,
/// 100.5)`, `PERCENTILE([1,2,3], -0.5)` and `PERCENTILE(v, 100.5)` are null,
/// `PERCENTILE(1, 100)` is 1.0.
pub open spec fn past_percent(p: Value) -> bool {
    match p {
        Value::Int(n) => n < 0 || n > 100,
        Value::Real(r) => scaled(r) < 0 || scaled(r) > 100 * two_to(1074),
        _ => false,
    }
}

/// The value between the ranks around `p` of numbers in the order given: the exact
/// one of them as fractions, rounded once.
pub open spec fn between_ranks(values: Seq<Value>, p: Value) -> Value {
    let numbers = opentide_semantics::aggregate::summed(values);
    if numbers.len() == 0 {
        Value::Missing
    } else {
        opentide_semantics::aggregate::percentile(
            opentide_semantics::function::sorted(
                numbers,
                |x: Value, y: Value|
                    opentide_semantics::value::keys(
                        opentide_semantics::value::key(x),
                        opentide_semantics::value::key(y),
                    ),
            ),
            p,
            opentide_mir::Method::Linear,
        )
    }
}

/// `PERCENTILE` and `MEDIAN`: "usually" an estimate (a t-digest), null of no value
/// (`percentile.md`). A relation: `v` is the exact value between ranks of the values,
/// rounded once, or what the engine answers for them and `p`. The two differ for few
/// values in the last bits, as Elasticsearch interpolates in doubles (`PERCENTILE(d,
/// 90)` of -2.25 and 7.0 is 6.075000000000001 there, 6.075 exactly), and for many
/// by the t-digest's estimate.
pub open spec fn is_percentile(t: Told, values: Seq<Value>, p: Value, v: Value) -> bool {
    if values.len() == 0 || past_percent(p) {
        v == Value::Missing
    } else {
        ||| v == ask(t, "PERCENTILE"@, seq![Value::List(in_rank(values)), p])
        ||| exists|taken: Seq<Value>|
            taken.to_multiset() == values.to_multiset() && #[trigger] between_ranks(taken, p) == v
    }
}

/// Whether `v` holds the first `n` of the values in ascending or descending
/// order, with repeats (`top.md`).
pub open spec fn is_top(values: Seq<Value>, n: int, descending: bool, v: Value) -> bool {
    exists|arranged: Seq<Value>|
        {
            &&& #[trigger] reordered(values, arranged)
            &&& forall|i: int, j: int|
                0 <= i < j < arranged.len() ==> !(compared_values(
                    #[trigger] arranged[i],
                    #[trigger] arranged[j],
                ) == if descending {
                    Order::Before
                } else {
                    Order::After
                })
            &&& v == shaped(
                if 0 <= n < arranged.len() {
                    arranged.take(n)
                } else {
                    arranged
                },
            )
        }
}

/// Whether `v` holds `n` of the values, or all where there are fewer: "which
/// ones and in what order" the engine says (`sample.md`).
pub open spec fn is_sample(values: Seq<Value>, n: int, v: Value) -> bool {
    exists|places: Seq<int>|
        {
            &&& #[trigger] places.no_duplicates()
            &&& forall|i: int| 0 <= i < places.len() ==> 0 <= #[trigger] places[i] < values.len()
            &&& places.len() == if n < values.len() {
                n
            } else {
                values.len() as int
            }
            &&& v == shaped(places.map_values(|i: int| values[i]))
        }
}

/// The pairs that `FIRST` and `LAST` choose among: those of rows that have
/// something to be ordered by, or all where none has.
pub open spec fn choosable(pairs: Seq<(Value, Value)>) -> Seq<(Value, Value)> {
    let ordered = pairs.filter(|p: (Value, Value)| !(p.1 is Missing));
    if ordered.len() == 0 {
        pairs
    } else {
        ordered
    }
}

/// `FIRST` and `LAST`, of pairs of a row's value and what it is ordered by: the
/// whole value of a row with the least, or the greatest, a row that has nothing
/// to be ordered by only where none has (`X-AllValueByTimestampAggregator.java.st`).
pub open spec fn is_first(pairs: Seq<(Value, Value)>, last: bool, v: Value) -> bool {
    if pairs.len() == 0 {
        v is Missing
    } else {
        exists|i: int|
            0 <= i < choosable(pairs).len() && v == choosable(pairs)[i].0 && #[trigger] none_past(
                choosable(pairs),
                i,
                last,
            )
    }
}

/// Whether no row is ordered before the one at `i`, or for `LAST` after it.
pub open spec fn none_past(among: Seq<(Value, Value)>, i: int, last: bool) -> bool {
    forall|j: int|
        0 <= j < among.len() ==> !(compared_values((#[trigger] among[j]).1, among[i].1) == if last {
            Order::After
        } else {
            Order::Before
        })
}

/// The type of a `SUM`: of whole numbers a `long`.
pub open spec fn total_type(of: Ty) -> Ty {
    if whole_type(of) {
        Ty::Long
    } else {
        of
    }
}

/// What `TO_DOUBLE(p) / s` gives, `p` a sum of products of type `both` and `s` one of weights of
/// type `each`.
pub open spec fn weighed(q: Asked, p: Value, both: Ty, s: Value, each: Ty) -> Value {
    let row = row_with("to_double"@, total_type(both));
    operate(
        q,
        Sign::Over,
        of_row(q, row.0, row.1, seq![p]),
        Ty::Double,
        "?"@,
        s,
        total_type(each),
        "?"@,
    )
}

/// `WEIGHTED_AVG(x, w)`: the engine puts `SUM(x * w) / SUM(w)` in its place, a quotient of
/// `double`s (`surrogate` of `WeightedAvg.java`). So each product is what `*` gives: null where
/// either is null or a list, and past the type of the two. Measured on 9.5.6: of the `integer`s
/// 2000000000 with weight 2 and 10 with weight 1 it is 3.33, the first product being null.
pub open spec fn is_weighted(
    t: Told,
    cols: Columns,
    x: Expr,
    w: Expr,
    rows: Seq<Record>,
    v: Value,
) -> bool {
    let (of, each) = (type_of(cols, x), type_of(cols, w));
    let both = joined_type(of, each);
    let products = rows.map_values(
        |r: Record|
            unsigned_floor(
                written_unsigned(x) || written_unsigned(w),
                operate(
                    asked(t, cols, r),
                    Sign::Times,
                    on(t, cols, r, x),
                    of,
                    operand_name(cols, x),
                    on(t, cols, r, w),
                    each,
                    operand_name(cols, w),
                ),
            ),
    );
    let weights = rows.map_values(|r: Record| on(t, cols, r, w));
    exists|p: Value, s: Value|
        {
            &&& is_sum(read_values(products), whole_type(both), p)
            &&& is_sum(read_values(weights), whole_type(each), s)
            &&& v == #[trigger] weighed(asked(t, cols, Seq::empty()), p, both, s, each)
        }
}

/// Whether the engine folds an expression before it plans the `STATS`: it reads nothing
/// of the row, and calls none of the functions that the engine puts another in the place
/// of only later (measured: `WEIGHTED_AVG(v, 2)`, `(v, "2"::long)` and `(v, ABS(2))` are
/// the mean, while `(v, TO_LONG(2))` adds the weight of a row without `v` too).
pub open spec fn is_folded(of: Expr) -> bool {
    row_free(of) && everywhere(
        of,
        |e: Expr|
            !(e.says matches Says::Call(c) && (c.name@ == "to_integer"@ || c.name@ == "to_long"@
                || c.name@ == "to_ip"@ || c.name@ == "clamp"@)),
    )
}

/// The value of what reads no row.
pub open spec fn constant(t: Told, of: Expr) -> Value {
    one(on(t, closed(Map::empty()), Seq::empty(), of))
}

/// Whether an aggregate of a constant is that function of the constant's own
/// values, whatever rows there are (`SubstituteSurrogateAggregations.java`):
/// `COUNT_DISTINCT` is the number of its different values
/// (`CountDistinct.java`, `MvCount(MvDedupe(field))`, 0 of a null), and `TOP`
/// of one value is `MIN` or `MAX`, whose surrogate is `MV_MIN` or `MV_MAX`,
/// where [`top_of_one`] (`Top.java`). Measured over no rows: `COUNT_DISTINCT(5)`
/// is 1, `COUNT_DISTINCT([1,1,2])` 2, `TOP(5, 1)` 5 and `TOP([3,1,2], 1,
/// "DESC")` 3.
pub open spec fn folds(t: Told, name: Text, c: Call) -> bool {
    ||| name == "avg"@ || name == "min"@ || name == "max"@ || name == "median"@
    ||| name == "percentile"@ || name == "weighted_avg"@ || name == "median_absolute_deviation"@
    ||| name == "count_distinct"@
    ||| name == "top"@ && top_of_one(t, c)
}

/// Whether a `TOP` stands for `MIN` or `MAX`: "`orderField() instanceof
/// Literal && limitField() instanceof Literal && limitValue() == 1 &&
/// outputField() == null`" (`Top.java`). The limit is the number 1 as it is
/// written, the order a text as it is written or none, and there is no output
/// field. Measured: `TOP(5, 1, "asc")` is 5 over 4 rows, and `TOP(5, 1 + 0)`,
/// `TOP(5, 1::integer)` and `TOP(5, 1, "asc", id)` are null and empty their
/// `STATS` ([`empties`]).
pub open spec fn top_of_one(t: Told, c: Call) -> bool {
    &&& c.args@.len() == 2 || (c.args@.len() == 3 && c.args@[2].says is Text)
    &&& c.args@[1].says is Number
    &&& constant(t, c.args@[1]) == Value::Int(1)
}

/// Whether the order a `TOP` writes is descending: "desc" in any case.
pub open spec fn top_descending(order: Value) -> bool {
    order matches Value::Str(s) && fold(Case::Ascii, s) == "desc"@
}

/// Such an aggregate of the constant's values, `p` its second argument and
/// `third` its third.
pub open spec fn folded(
    t: Told,
    name: Text,
    values: Seq<Value>,
    p: Value,
    third: Value,
    v: Value,
) -> bool {
    if name == "min"@ {
        is_extreme(values, false, v)
    } else if name == "max"@ {
        is_extreme(values, true, v)
    } else if name == "top"@ {
        is_extreme(values, top_descending(third), v)
    } else if name == "count_distinct"@ {
        v == Value::Int(different(values).len() as int)
    } else if values.len() == 0 {
        v is Missing
    } else if name == "median"@ {
        v == percentile(in_rank(values), Value::Int(50), Method::Linear)
    } else if name == "percentile"@ {
        v == if past_percent(p) {
            Value::Missing
        } else {
            percentile(in_rank(values), p, Method::Linear)
        }
    } else if name == "median_absolute_deviation"@ {
        v == ask(t, "MEDIAN_ABSOLUTE_DEVIATION"@, seq![Value::List(in_rank(values))])
    } else {
        v == mean_of(values)
    }
}

/// The argument of a call at `i`, as it reads each row.
pub open spec fn column_of_rows(t: Told, cols: Columns, c: Call, i: int, rows: Seq<Record>) -> Seq<
    Value,
> {
    rows.map_values(|r: Record| on(t, cols, r, c.args@[i]))
}

/// Each row's value beside what it is ordered by.
pub open spec fn ordered_pairs(
    t: Told,
    cols: Columns,
    of: Expr,
    by: spec_fn(Record) -> Value,
    last: bool,
    rows: Seq<Record>,
) -> Seq<(Value, Value)> {
    rows.map_values(
        |r: Record|
            (
                on(t, cols, r, of),
                extreme(listed(one(by(r))).map_values(|x: Value| as_sorted(x)), last),
            ),
    )
}

/// What an aggregate that has no meaning here is asked with: what its arguments
/// give on each row, the rows in the order of those.
pub open spec fn asked_of_rows(
    t: Told,
    cols: Columns,
    c: Call,
    rows: Seq<Record>,
    v: Value,
) -> bool {
    v == ask(
        t,
        upper(c.name@),
        seq![
            Value::List(
                in_rank(
                    rows.map_values(
                        |r: Record| Value::List(c.args@.map_values(|a: Expr| on(t, cols, r, a))),
                    ),
                ),
            ),
        ],
    )
}

/// What an aggregate says of some rows, those its `WHERE` keeps. The page of
/// each function, under `functions-operators/aggregation-functions`.
pub open spec fn aggregate_is(
    t: Told,
    cols: Columns,
    c: Call,
    rows: Seq<Record>,
    v: Value,
) -> bool {
    let name = c.name@;
    let n = c.args@.len();
    if n == 0 || (name == "count"@ && c.args@[0].says is Star) {
        by_rows(t, cols, c, rows, v)
    } else {
        let x = c.args@[0];
        let second_arg = if n > 1 {
            constant(t, c.args@[1])
        } else {
            Value::Missing
        };
        let third_arg = if n > 2 {
            constant(t, c.args@[2])
        } else {
            Value::Missing
        };
        let own = read_values(seq![constant(t, x)]);
        let is_folded = if folds(t, name, c) {
            folded(t, name, own, second_arg, third_arg, v)
        } else {
            // "The sum of the constant, times the number of rows."
            v == if own.len() == 0 {
                Value::Missing
            } else {
                arithmetic(Operation::Multiply, total(own), Value::Int(rows.len() as int))
            }
        };
        if row_free(x) && (folds(t, name, c) || name == "sum"@) {
            if moved_to_eval(x) {
                is_folded || by_rows(t, cols, c, rows, v)
            } else {
                is_folded
            }
        } else {
            by_rows(t, cols, c, rows, v)
        }
    }
}

/// Whether the engine may put a constant in an `EVAL` of its own before it
/// plans the `STATS`, and then compute the aggregate over that column row by
/// row: a constant that is neither a [`typed_constant`] nor a [`null_constant`],
/// as a call (`ReplaceAggregateNestedExpressionWithEval.java`). Measured over no
/// rows: `COUNT_DISTINCT(TO_LONG("5"))` is 0, `MIN`, `MEDIAN`, `AVG` and `SUM`
/// of it null, as `TOP(TO_LONG("5"), 1)`, `PERCENTILE`, `WEIGHTED_AVG` and
/// `MEDIAN_ABSOLUTE_DEVIATION` of it, and `COUNT_DISTINCT(TO_INTEGER("5"))`
/// 0; `COUNT_DISTINCT(ABS(-5))` is 1 and `MIN(ABS(-5))` 5, folded. Which calls
/// are kept in the `EVAL` is the engine's, so either is allowed.
pub open spec fn moved_to_eval(x: Expr) -> bool {
    !typed_constant(x) && !null_constant(x)
}

/// What an aggregate of some rows gives, read row by row: its argument on each
/// row, also where that argument reads no row.
pub open spec fn by_rows(t: Told, cols: Columns, c: Call, rows: Seq<Record>, v: Value) -> bool {
    let name = c.name@;
    let n = c.args@.len();
    if name == "count"@ && (n == 0 || c.args@[0].says is Star) {
        // `COUNT(*)` counts rows.
        v == Value::Int(rows.len() as int)
    } else if n == 0 {
        asked_of_rows(t, cols, c, rows, v)
    } else {
        let x = c.args@[0];
        let each = column_of_rows(t, cols, c, 0, rows);
        let values = read_values(each);
        let second_arg = if n > 1 {
            constant(t, c.args@[1])
        } else {
            Value::Missing
        };
        let third_arg = if n > 2 {
            constant(t, c.args@[2])
        } else {
            Value::Missing
        };
        if name == "count"@ {
            v == Value::Int(values.len() as int)
        } else if name == "present"@ {
            v == Value::Bool(values.len() > 0)
        } else if name == "absent"@ {
            v == Value::Bool(values.len() == 0)
        } else if name == "sum"@ {
            is_sum(values, whole_type(type_of(cols, x)), v)
        } else if name == "avg"@ {
            v == mean_of(values)
        } else if name == "std_dev"@ && n == 1 {
            v == deviation_of(values)
        } else if name == "variance"@ && n == 1 {
            v == variance_of(values)
        } else if name == "count_distinct"@ {
            is_distinct(t, values, precision_of(second_arg), v)
        } else if name == "median"@ {
            is_percentile(t, values, Value::Int(50), v)
        } else if name == "percentile"@ && n == 2 {
            is_percentile(t, values, second_arg, v)
        } else if name == "median_absolute_deviation"@ {
            v == if values.len() == 0 {
                Value::Missing
            } else {
                ask(t, "MEDIAN_ABSOLUTE_DEVIATION"@, seq![Value::List(in_rank(values))])
            }
        } else if name == "min"@ || name == "max"@ {
            if asks_order(t, cols, x) && values.len() > 0 {
                v == ask(t, upper(name), seq![Value::List(in_rank(values))])
            } else {
                is_extreme(values, name == "max"@, v)
            }
        } else if name == "values"@ {
            in_any_order(different(values), v)
        } else if name == "sample"@ && n == 2 && second_arg is Int {
            is_sample(values, second_arg->Int_0, v)
        } else if name == "top"@ && (n == 2 || n == 3) && second_arg is Int {
            is_top(values, second_arg->Int_0, top_descending(third_arg), v)
        } else if (name == "first"@ || name == "last"@) && n == 2 {
            let by = |r: Record| on(t, cols, r, c.args@[1]);
            is_first(ordered_pairs(t, cols, x, by, name == "last"@, rows), name == "last"@, v)
        } else if (name == "earliest"@ || name == "latest"@) && n == 1 {
            let by = |r: Record| value_at(r, stored(cols, "@timestamp"@));
            is_first(ordered_pairs(t, cols, x, by, name == "latest"@, rows), name == "latest"@, v)
        } else if name == "weighted_avg"@ && n == 2 {
            if is_folded(c.args@[1]) {
                // One weight for every row leaves the mean.
                v == mean_of(values)
            } else {
                is_weighted(t, cols, x, c.args@[1], rows, v)
            }
        } else {
            asked_of_rows(t, cols, c, rows, v)
        }
    }
}

/// What a call of an aggregate says of some rows.
pub open spec fn call_is(t: Told, cols: Columns, of: Expr, rows: Seq<Record>, v: Value) -> bool {
    match of.says {
        Says::Call(c) => aggregate_is(t, cols, c, rows, v),
        _ => false,
    }
}

// Expressions over aggregates ----------------------------------------------------
/// Whether an expression is a call of an aggregate.
pub open spec fn is_aggregate_call(of: Expr) -> bool {
    of.says matches Says::Call(c) && c.kind is Aggregate
}

/// Whether `a` is `of` or a part of it.
pub open spec fn within(a: Expr, of: Expr) -> bool
    decreases of,
{
    a == of || match of.says {
        Says::Minus(x) => within(a, *x),
        Says::Cast(x, _) => within(a, *x),
        Says::Not(x) => within(a, *x),
        Says::IsNull(x, _) => within(a, *x),
        Says::Chain(first, rest) => within(a, *first) || exists|i: int|
            0 <= i < rest@.len() && within(a, (#[trigger] rest@[i]).1),
        Says::Call(c) => exists|i: int| 0 <= i < c.args@.len() && within(a, #[trigger] c.args@[i]),
        Says::All(parts) => exists|i: int| 0 <= i < parts@.len() && within(a, #[trigger] parts@[i]),
        Says::Any(parts) => exists|i: int| 0 <= i < parts@.len() && within(a, #[trigger] parts@[i]),
        Says::Compare(_, left, right) => within(a, *left) || within(a, *right),
        Says::In(x, _, values) => within(a, *x) || exists|i: int|
            0 <= i < values@.len() && within(a, #[trigger] values@[i]),
        Says::List(items) => exists|i: int|
            0 <= i < items@.len() && within(a, (#[trigger] items@[i]).1),
        Says::InTuples(operands, _) => exists|i: int|
            0 <= i < operands@.len() && within(a, #[trigger] operands@[i]),
        Says::Like(like) => within(a, *like.of),
        Says::Match(field, asked) => within(a, *field) || within(a, *asked),
        _ => false,
    }
}

/// Whether a call of an aggregate is in an expression.
pub open spec fn has_aggregate(of: Expr) -> bool {
    exists|a: Expr| #[trigger] within(a, of) && is_aggregate_call(a)
}

/// The type an aggregate gives.
pub open spec fn aggregate_type(cols: Columns, c: Call) -> Ty {
    let name = c.name@;
    let first = if c.args@.len() > 0 {
        type_of(cols, c.args@[0])
    } else {
        Ty::Unknown
    };
    if name == "count"@ || name == "count_distinct"@ {
        Ty::Long
    } else if name == "weighted_avg"@ && c.args@.len() == 2 && !is_folded(c.args@[1]) {
        // That of `TO_DOUBLE(…) / SUM(w)`: a `double` of a number, and the engine takes no other.
        joined_type(Ty::Double, total_type(type_of(cols, c.args@[1])))
    } else if name == "avg"@ || name == "median"@ || name == "percentile"@ || name == "std_dev"@
        || name == "variance"@ || name == "weighted_avg"@ || name == "median_absolute_deviation"@ {
        Ty::Double
    } else if name == "sum"@ {
        if whole_type(first) {
            Ty::Long
        } else {
            first
        }
    } else if name == "present"@ || name == "absent"@ {
        Ty::Bool
    } else if name == "min"@ || name == "max"@ || name == "first"@ || name == "last"@ || name
        == "earliest"@ || name == "latest"@ || name == "top"@ || name == "values"@ || name
        == "sample"@ {
        first
    } else {
        Ty::Unknown
    }
}

/// Whether an aggregate never gives a list.
pub open spec fn aggregate_single(cols: Columns, c: Call) -> bool {
    let name = c.name@;
    ||| name == "count"@ || name == "count_distinct"@ || name == "sum"@ || name == "avg"@
    ||| name == "median"@ || name == "percentile"@ || name == "std_dev"@ || name == "variance"@
    ||| name == "weighted_avg"@ || name == "median_absolute_deviation"@ || name == "present"@
    ||| name == "absent"@ || name == "min"@ || name == "max"@
    ||| (name == "first"@ || name == "last"@ || name == "earliest"@ || name == "latest"@)
        && c.args@.len() > 0 && single(cols, c.args@[0])
    ||| name == "top"@ && (c.args@.len() == 2 || c.args@.len() == 3) && writes_one(c.args@[1])
}

/// Whether an expression is the number 1 as it is written: a `TOP` of one value gives no list.
pub open spec fn writes_one(of: Expr) -> bool {
    of.says matches Says::Number(s) && super::meaning::written_number(s@, false) == Value::Int(1)
}

/// The type of an expression over aggregates.
pub open spec fn over_type(cols: Columns, of: Expr) -> Ty
    decreases of, 1nat, 0nat,
{
    match of.says {
        Says::Call(c) => if c.kind is Aggregate {
            aggregate_type(cols, c)
        } else {
            call_of(c.name@, over_types(cols, of, c.args@.len()))
        },
        Says::Chain(first, rest) => over_chain_type(cols, of, rest@.len()),
        Says::Cast(x, name) => cast_type(name@, over_type(cols, *x)),
        Says::Minus(x) => over_type(cols, *x),
        _ => type_of(cols, of),
    }
}

/// The types of the first `n` arguments of a call.
pub open spec fn over_types(cols: Columns, of: Expr, n: nat) -> Seq<Ty>
    decreases of, 0nat, n,
{
    match of.says {
        Says::Call(c) => if n == 0 || n > c.args@.len() {
            Seq::empty()
        } else {
            over_types(cols, of, (n - 1) as nat).push(over_type(cols, c.args@[n - 1]))
        },
        _ => Seq::empty(),
    }
}

/// The type of the first `n` steps of a chain of arithmetic.
pub open spec fn over_chain_type(cols: Columns, of: Expr, n: nat) -> Ty
    decreases of, 0nat, n,
{
    match of.says {
        Says::Chain(first, rest) => if n == 0 || n > rest@.len() {
            over_type(cols, *first)
        } else {
            joined_type(over_chain_type(cols, of, (n - 1) as nat), over_type(cols, rest@[n - 1].1))
        },
        _ => Ty::Unknown,
    }
}

/// The name of the key that an expression is written as, the last of them.
pub open spec fn key_written(t: Told, keys_of: Seq<Field>, of: Expr) -> Option<Text>
    decreases keys_of.len(),
{
    if keys_of.len() == 0 {
        None
    } else if source_at(t.text, of.at) == source_at(t.text, keys_of.last().value.at) {
        title(t, keys_of.last())
    } else {
        key_written(t, keys_of.drop_last(), of)
    }
}

/// What an expression of `STATS` gives: `said` is what each call of an
/// aggregate in it says, `row` holds the group's key, and an expression that is
/// written as a key is that key (`stats-by.md`). What reads no aggregate is
/// [`value`].
pub open spec fn over_value(
    t: Told,
    cols: Columns,
    row: Record,
    keys_of: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    of: Expr,
) -> Value
    decreases of, 2nat, 0nat,
{
    let q = asked(t, cols, row);
    match key_written(t, keys_of, of) {
        Some(name) => one(value_at(row, stored(cols, name))),
        None => if is_aggregate_call(of) {
            said(of)
        } else if !has_aggregate(of) {
            value(q, of)
        } else {
            match of.says {
                Says::Minus(x) => negated(
                    q,
                    over_type(cols, *x),
                    over_value(t, cols, row, keys_of, said, *x),
                ),
                Says::Cast(x, name) => cast_of(
                    q,
                    of,
                    name@,
                    over_type(cols, *x),
                    over_value(t, cols, row, keys_of, said, *x),
                ),
                Says::Chain(first, rest) => over_chain(
                    t,
                    cols,
                    row,
                    keys_of,
                    said,
                    of,
                    rest@.len(),
                ),
                Says::Call(c) => if c.name@ == "case"@ {
                    over_case(t, cols, row, keys_of, said, of, 0)
                } else {
                    called(
                        q,
                        c,
                        over_args(t, cols, row, keys_of, said, of, c.args@.len()),
                        over_types(cols, of, c.args@.len()),
                        argument_ids(q, c),
                    )
                },
                Says::All(parts) => as_value(
                    all(
                        over_args(t, cols, row, keys_of, said, of, parts@.len()).map_values(
                            |v: Value| as_truth(v),
                        ),
                    ),
                ),
                Says::Any(parts) => as_value(
                    any(
                        over_args(t, cols, row, keys_of, said, of, parts@.len()).map_values(
                            |v: Value| as_truth(v),
                        ),
                    ),
                ),
                Says::Compare(op, left, right) => as_value(
                    if is_casing(*left) || is_casing(*right) {
                        comparison(
                            q,
                            op,
                            *left,
                            *right,
                            over_value(t, cols, row, keys_of, said, *left),
                            over_value(t, cols, row, keys_of, said, *right),
                            uncased(q, *left),
                            uncased(q, *right),
                        )
                    } else {
                        negate_if(
                            op is Ne,
                            compared(
                                q,
                                op,
                                over_value(t, cols, row, keys_of, said, *left),
                                over_type(cols, *left),
                                text_literal(*left),
                                over_value(t, cols, row, keys_of, said, *right),
                                over_type(cols, *right),
                                text_literal(*right),
                                order_id(q, *left, *right),
                            ),
                        )
                    },
                ),
                Says::Not(x) => as_value(
                    not(as_truth(over_value(t, cols, row, keys_of, said, *x))),
                ),
                Says::IsNull(x, is_not) => Value::Bool(
                    !(over_value(t, cols, row, keys_of, said, *x) is Missing) == is_not,
                ),
                _ => opaque(q, of),
            }
        },
    }
}

/// The first `n` steps of a chain of arithmetic over aggregates.
pub open spec fn over_chain(
    t: Told,
    cols: Columns,
    row: Record,
    keys_of: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    of: Expr,
    n: nat,
) -> Value
    decreases of, 1nat, n,
{
    match of.says {
        Says::Chain(first, rest) => if n == 0 || n > rest@.len() {
            over_value(t, cols, row, keys_of, said, *first)
        } else {
            let before = (n - 1) as nat;
            let next = rest@[n - 1].1;
            operate(
                asked(t, cols, row),
                rest@[n - 1].0,
                over_chain(t, cols, row, keys_of, said, of, before),
                over_chain_type(cols, of, before),
                "?"@,
                over_value(t, cols, row, keys_of, said, next),
                over_type(cols, next),
                operand_name(cols, next),
            )
        },
        _ => Value::Missing,
    }
}

/// The values of the first `n` parts of a call, an `AND` or an `OR` over
/// aggregates.
pub open spec fn over_args(
    t: Told,
    cols: Columns,
    row: Record,
    keys_of: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    of: Expr,
    n: nat,
) -> Seq<Value>
    decreases of, 1nat, n,
{
    match of.says {
        Says::Call(c) => if n == 0 || n > c.args@.len() {
            Seq::empty()
        } else {
            over_args(t, cols, row, keys_of, said, of, (n - 1) as nat).push(
                over_value(t, cols, row, keys_of, said, c.args@[n - 1]),
            )
        },
        Says::All(parts) => if n == 0 || n > parts@.len() {
            Seq::empty()
        } else {
            over_args(t, cols, row, keys_of, said, of, (n - 1) as nat).push(
                over_value(t, cols, row, keys_of, said, parts@[n - 1]),
            )
        },
        Says::Any(parts) => if n == 0 || n > parts@.len() {
            Seq::empty()
        } else {
            over_args(t, cols, row, keys_of, said, of, (n - 1) as nat).push(
                over_value(t, cols, row, keys_of, said, parts@[n - 1]),
            )
        },
        _ => Seq::empty(),
    }
}

/// `CASE` over aggregates from the argument at `i` on, as `case_from` has it.
pub open spec fn over_case(
    t: Told,
    cols: Columns,
    row: Record,
    keys_of: Seq<Field>,
    said: spec_fn(Expr) -> Value,
    of: Expr,
    i: nat,
) -> Value
    decreases
            of,
            1nat,
            (match of.says {
                Says::Call(c) => c.args@.len() - i,
                _ => 0int,
            }),
{
    match of.says {
        Says::Call(c) => if i >= c.args@.len() {
            Value::Missing
        } else if i == c.args@.len() - 1 {
            case_value(
                over_type(cols, of),
                over_value(t, cols, row, keys_of, said, c.args@[i as int]),
            )
        } else if as_truth(over_value(t, cols, row, keys_of, said, c.args@[i as int])) is True {
            case_value(
                over_type(cols, of),
                over_value(t, cols, row, keys_of, said, c.args@[i as int + 1]),
            )
        } else {
            over_case(t, cols, row, keys_of, said, of, i + 2)
        },
        _ => Value::Missing,
    }
}

// STATS and INLINE STATS -----------------------------------------------------------
/// The fields that are not shadowed: "of two of one name the last wins"
/// (`RemoveStatsOverride.java`).
pub open spec fn last_named(t: Told, fields: Seq<Field>) -> Seq<Field>
    decreases fields.len(),
{
    if fields.len() == 0 {
        fields
    } else {
        let name = title(t, fields.last());
        last_named(t, fields.drop_last()).filter(|f: Field| title(t, f) != name).push(fields.last())
    }
}

/// The aggregates of a `STATS`: those no key has the name of.
pub open spec fn given_fields(t: Told, gives: Seq<Field>, by: Seq<Field>) -> Seq<Field> {
    last_named(t, gives).filter(
        |g: Field| !exists|k: int| 0 <= k < by.len() && title(t, #[trigger] by[k]) == title(t, g),
    )
}

/// What a key gives on a row. `CATEGORIZE` puts the values of all rows into
/// groups, so the engine is asked of one beside them all (`categorize.md`).
pub open spec fn key_term(t: Told, cols: Columns, rows: Table, of: Expr, row: Record) -> Value {
    match of.says {
        Says::Call(c) => if c.name@ == "categorize"@ && c.args@.len() > 0 {
            ask(
                t,
                "CATEGORIZE"@,
                seq![
                    on(t, cols, row, c.args@[0]),
                    Value::List(
                        in_rank(column_of_rows(t, cols, c, 0, rows.map_values(|r: Tuple| r.row))),
                    ),
                ],
            )
        } else {
            on(t, cols, row, of)
        },
        _ => on(t, cols, row, of),
    }
}

/// The keys of a row: "a row is in the group of each value" of a list, for
/// several keys each way to take one of each, and a null is a key of its own
/// (`stats-by.md`).
pub open spec fn row_keys_of(
    t: Told,
    cols: Columns,
    rows: Table,
    by: Seq<Field>,
    row: Record,
) -> Seq<Seq<Value>> {
    keys_in(
        MissingKey::Same,
        ListKey::Each,
        by.map_values(|f: Field| key_term(t, cols, rows, f.value, row)),
    )
}

/// Whether an expression is what the engine holds as a literal when it plans a
/// `STATS`, of a type that is not `null`: a literal but `null`, a list, `-` before
/// a number, a cast, a comparison or arithmetic of such literals (arithmetic
/// with one that is not `null`). The engine folds these
/// (`ConstantFolding.java`) and the plan of the data nodes is dropped
/// (measured: `-5`, `[1, 2]`, `"a"`, `true`, `5 + 1`, `null + 1`, `5::double`,
/// `"5"::long`, `null::long`, `1 == 1`, `"a" == "a"`).
pub open spec fn typed_constant(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Number(_) | Says::Text(Some(_)) | Says::Bool(_) => true,
        Says::List(items) => items@.len() > 0 && forall|i: int|
            0 <= i < items@.len() ==> plain_literal((#[trigger] items@[i]).1),
        Says::Minus(x) => x.says is Number,
        Says::Cast(x, _) => plain_literal(*x) || x.says is Null,
        Says::Compare(_, a, b) => plain_literal(*a) && plain_literal(*b),
        Says::Chain(first, rest) => {
            &&& plain_literal(*first) || first.says is Null
            &&& forall|i: int|
                0 <= i < rest@.len() ==> plain_literal((#[trigger] rest@[i]).1)
                    || rest@[i].1.says is Null
            &&& (plain_literal(*first) || exists|i: int|
                0 <= i < rest@.len() && plain_literal(#[trigger] rest@[i].1))
        },
        _ => false,
    }
}

/// A number, a text or a boolean as it is written.
pub open spec fn plain_literal(of: Expr) -> bool {
    match of.says {
        Says::Number(_) | Says::Bool(_) => true,
        Says::Text(Some(_)) => true,
        _ => false,
    }
}

/// Whether an expression is a constant of the type `null`: `null`, `-null`, or
/// arithmetic of nulls alone. An aggregate of one is its null value, and the
/// rows stay (`ReplaceStatsFilteredOrNullAggWithEval.java`: the field's type
/// `isNull`; measured: `VALUES(-null)`, `VALUES(null + null)` and
/// `PRESENT(-null)` keep the 4 rows).
pub open spec fn null_constant(of: Expr) -> bool {
    match of.says {
        Says::Null => true,
        Says::Minus(x) => x.says is Null,
        Says::Chain(first, rest) => first.says is Null && forall|i: int|
            0 <= i < rest@.len() ==> (#[trigger] rest@[i]).1.says is Null,
        _ => false,
    }
}

/// Whether an aggregate has nothing to stand for it when it is of a constant:
/// it is computed row by row, and of a literal it is not (`AbstractPhysicalOperationProviders.java`:
/// "Only count can now support literals - all the other aggs should be
/// optimized away"). `TOP` is so unless [`top_of_one`].
pub open spec fn unfolded(t: Told, c: Call) -> bool {
    let name = c.name@;
    ||| name == "present"@ || name == "absent"@ || name == "values"@
    ||| name == "sample"@ || name == "first"@ || name == "last"@
    ||| name == "earliest"@ || name == "latest"@ || name == "std_dev"@
    ||| name == "variance"@ || name == "st_centroid_agg"@ || name == "st_extent_agg"@
    ||| name == "top"@ && !top_of_one(t, c)
}

/// Whether an aggregate empties its `STATS`: a fault of Elasticsearch 9.5.6. An
/// aggregate that is [`unfolded`], of a [`typed_constant`], makes every
/// aggregate of its `STATS` without `BY` be computed over no rows (measured over
/// 4 rows: `STATS c = COUNT(*), x = VALUES(5)` gives `c` 0, and so do
/// `PRESENT(5)`, `ABSENT(5)`, `TOP(5, 2)`, `TOP(5, 1 + 0)`, `TOP(5, 1, "asc",
/// id)`, `SAMPLE(5, 2)`, `FIRST(5, id)`, `LAST(5, id)`, `EARLIEST(5)`,
/// `LATEST(5)`, `STD_DEV(5)`, `VARIANCE(5)`, also inside `MV_COUNT(…)`, beside a
/// `WHERE` of its own and in `INLINE STATS`; not `VALUES(null)`, `FIRST(v, 5)`,
/// `TOP(5, 1)` or the aggregates that [`folds`] has, nor `SUM`, `COUNT`). With
/// `BY`, after `ROW`, `LIMIT` or `FORK` and in a second `STATS`, the engine
/// refuses it.
pub open spec fn empties(t: Told, of: Expr) -> bool {
    match of.says {
        Says::Call(c) => {
            &&& c.kind is Aggregate
            &&& c.args@.len() > 0 && typed_constant(c.args@[0])
            &&& unfolded(t, c)
        },
        _ => false,
    }
}

/// Whether an aggregate may empty its `STATS`, as [`empties`] says, and may not:
/// one that is [`unfolded`], of a call or another expression that reads no row
/// and is neither a [`typed_constant`] nor a [`null_constant`]. Which calls the
/// engine folds before it plans the `STATS` is its own: measured, `ABS(-5)`,
/// `TO_STRING(null)`, `TO_DOUBLE("5")`, `NOW()`, `CASE(false, 1)` and
/// `TO_GEOPOINT("POINT(1 2)")` empty it, and `TO_LONG("5")`, `TO_INTEGER("5")`,
/// `TO_IP("1.1.1.1")`, `TO_LONG(null)`, `ABS(null)` and `COALESCE(null, null)`
/// do not, the engine having put them in an `EVAL` of their own
/// (`ReplaceAggregateNestedExpressionWithEval.java`).
pub open spec fn may_empty(t: Told, of: Expr) -> bool {
    match of.says {
        Says::Call(c) => {
            &&& c.kind is Aggregate
            &&& c.args@.len() > 0 && row_free(c.args@[0])
            &&& !typed_constant(c.args@[0]) && !null_constant(c.args@[0])
            &&& unfolded(t, c)
        },
        _ => false,
    }
}

/// Whether one of the fields of a `STATS` has an aggregate that [`empties`] it.
pub open spec fn over_constant(t: Told, gives: Seq<Field>) -> bool {
    exists|i: int, a: Expr|
        0 <= i < gives.len() && within(a, (#[trigger] gives[i]).value) && #[trigger] empties(t, a)
}

/// Whether one of the fields of a `STATS` has an aggregate that [`may_empty`] it.
pub open spec fn maybe_over_constant(t: Told, gives: Seq<Field>) -> bool {
    exists|i: int, a: Expr|
        0 <= i < gives.len() && within(a, (#[trigger] gives[i]).value) && #[trigger] may_empty(t, a)
}

/// The groups of a `STATS`: by key, and without `BY` one of all rows, also of
/// none, or of none where [`over_constant`], and of all or none where
/// [`maybe_over_constant`].
pub open spec fn stats_groups(
    t: Told,
    cols: Columns,
    rows: Table,
    by: Seq<Field>,
    gives: Seq<Field>,
    groups: Seq<Group>,
) -> bool {
    if by.len() == 0 {
        let all = seq![Group { values: Seq::empty(), rows: Seq::new(rows.len(), |i: int| i) }];
        let none = seq![Group { values: Seq::empty(), rows: Seq::empty() }];
        if over_constant(t, gives) {
            groups == none
        } else if maybe_over_constant(t, gives) {
            groups == all || groups == none
        } else {
            groups == all
        }
    } else {
        is_grouped(rows, |r: Record| row_keys_of(t, cols, rows, by, r), groups)
    }
}

/// A row with each of these values under its name.
pub open spec fn put_all(row: Record, names: Seq<Text>, values: Seq<Value>) -> Record
    decreases names.len(),
{
    if names.len() == 0 || values.len() == 0 {
        row
    } else {
        put(
            put_all(row, names.drop_last(), values.drop_last()),
            doubled(names.last()),
            values.last(),
        )
    }
}

/// The names of some fields.
pub open spec fn titles(t: Told, fields: Seq<Field>) -> Seq<Text> {
    fields.map_values(
        |f: Field|
            match title(t, f) {
                Some(name) => name,
                None => Seq::empty(),
            },
    )
}

/// The columns of the keys, those of a `STATS` alone. Where `grouped`, as in
/// what a `STATS` gives, a key is one value of each group; else, as on each row
/// of an `INLINE STATS` and inside the aggregates, it is the row's own value,
/// which may be a list (measured: `INLINE STATS … BY k` keeps `k` `["a","b"]`).
pub open spec fn key_columns(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    grouped: bool,
    to: Columns,
) -> Columns
    decreases by.len(),
{
    if by.len() == 0 {
        to
    } else {
        let before = key_columns(t, cols, by.drop_last(), grouped, to);
        let f = by.last();
        match title(t, f) {
            Some(name) => Columns {
                known: before.known.insert(
                    name,
                    column_of(name, type_of(cols, f.value), grouped || single(cols, f.value)),
                ),
                ..before
            },
            None => before,
        }
    }
}

/// Whether every key never holds a list, so that a row is in one group.
pub open spec fn single_keys(cols: Columns, by: Seq<Field>) -> bool {
    forall|k: int| 0 <= k < by.len() ==> single(cols, (#[trigger] by[k]).value)
}

/// Whether what a field of a `STATS` gives is never a list: an aggregate that
/// never is, or arithmetic of what one gives, which of a list is null. A call of
/// a function over aggregates may give one (measured: `MV_APPEND(MIN(v),
/// MAX(v))` is `[10, 40]`).
pub open spec fn over_single(cols: Columns, of: Expr) -> bool {
    match of.says {
        Says::Call(c) => c.kind is Aggregate && aggregate_single(cols, c),
        Says::Chain(_, _) => true,
        Says::Minus(_) => true,
        _ => false,
    }
}

/// The columns once the aggregates are added. Where a row is not `alone` in its
/// group, as a row of an `INLINE STATS` whose key is a list, it has the value of
/// each of its groups: a list (measured: `c` `[3, 1]`).
pub open spec fn given_columns(
    t: Told,
    cols: Columns,
    gives: Seq<Field>,
    alone: bool,
    to: Columns,
) -> Columns
    decreases gives.len(),
{
    if gives.len() == 0 {
        to
    } else {
        let before = given_columns(t, cols, gives.drop_last(), alone, to);
        let f = gives.last();
        let one_value = alone && over_single(cols, f.value);
        match title(t, f) {
            Some(name) => Columns {
                known: before.known.insert(
                    name,
                    column_of(name, over_type(cols, f.value), one_value),
                ),
                ..before
            },
            None => before,
        }
    }
}

/// Whether the condition of an aggregate keeps a row. An aggregate that has others beside it
/// reads the rows its condition is true of, as an `EVAL` would say it. Where each has the
/// same condition and there is no `BY`, Elasticsearch makes it a `WHERE` of the query, which
/// drops a null of an `OR` and the like ([`kept`]). Measured on 9.5.6, of 6 rows: `STATS c =
/// COUNT(*) WHERE NOT (s == "a" OR null)` is 3, and 0 beside `d = COUNT(*)`. Where each has
/// only a part of its condition in common with the others, the reader of `opentide-esql` drops
/// the nulls of that part.
pub open spec fn reads_only(q: Asked, is_filter: bool, condition: Expr) -> bool {
    if is_filter {
        kept(q, condition)
    } else {
        holds(q, condition) is True
    }
}

/// Whether `v` is what a field of `STATS` gives for a group: `members` are the
/// rows of the group with their keys set, `cols` their columns, and `key_row`
/// the group's key. A
/// `WHERE` leaves every aggregate of its field the rows it keeps.
pub open spec fn field_is(
    t: Told,
    cols: Columns,
    by: Seq<Field>,
    field: Field,
    members: Seq<Record>,
    key_row: Record,
    v: Value,
) -> bool {
    let read = members.filter(
        |r: Record|
            match field.only {
                Some(condition) => reads_only(asked(t, cols, r), field.is_filter, condition),
                None => true,
            },
    );
    exists|said: spec_fn(Expr) -> Value|
        {
            &&& forall|a: Expr|
                #![trigger said(a)]
                within(a, field.value) && is_aggregate_call(a) ==> call_is(
                    t,
                    cols,
                    a,
                    read,
                    said(a),
                )
            &&& v == #[trigger] over_value(t, cols, key_row, by, said, field.value)
        }
}

/// The values of the aggregates of a group, in the order of the fields.
pub open spec fn group_values(
    t: Told,
    cols: Columns,
    rows: Table,
    by: Seq<Field>,
    gives: Seq<Field>,
    of: Group,
    values: Seq<Value>,
) -> bool {
    // The keys are set on each row before the aggregates read it, so a name of a
    // key is the key inside them too.
    let members = of.rows.map_values(|i: int| keyed_row(t, cols, rows, by, rows[i].row));
    let keyed_cols = key_columns(t, cols, by, false, cols);
    let key_row = put_all(Seq::empty(), titles(t, by), of.values);
    &&& values.len() == gives.len()
    &&& forall|i: int|
        0 <= i < gives.len() ==> field_is(
            t,
            keyed_cols,
            by,
            gives[i],
            members,
            key_row,
            #[trigger] values[i],
        )
}

/// `STATS`: a row for each group, in any order, with its key and its
/// aggregates, behind the events of the group's rows (`stats-by.md`). `by` and
/// `gives` are those that nothing shadows.
pub open spec fn stats_command(
    t: Told,
    by: Seq<Field>,
    gives: Seq<Field>,
    before: Flow,
    after: Flow,
) -> bool {
    &&& after.cols == given_columns(
        t,
        key_columns(t, before.cols, by, false, before.cols),
        gives,
        true,
        key_columns(t, before.cols, by, true, closed(Map::empty())),
    )
    &&& !after.series
    &&& exists|groups: Seq<Group>|
        {
            &&& #[trigger] stats_groups(t, before.cols, before.rows, by, gives, groups)
            &&& after.rows.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() ==> {
                    &&& (#[trigger] after.rows[g]).behind == behind(
                        those(before.rows, groups[g].rows),
                    )
                    &&& exists|values: Seq<Value>|
                        {
                            &&& #[trigger] group_values(
                                t,
                                before.cols,
                                before.rows,
                                by,
                                gives,
                                groups[g],
                                values,
                            )
                            &&& after.rows[g].row == put_all(
                                put_all(Seq::empty(), titles(t, by), groups[g].values),
                                titles(t, gives),
                                values,
                            )
                        }
                }
        }
}

/// What the aggregate `k` gives a row of an `INLINE STATS` with `BY`: the
/// values of the groups that the row is in, each value of a list, no null
/// (`InlineStats.java`, `RowInTableLookup`).
///
/// No column of Elasticsearch holds a null in a list (measured 9.5.6: `ROW a =
/// [1, null]` is refused, and a document's `["e", null, "e"]` is read as `e`), so
/// leaving out one that stands in a list changes no answer. It is said since an
/// aggregate's answer here may be any value. Also measured: keys that are lists
/// or null, two keys, and a column under the name of an aggregate, which is null
/// where the aggregate is. Several groups' values come in no fixed order.
pub open spec fn of_its_groups(groups: Seq<Group>, said: Seq<Seq<Value>>, row: int, k: int) -> Seq<
    Value,
> {
    present(
        read_values(
            Seq::new(groups.len(), |g: int| g).filter(
                |g: int| groups[g].rows.contains(row),
            ).map_values(|g: int| said[g][k]),
        ),
    )
}

/// Whether these are the events behind a row of an `INLINE STATS`: those of the row, and of
/// others only such as are behind a row of its groups.
///
/// Which of the others a row has is the plan's. For keys that may be lists it lays the row of
/// the found groups, which is behind their rows' events, beside the row, so an equality with
/// the row's own events is false of it (`lemma_inline_rows`). For keys that are no lists it
/// is a `window`, which is behind the row's own (`lemma_window_each`). Elasticsearch names no
/// events, so the meaning takes both.
pub open spec fn behind_inline(
    rows: Table,
    groups: Seq<Group>,
    row: int,
    after: Set<Text>,
) -> bool {
    &&& rows[row].behind.subset_of(after)
    &&& forall|e: Text| #[trigger]
        after.contains(e) ==> rows[row].behind.contains(e) || exists|g: int|
            0 <= g < groups.len() && (#[trigger] groups[g]).rows.contains(row) && behind(
                those(rows, groups[g].rows),
            ).contains(e)
}

/// The columns of the keys, set on a row's own.
pub open spec fn keyed_row(
    t: Told,
    cols: Columns,
    rows: Table,
    by: Seq<Field>,
    row: Record,
) -> Record {
    put_all(row, titles(t, by), by.map_values(|f: Field| key_term(t, cols, rows, f.value, row)))
}

/// Whether these are what the aggregates of an `INLINE STATS` give a row: without `BY` those of
/// its one group, and else those of the groups that it is in.
pub open spec fn inline_values(
    by: Seq<Field>,
    gives: Seq<Field>,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    row: int,
    values: Seq<Value>,
) -> bool {
    &&& values.len() == gives.len()
    &&& forall|k: int|
        0 <= k < gives.len() ==> if by.len() == 0 {
            #[trigger] values[k] == said[0][k]
        } else {
            in_any_order(of_its_groups(groups, said, row, k), values[k])
        }
}

/// Whether a row of an `INLINE STATS` is the one at `i` of those before with its keys and what
/// the aggregates give it.
pub open spec fn inline_row(
    t: Told,
    by: Seq<Field>,
    gives: Seq<Field>,
    before: Flow,
    groups: Seq<Group>,
    said: Seq<Seq<Value>>,
    i: int,
    row: Tuple,
) -> bool {
    &&& behind_inline(before.rows, groups, i, row.behind)
    &&& exists|values: Seq<Value>| #[trigger]
        inline_values(by, gives, groups, said, i, values) && row.row == put_all(
            keyed_row(t, before.cols, before.rows, by, before.rows[i].row),
            titles(t, gives),
            values,
        )
}

/// `INLINE STATS`: each row, in its order, with its keys as columns and the
/// aggregates of its groups; one of a name a column has replaces it
/// (`inline-stats-by.md`).
///
/// A group of no row, which an `INLINE STATS` without `BY` has of an empty table, gives its
/// aggregates to no row, so what they are is not asked.
pub open spec fn inline_command(
    t: Told,
    by: Seq<Field>,
    gives: Seq<Field>,
    before: Flow,
    after: Flow,
) -> bool {
    &&& after.cols == given_columns(
        t,
        key_columns(t, before.cols, by, false, before.cols),
        gives,
        single_keys(before.cols, by),
        key_columns(t, before.cols, by, false, before.cols),
    )
    &&& after.series == before.series
    &&& after.rows.len() == before.rows.len()
    &&& exists|groups: Seq<Group>, said: Seq<Seq<Value>>|
        {
            &&& #[trigger] stats_groups(t, before.cols, before.rows, by, gives, groups)
            &&& #[trigger] said.len() == groups.len()
            &&& forall|g: int|
                0 <= g < groups.len() && groups[g].rows.len() > 0 ==> group_values(
                    t,
                    before.cols,
                    before.rows,
                    by,
                    gives,
                    groups[g],
                    #[trigger] said[g],
                )
            &&& forall|i: int|
                0 <= i < after.rows.len() ==> inline_row(
                    t,
                    by,
                    gives,
                    before,
                    groups,
                    said,
                    i,
                    #[trigger] after.rows[i],
                )
        }
}

// The commands, one after another -------------------------------------------------
/// The table that nothing has been done for.
pub open spec fn nothing() -> Flow {
    Flow { cols: closed(Map::empty()), rows: Seq::empty(), series: false }
}

/// Whether a `SORT` of some steps has no `LIMIT` after it.
pub open spec fn unbounded_sort(steps: Seq<Step>) -> bool {
    exists|i: int|
        0 <= i < steps.len() && (#[trigger] steps[i]).does is Sort && forall|j: int|
            i < j < steps.len() ==> !((#[trigger] steps[j]).does matches Does::Limit(_, by)
                && by@.len() == 0)
}

/// Whether a `FROM` is a union of several parts: two subqueries, or one beside
/// an index. One subquery alone is read as it is.
pub open spec fn is_union(of: Source) -> bool {
    of.subqueries@.len() + (if of.indices@.len() > 0 {
        1int
    } else {
        0int
    }) >= 2
}

/// What a subquery of `FROM` gives of what its steps give: in a union, one
/// whose `SORT` has no `LIMIT` after it is cut at 10,000 rows
/// (`PushDownFilterAndLimitIntoUnionAll.java`, `appendLimitIfNeededForOrderBy`;
/// measured: 10,000 of 10,201 beside an index, all 10,201 alone). The reader of
/// `opentide-esql` writes that `LIMIT` into the steps, so of what it gives `full` is `out`.
pub open spec fn as_subquery(of: Pipeline, union: bool, full: Flow, out: Flow) -> bool {
    out == if union && unbounded_sort(of.steps@) {
        Flow { rows: taken_first(full.rows, 10000), ..full }
    } else {
        full
    }
}

/// `FROM` and `TS`: the rows of the indices and those of each subquery, in any
/// order (`from.md`).
pub open spec fn from_command(t: Told, of: Source, subs: Seq<Flow>, after: Flow) -> bool {
    let indices = of.indices@.map_values(|s: String| s@);
    let metadata = of.metadata@.map_values(|s: String| s@);
    let cols = source_columns(indices, metadata);
    exists|main: Table|
        {
            &&& #[trigger] indexed(t, indices, metadata, main)
            &&& after.series == of.is_series
            &&& if subs.len() == 0 {
                after.cols == cols && after.rows == main
            } else {
                let parts = if indices.len() == 0 {
                    subs
                } else {
                    seq![Flow { cols, rows: main, series: false }] + subs
                };
                from_union(parts, after)
            }
        }
}

/// The names that `DISSECT`, `GROK` and `ENRICH` set, where the query says.
pub open spec fn set_names(of: Option<Vec<String>>) -> Option<Seq<Text>> {
    match of {
        Some(names) => Some(names@.map_values(|s: String| s@)),
        None => None,
    }
}

// The order of a `TS` -------------------------------------------------------------
/// Whether `@timestamp` is still the column of the events' own time, which the
/// order the engine gives a `TS` reads. A `KEEP` without it, a `RENAME`, an
/// `EVAL` or an `MV_EXPAND` of it and a union put another in its place
/// (measured).
pub open spec fn on_the_clock(cols: Columns) -> bool {
    cols.clock && !cols.known.contains_key("@timestamp"@)
}

/// Whether a `LIMIT` after a step is not the first that the rows meet, or reads
/// other columns: a `LIMIT` without `BY`, a `FORK`, and a `FROM` that is a
/// union.
pub open spec fn cuts_or_unites(s: Step) -> bool {
    match s.does {
        Does::Limit(_, by) => by@.len() == 0,
        Does::Fork(_) => true,
        Does::From(source) => is_union(source),
        _ => false,
    }
}

/// Whether nothing before step `i` of a pipeline [`cuts_or_unites`].
pub open spec fn first_cut(steps: Seq<Step>, i: int) -> bool {
    forall|j: int| 0 <= j < i ==> !cuts_or_unites(#[trigger] steps[j])
}

/// Whether the rows of a pipeline are those of a `TS`: it starts with one, or
/// with a `FROM` of one subquery that does.
pub open spec fn reads_series(of: Pipeline) -> bool
    decreases of,
{
    if of.steps@.len() == 0 {
        false
    } else {
        match of.steps@[0].does {
            Does::From(source) => source.is_series || (source.indices@.len() == 0
                && source.subqueries@.len() == 1 && reads_series(source.subqueries@[0])),
            _ => false,
        }
    }
}

/// Whether the first `n` steps of a pipeline have a `SORT` or a `STATS`, also in
/// a branch, a subquery or the query of an `IN`.
pub open spec fn orders_in(of: Pipeline, n: nat) -> bool
    decreases of, 1nat, n,
{
    if n == 0 || n > of.steps@.len() {
        false
    } else {
        orders_in(of, (n - 1) as nat) || step_orders(of, n - 1)
    }
}

/// Whether step `i` of a pipeline is a `SORT` or a `STATS`, or has one in a
/// part of it.
pub open spec fn step_orders(of: Pipeline, i: int) -> bool
    decreases of, 0nat, 0nat,
{
    if !(0 <= i < of.steps@.len()) {
        false
    } else {
        match of.steps@[i].does {
            Does::Sort(_) => true,
            Does::Stats(_) => true,
            Does::From(source) => exists|j: int|
                0 <= j < source.subqueries@.len() && orders_in(
                    #[trigger] source.subqueries@[j],
                    source.subqueries@[j].steps@.len(),
                ),
            Does::Fork(branches) => exists|j: int|
                0 <= j < branches@.len() && orders_in(
                    #[trigger] branches@[j],
                    branches@[j].steps@.len(),
                ),
            Does::Where(condition) => asks_ordered(condition),
            _ => false,
        }
    }
}

/// Whether a condition has, through `AND`, `OR` and `NOT`, an `IN (FROM …)` whose
/// query has a `SORT` or a `STATS`. The engine takes the query of an `IN` in
/// `WHERE` alone. Measured: `TS m | WHERE v IN (FROM o | STATS BY w)` gives the
/// rows of `m` unsorted, one with `KEEP w` alone newest first, and one with an
/// unbounded `SORT` in a `TS` is refused.
pub open spec fn asks_ordered(of: Expr) -> bool
    decreases of, 0nat, 0nat,
{
    match of.says {
        Says::InQuery(_, _, query) => orders_in(*query, query.steps@.len()),
        Says::All(parts) => exists|j: int|
            0 <= j < parts@.len() && asks_ordered(#[trigger] parts@[j]),
        Says::Any(parts) => exists|j: int|
            0 <= j < parts@.len() && asks_ordered(#[trigger] parts@[j]),
        Says::Not(inner) => asks_ordered(*inner),
        _ => false,
    }
}

/// What a subquery of `FROM` or `IN` is asked with: its rows are put newest
/// first where they are a `TS`'s in a query that is [`Told::unordered`].
pub open spec fn of_subquery(t: Told, of: Pipeline) -> Told {
    Told { newest: t.unordered && reads_series(of), ..t }
}

/// What a branch of the `FORK` at step `i` is asked with: its rows are put
/// newest first where those of the pipeline would be, and nothing before the
/// `FORK` [`cuts_or_unites`].
pub open spec fn of_branch(t: Told, of: Pipeline, i: int) -> Told {
    Told { newest: t.newest && first_cut(of.steps@, i), ..t }
}

/// Whether step `i` of a pipeline puts its rows newest first before it cuts
/// them: the first `LIMIT` of a `TS`'s rows, while `@timestamp` is the events'.
/// "For `TS` queries without explicit `SORT` or `STATS`, inject an implicit `SORT`
/// by `@timestamp DESC` … below each innermost `Limit`" (`Analyzer.java`,
/// `AddImplicitTimestampSort`; measured). The reader of `opentide-esql` writes that `SORT` into
/// the steps, so the rows of a `TS` are sorted by a step. Where `@timestamp` may not be the
/// events' own any more it writes none, and the rows have no order, as in the engine.
pub open spec fn sorted_before(t: Told, of: Pipeline, i: int, cols: Columns) -> bool {
    t.newest && first_cut(of.steps@, i) && on_the_clock(cols)
}

/// The step `i` of a pipeline.
pub open spec fn step(t: Told, of: Pipeline, i: int, before: Flow, after: Flow) -> bool
    decreases of, 0nat, 0nat,
{
    if !(0 <= i < of.steps@.len()) {
        false
    } else {
        let at = of.steps@[i].at;
        let unread = told_table(t, at, before, after);
        match of.steps@[i].does {
            Does::From(source) => exists|subs: Seq<Flow>|
                {
                    &&& #[trigger] subs.len() == source.subqueries@.len()
                    &&& forall|j: int|
                        0 <= j < source.subqueries@.len() ==> exists|full: Flow|
                            {
                                &&& #[trigger] run(
                                    of_subquery(t, source.subqueries@[j]),
                                    source.subqueries@[j],
                                    source.subqueries@[j].steps@.len(),
                                    nothing(),
                                    full,
                                )
                                &&& as_subquery(
                                    source.subqueries@[j],
                                    is_union(source),
                                    full,
                                    #[trigger] subs[j],
                                )
                            }
                    &&& from_command(t, source, subs, after)
                },
            Does::Row(fields) => if all_titled(t, fields@) {
                row_command(t, fields@, after)
            } else {
                unread
            },
            Does::Where(condition) => where_command(t, condition, before, after),
            Does::Eval(fields) => if all_titled(t, fields@) {
                eval_command(t, fields@, before, after)
            } else {
                unread
            },
            Does::Keep(patterns) => if all_read(patterns@) {
                project_command(piece_texts(patterns@), true, before, after)
            } else {
                unread
            },
            Does::Drop(patterns) => if all_read(patterns@) {
                project_command(piece_texts(patterns@), false, before, after)
            } else {
                unread
            },
            Does::Rename(renames) => if all_named(renames@) {
                after == renamed_by(clauses(renames@), before)
            } else {
                unread
            },
            Does::Sort(by) => sort_command(t, by@, before, after),
            Does::Limit(count, by) => if by@.len() == 0 && sorted_before(t, of, i, before.cols) {
                // The rows of a `TS` come newest first to their first `LIMIT`.
                exists|sorted: Table| #[trigger]
                    newest_first(before.rows, sorted) && limit_command(
                        t,
                        count,
                        by@,
                        Flow { rows: sorted, ..before },
                        after,
                    )
            } else {
                limit_command(t, count, by@, before, after)
            },
            Does::Stats(stats) => if before.series {
                // The first `STATS` of a `TS` reads each series by itself.
                exists|said: Flow| #[trigger]
                    told_table(t, at, before, said) && after == (Flow { series: false, ..said })
            } else if !all_titled(t, stats.gives@) || !all_titled(t, stats.by@) {
                unread
            } else {
                let by = last_named(t, stats.by@);
                let gives = given_fields(t, stats.gives@, stats.by@);
                if stats.is_inline {
                    inline_command(t, by, gives, before, after)
                } else {
                    stats_command(t, by, gives, before, after)
                }
            },
            Does::Expand(expr) => match column_name(expr) {
                Some(name) => expand_command(name, before, after),
                None => unread,
            },
            Does::Grok(grok) => if grok.is_value && grok_pattern(grok) is Some {
                grok_command(t, grok.of, grok_pattern(grok)->0, before, after)
            } else {
                columns_command(
                    |r: Record|
                        ask(
                            t,
                            "GROK"@,
                            seq![
                                text_at(t, at),
                                if grok.is_value {
                                    on(t, before.cols, r, grok.of)
                                } else {
                                    text_at(t, grok.of.at)
                                },
                            ],
                        ),
                    set_names(grok.sets),
                    before,
                    after,
                )
            },
            Does::Fork(branches) => exists|outs: Seq<Flow>|
                {
                    &&& #[trigger] outs.len() == branches@.len()
                    &&& forall|j: int|
                        0 <= j < branches@.len() ==> run(
                            of_branch(t, of, i),
                            branches@[j],
                            branches@[j].steps@.len(),
                            before,
                            #[trigger] outs[j],
                        )
                    &&& fork_union(before, outs, after)
                },
            Does::Join(join) => match join.lookup {
                Some(lookup) => lookup_command(
                    t,
                    source_at(t.text, lookup.index),
                    lookup.on@.map_values(|s: String| s@),
                    before,
                    after,
                ),
                None => unread,
            },
            Does::Dedup => dedup_command(before, after),
            Does::Other(other) => {
                let said = |r: Record| of_one_row(t, before.cols, other.name@, at, other.parts@, r);
                match other.kind {
                    Command::Dissect
                    | Command::Enrich
                    | Command::Grok
                    | Command::IpLocation
                    | Command::RegisteredDomain
                    | Command::UriParts
                    | Command::UserAgent => columns_command(
                        said,
                        set_names(other.sets),
                        before,
                        after,
                    ),
                    Command::Completion => value_command(
                        said,
                        written_to(other.target, other.is_assigned, "completion"@),
                        Ty::Text,
                        before,
                        after,
                    ),
                    Command::ChangePoint => change_point_command(
                        t,
                        at,
                        other.parts@,
                        before,
                        after,
                    ),
                    Command::Sample => sample_command(before, after),
                    Command::Else => if other.name@ == "rerank"@ {
                        value_command(
                            said,
                            written_to(other.target, other.is_assigned, "_score"@),
                            Ty::Double,
                            before,
                            after,
                        )
                    } else {
                        // `SHOW`, `FUSE` and the others give the engine's table.
                        unread
                    },
                }
            },
            Does::Deep => unread,
        }
    }
}

/// The first `n` steps of a pipeline, from `before` to `after`.
pub open spec fn run(t: Told, of: Pipeline, n: nat, before: Flow, after: Flow) -> bool
    decreases of, 1nat, n,
{
    if n == 0 || n > of.steps@.len() {
        after == before
    } else {
        exists|mid: Flow| #[trigger]
            run(t, of, (n - 1) as nat, before, mid) && step(t, of, n - 1, mid, after)
    }
}

/// A pipeline: all its steps.
pub open spec fn pipeline(t: Told, of: Pipeline, before: Flow, after: Flow) -> bool {
    run(t, of, of.steps@.len(), before, after)
}

/// Whether a table has this column and no other.
pub open spec fn only_column(cols: Columns, name: Text) -> bool {
    cols.known.dom() == set![name]
}

/// What `IN (FROM …)` compares with: [`one_column`] has the values of the one
/// column of what the subquery gives, row by row in some order. Its rows are not
/// cut: measured, a subquery of 10,201 rows with a `SORT` and no `LIMIT` finds
/// its last, and one of 1,505 rows with neither finds its 1,500th. Only `WHERE`
/// takes it.
pub open spec fn says_column(t: Told, of: Pipeline) -> bool {
    exists|out: Flow, name: Text|
        {
            &&& #[trigger] pipeline(of_subquery(t, of), of, nothing(), out)
            &&& #[trigger] only_column(out.cols, name)
            &&& reordered(
                out.rows.map_values(|r: Tuple| value_at(r.row, out.cols.known[name].stored)),
                one_column(t.env, t.now, t.events, of),
            )
        }
}

// The query ---------------------------------------------------------------------------
/// Whether the query is a `TS` with a `STATS`.
pub open spec fn series_stats(of: Seq<Step>) -> bool {
    &&& of.len() > 0 && (of[0].does matches Does::From(source) && source.is_series)
    &&& exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).does is Stats
}

/// How many rows a query gives at most: 1,000 where it writes no `LIMIT`
/// without `BY` and never more than 10,000 (`limit.md`); of a `TS` with a
/// `STATS` 10,000 and 10,000,000 (`AnalyzerSettings.java`, `AddImplicitLimit`
/// of `Analyzer.java`; measured: 10,000 and 10,005 of 10,005 groups).
pub open spec fn most_rows(series: bool, is_limited: bool) -> int {
    if series {
        if is_limited {
            10_000_000
        } else {
            10000
        }
    } else if is_limited {
        10000
    } else {
        1000
    }
}

/// Whether a column of a module's rows is one of its own.
pub open spec fn module_column(s: Text) -> bool {
    s == "$time"@ || s == "$arrived"@ || s == "$id"@ || s == "$source"@
}

/// The row as the query gives it: without the module's own columns, but for
/// `@timestamp` while it is the event's, and `_id` and `_index` where the query
/// has them.
pub open spec fn shown(cols: Columns, row: Record) -> Record {
    row.filter(
        |c: (Text, Value)|
            !module_column(c.0) || c.0 == "$time"@ && cols.clock || exists|name: Text|
                cols.known.contains_key(name) && (#[trigger] cols.known[name]).stored == c.0,
    )
}

/// Each row as the query gives it.
pub open spec fn without_hidden(cols: Columns, rows: Table) -> Table {
    rows.map_values(|r: Tuple| of_events(r, shown(cols, r.row)))
}

/// Whether `after` has the rows of `before`, the newest first and those with no
/// time last.
pub open spec fn newest_first(before: Table, after: Table) -> bool {
    in_order(
        before,
        after,
        |a: Record, b: Record|
            order_of(value_at(a, "$time"@), value_at(b, "$time"@), true, Some(false)),
    )
}

/// How many rows the end of a query keeps: as many as the `LIMIT` that a run puts after it
/// says, and never more than the limit that every query is given.
pub open spec fn cut_at(of: Query, put: Option<nat>) -> int {
    let most = most_rows(series_stats(of.main.steps@), of.is_limited || put is Some);
    match put {
        Some(n) => if n < most {
            n as int
        } else {
            most
        },
        None => most,
    }
}

/// The end of a query: the order a `TS` is given where no `LIMIT` comes first,
/// the cut that a run and the engine put after it ([`cut_at`]), and no hidden column.
///
/// The cut has a name of its own, as a trigger with an `||` in it never fires.
pub open spec fn ended(t: Told, of: Query, put: Option<nat>, last: Flow, after: Flow) -> bool {
    let cut = cut_at(of, put);
    exists|arranged: Table|
        #![trigger taken_first(arranged, cut)]
        {
            &&& if t.newest && !of.is_limited && first_cut(
                of.main.steps@,
                of.main.steps@.len() as int,
            ) && on_the_clock(last.cols) {
                newest_first(last.rows, arranged)
            } else {
                arranged == last.rows
            }
            &&& after.cols == last.cols
            &&& after.series == last.series
            &&& after.rows == without_hidden(last.cols, taken_first(arranged, cut))
        }
}

/// Whether a query is one that Kibana counts as aggregating: one with a
/// `STATS` among its own commands (`computeIsESQLQueryAggregating`).
pub open spec fn aggregating(of: Seq<Step>) -> bool {
    exists|i: int| 0 <= i < of.len() && is_grouping(#[trigger] of[i])
}

/// Whether a step is a `STATS` that is not `INLINE`.
pub open spec fn is_grouping(s: Step) -> bool {
    match s.does {
        Does::Stats(stats) => !stats.is_inline,
        _ => false,
    }
}

/// Whether a query's text ends in a `//` comment, so that what is put after it
/// on its line is part of the comment.
pub uninterp spec fn ends_in_comment(text: Text) -> bool;

/// The `LIMIT` that a run puts after the query. Elastic Security runs a rule's
/// query with `| limit` and the rule's page size after it, its `max_signals`
/// and one (`buildEsqlSearchRequest` and `esqlExecutor` of Kibana 9.5.6), and
/// reads what it gives. Kibana writes a query that is not aggregating again,
/// without its comments, to put `METADATA _id` in it (`getTransformedQuery`,
/// `injectMetadataId`), and sends an aggregating one as it is: there a `//`
/// comment at the end takes the limit in (measured: all 4 rows of a rule of
/// page size 2).
pub open spec fn put_after(t: Told, of: Query, limit: Option<nat>) -> Option<nat> {
    match limit {
        Some(n) => if aggregating(of.main.steps@) && ends_in_comment(t.text) {
            None
        } else {
            Some(n)
        },
        None => None,
    }
}

/// The whole query, from the events to its rows: as it is written where
/// `limit` is `None`, and as Elastic Security runs a rule whose page size is
/// `limit` else ([`put_after`]). One with a `SET` is the engine's to say, of the
/// text that it is sent.
pub open spec fn query(t: Told, of: Query, limit: Option<nat>, after: Flow) -> bool {
    let put = put_after(t, of, limit);
    if of.settings@.len() > 0 {
        let sent = match put {
            Some(n) => t.text + " | limit "@ + int_text(n as int),
            None => t.text,
        };
        let said = ask(t, "ESQL_QUERY"@, seq![Value::Str(sent)]);
        &&& after.cols == Columns { known: Map::empty(), open: true, ecs: false, clock: false }
        &&& after.rows.map_values(|r: Tuple| Value::Map(r.row)) == listed(said)
    } else {
        let unordered = !orders_in(of.main, of.main.steps@.len());
        let told = Told { unordered, newest: unordered && reads_series(of.main), ..t };
        comes_through(told, of, put, after)
    }
}

/// Whether the steps of a query that the engine reads come to this at its end.
pub open spec fn comes_through(t: Told, of: Query, put: Option<nat>, after: Flow) -> bool {
    exists|last: Flow| #[trigger]
        pipeline(t, of.main, nothing(), last) && ended(t, of, put, last, after)
}

// Cases, worked out by hand -------------------------------------------------------
proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    reveal_with_fuel(two_to, 2);
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// `FROM t METADATA _id`: `_id` is the module's `$id`.
proof fn case_metadata_id(names: Seq<Text>)
    requires
        names == seq!["_id"@],
    ensures
        metadata_columns(names).contains_key("_id"@),
        metadata_columns(names)["_id"@].stored == "$id"@,
{
    assert(names[0] == "_id"@);
    assert(names.to_set().contains("_id"@));
}

/// `FROM`: the index may have more columns, and `@timestamp` is the event's.
proof fn case_from_columns(indices: Seq<Text>, metadata: Seq<Text>)
    ensures
        source_columns(indices, metadata).open,
        source_columns(indices, metadata).clock,
{
}

/// The module's own `$id` is not a column of the result.
proof fn case_hidden_column(v: Value, row: Record)
    requires
        row == seq![("$id"@, v)],
    ensures
        shown(closed(Map::empty()), row) =~= Seq::empty(),
{
    reveal_with_fuel(Seq::filter, 3);
    assert(row.drop_last() =~= Seq::empty());
}

/// `@timestamp` is one while it is the event's.
proof fn case_timestamp_shown(v: Value, row: Record, cols: Columns)
    requires
        row == seq![("$time"@, v)],
        cols.clock,
    ensures
        shown(cols, row) =~= row,
{
    reveal_with_fuel(Seq::filter, 3);
    assert(row.drop_last() =~= Seq::empty());
}

/// A query gives 1,000 rows, and 10,000 where it writes a `LIMIT`.
proof fn case_default_limit()
    ensures
        most_rows(false, false) == 1000,
        most_rows(false, true) == 10000,
{
}

/// A `TS` with a `STATS` gives 10,000, and 10,000,000 where it writes a `LIMIT`.
proof fn case_series_limit()
    ensures
        most_rows(true, false) == 10000,
        most_rows(true, true) == 10_000_000,
{
}

/// `ROW` of no field is one row behind no event.
proof fn case_row_of_nothing(t: Told, fields: Seq<Field>, after: Flow)
    requires
        fields.len() == 0,
        after.cols == closed(Map::empty()),
        after.rows == seq![Tuple { row: Seq::empty(), behind: Set::empty() }],
        !after.series,
    ensures
        row_command(t, fields, after),
{
}

/// A field of `ROW` or `EVAL` is a column of its type under its own name.
proof fn case_field_column(cols: Columns, name: Text, ty: Ty)
    ensures
        set_column(cols, name, ty, true).known[name].stored == stored(cols, name),
        set_column(cols, name, ty, true).known[name].ty == ty,
{
}

/// `WHERE` of no rows gives none.
proof fn case_where_nothing(t: Told, condition: Expr, before: Flow, after: Flow)
    requires
        before.rows.len() == 0,
        where_command(t, condition, before, after),
    ensures
        after.rows.len() == 0,
{
    reveal_with_fuel(Seq::filter, 2);
}

/// `EVAL` of no rows gives none, with the fields' columns.
proof fn case_eval_nothing(t: Told, fields: Seq<Field>, before: Flow, after: Flow)
    requires
        before.rows.len() == 0,
        eval_command(t, fields, before, after),
    ensures
        after.rows.len() == 0,
{
}

/// A null that is written is a column the row lacks.
proof fn case_null_drops(row: Record)
    requires
        row == seq![("a"@, Value::Int(1))],
    ensures
        put(row, "a"@, Value::Missing) =~= Seq::empty(),
{
    reveal_with_fuel(Seq::filter, 3);
    assert(row.drop_last() =~= Seq::empty());
}

/// A value that is written is in the row.
proof fn case_value_written()
    ensures
        put(Seq::empty(), "a"@, Value::Int(1)) == seq![("a"@, Value::Int(1))],
{
}

/// `ROW a=1, a=5`: the last wins.
proof fn case_last_field_wins(row: Record)
    requires
        row == seq![("a"@, Value::Int(1))],
    ensures
        put(row, "a"@, Value::Int(5)) == seq![("a"@, Value::Int(5))],
{
    reveal_with_fuel(with, 2);
    assert(row.drop_last() =~= Seq::empty());
    opentide_semantics::records::lemma_texts("a"@, "a"@);
}

/// `a*` takes `abc`.
proof fn case_prefix_pattern(pieces: Seq<Text>, name: Text)
    requires
        pieces == seq![seq!['a'], Seq::<char>::empty()],
        name == seq!['a', 'b', 'c'],
    ensures
        fits_pieces(pieces, name),
{
    reveal_with_fuel(fits_pieces, 3);
    assert(name.take(1) =~= pieces[0]);
    assert(pieces.skip(1) =~= seq![Seq::<char>::empty()]);
    assert(name.skip(3) =~= Seq::<char>::empty());
}

/// `a*` does not take `b`.
proof fn case_prefix_pattern_misses(pieces: Seq<Text>, name: Text)
    requires
        pieces == seq![seq!['a'], Seq::<char>::empty()],
        name == seq!['b'],
    ensures
        !fits_pieces(pieces, name),
{
    assert(name.take(1)[0] != pieces[0][0]);
}

/// `*` takes any name.
proof fn case_star_pattern(pieces: Seq<Text>, name: Text)
    requires
        pieces == seq![Seq::<char>::empty(), Seq::<char>::empty()],
    ensures
        fits_pieces(pieces, name),
{
    reveal_with_fuel(fits_pieces, 3);
    assert(name.take(0) =~= pieces[0]);
    assert(pieces.skip(1) =~= seq![Seq::<char>::empty()]);
    assert(name.skip(name.len() as int) =~= Seq::<char>::empty());
}

/// A name without a star takes itself alone.
proof fn case_whole_name(name: Text, other: Text)
    requires
        name != other,
    ensures
        fits_pieces(seq![name], name),
        !fits_pieces(seq![name], other),
{
}

/// `a*c` takes `abc`.
proof fn case_middle_star(pieces: Seq<Text>, name: Text)
    requires
        pieces == seq![seq!['a'], seq!['c']],
        name == seq!['a', 'b', 'c'],
    ensures
        fits_pieces(pieces, name),
{
    reveal_with_fuel(fits_pieces, 3);
    assert(name.take(1) =~= pieces[0]);
    assert(pieces.skip(1) =~= seq![seq!['c']]);
    assert(name.skip(2) =~= seq!['c']);
}

/// Of two patterns either takes a name.
proof fn case_either_pattern(first: Seq<Text>, name: Text)
    ensures
        matched_by(seq![first, seq![name]], name),
{
    let patterns = seq![first, seq![name]];
    assert(patterns[1] == seq![name]);
    assert(fits_pieces(patterns[1], name));
}

/// `KEEP` of a column's name keeps the row's column.
proof fn case_keep_column(cols: Columns, name: Text, v: Value, row: Record)
    requires
        row == seq![(stored(cols, name), v)],
    ensures
        projected(cols, seq![seq![name]], true, row) =~= row,
{
    reveal_with_fuel(Seq::filter, 3);
    assert(row.drop_last() =~= Seq::empty());
    assert(is_column(cols, stored(cols, name), name));
    let patterns = seq![seq![name]];
    assert(fits_pieces(patterns[0], name));
    assert(matched_by(patterns, name));
}

/// `DROP` of a column's name takes it away.
proof fn case_drop_column(cols: Columns, name: Text, v: Value, row: Record)
    requires
        row == seq![(stored(cols, name), v)],
    ensures
        projected(cols, seq![seq![name]], false, row) =~= Seq::empty(),
{
    reveal_with_fuel(Seq::filter, 3);
    assert(row.drop_last() =~= Seq::empty());
    assert(is_column(cols, stored(cols, name), name));
    let patterns = seq![seq![name]];
    assert(fits_pieces(patterns[0], name));
    assert(matched_by(patterns, name));
}

/// `RENAME a AS a` changes nothing.
proof fn case_rename_to_itself(of: Flow, name: Text)
    ensures
        renamed_once(of, name, name) == of,
{
}

/// `RENAME` of a column it moves the column: the new name is the old one's type.
proof fn case_rename_type(cols: Columns, old: Text, new: Text)
    ensures
        renamed_columns(cols, old, new).known[new].ty == known_as(cols, old).ty,
        renamed_columns(cols, old, new).known[new].stored == doubled(new),
{
}

/// `@timestamp` under another name is no longer the event's.
proof fn case_rename_timestamp(cols: Columns, new: Text)
    ensures
        !renamed_columns(cols, "@timestamp"@, new).clock,
{
}

/// Ascending puts a null last.
proof fn case_nulls_last(a: Value)
    requires
        !(a is Missing),
    ensures
        order_of(a, Value::Missing, false, None) is Before,
        order_of(Value::Missing, a, false, None) is After,
{
}

/// Descending puts it first.
proof fn case_nulls_first_descending(a: Value)
    requires
        !(a is Missing),
    ensures
        order_of(Value::Missing, a, true, None) is Before,
{
}

/// `NULLS FIRST` and `NULLS LAST` say otherwise.
proof fn case_nulls_said(a: Value)
    requires
        !(a is Missing),
    ensures
        order_of(Value::Missing, a, false, Some(true)) is Before,
        order_of(Value::Missing, a, true, Some(false)) is After,
{
}

/// Two nulls tie.
proof fn case_nulls_tie(descending: bool, first: Option<bool>)
    ensures
        order_of(Value::Missing, Value::Missing, descending, first) is Tied,
{
}

/// 1 comes before 2, and after it in descending order.
proof fn case_numbers_in_order()
    ensures
        order_of(Value::Int(1), Value::Int(2), false, None) is Before,
        order_of(Value::Int(1), Value::Int(2), true, None) is After,
{
    lemma_two_to_positive(1074);
    let p = two_to(1074) as int;
    assert(1 * p == p);
    assert(2 * p == p + p);
}

/// An IPv4 address is ordered as the IPv6 one it maps to.
proof fn case_address_order()
    ensures
        as_sorted(Value::Ip(false, 1)) == Value::Ip(true, 0xffff_0000_0001),
{
}

/// `LIMIT 0` gives no row.
proof fn case_limit_none(rows: Table)
    ensures
        taken_first(rows, 0).len() == 0,
{
}

/// A `LIMIT` past the rows gives them all.
proof fn case_limit_all(rows: Table)
    ensures
        taken_first(rows, rows.len() + 1int) == rows,
{
}

/// `LIMIT 1` of two rows gives the first.
proof fn case_limit_first(a: Tuple, b: Tuple)
    ensures
        taken_first(seq![a, b], 1) =~= seq![a],
{
}

/// `LIMIT 1 BY k` of two rows of one key keeps the first.
proof fn case_limit_by_same(a: Tuple, b: Tuple, of: spec_fn(Record) -> Seq<Value>)
    requires
        of(a.row) == of(b.row),
    ensures
        limited_by(seq![a, b], of, 1) =~= seq![a],
{
    reveal_with_fuel(limited_by, 3);
    reveal_with_fuel(alike, 3);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::empty());
}

/// Rows of two keys each stay.
proof fn case_limit_by_other(a: Tuple, b: Tuple, of: spec_fn(Record) -> Seq<Value>)
    requires
        as_keys(of(a.row)) != as_keys(of(b.row)),
    ensures
        limited_by(seq![a, b], of, 1) =~= seq![a, b],
{
    reveal_with_fuel(limited_by, 3);
    reveal_with_fuel(alike, 3);
    assert(seq![a, b].drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::empty());
}

/// `LIMIT 0 BY k` keeps none.
proof fn case_limit_by_none(a: Tuple, of: spec_fn(Record) -> Seq<Value>)
    ensures
        limited_by(seq![a], of, 0) =~= Seq::empty(),
{
    reveal_with_fuel(limited_by, 2);
    assert(seq![a].drop_last() =~= Seq::empty());
}

/// `MV_EXPAND` leaves a row whose column is no list.
proof fn case_expand_single(r: Tuple, name: Text)
    requires
        !(one(value_at(r.row, name)) is List),
    ensures
        expanded_row(r, name) =~= seq![r],
{
}

/// It gives a row for each value of a list, in the list's order.
proof fn case_expand_list(r: Tuple, name: Text, a: Value, b: Value)
    requires
        one(value_at(r.row, name)) == Value::List(seq![a, b]),
    ensures
        expanded_row(r, name).len() == 2,
        expanded_row(r, name)[0].row == put(r.row, name, one(a)),
        expanded_row(r, name)[1].behind == r.behind,
{
}

/// `MV_EXPAND` of no rows gives none.
proof fn case_expand_nothing(name: Text)
    ensures
        expanded_rows(Seq::empty(), name).len() == 0,
{
}

/// `STATS` without `BY` over no rows has one group, of no rows.
proof fn case_stats_of_nothing(
    t: Told,
    cols: Columns,
    rows: Table,
    by: Seq<Field>,
    gives: Seq<Field>,
)
    requires
        rows.len() == 0,
        by.len() == 0,
    ensures
        stats_groups(
            t,
            cols,
            rows,
            by,
            gives,
            seq![Group { values: Seq::empty(), rows: Seq::empty() }],
        ),
{
    assert(Seq::new(rows.len(), |i: int| i) =~= Seq::<int>::empty());
}

/// `STATS` without `BY` beside `VALUES` of a constant has one group of no rows,
/// whatever rows there are; one of a field has them all.
proof fn case_stats_over_constant(
    t: Told,
    cols: Columns,
    rows: Table,
    gives: Seq<Field>,
    groups: Seq<Group>,
)
    requires
        gives.len() == 1,
        empties(t, gives[0].value),
        stats_groups(t, cols, rows, Seq::empty(), gives, groups),
    ensures
        groups.len() == 1,
        groups[0].rows.len() == 0,
{
    assert(within(gives[0].value, gives[0].value));
    assert(over_constant(t, gives));
}

/// `VALUES(5)`, `TOP(5, 2)` and `TOP(5, 1 + 0)` empty their `STATS`;
/// `TOP(5, 1)` does not.
proof fn case_constants_empty(t: Told, of: Expr, c: Call, limit: Value)
    requires
        of.says == Says::Call(c),
        c.kind is Aggregate,
        c.args@.len() == 2,
        c.args@[0].says is Number,
        constant(t, c.args@[1]) == limit,
    ensures
        c.name@ == "values"@ ==> empties(t, of),
        c.name@ == "top"@ && limit == Value::Int(2) ==> empties(t, of),
        c.name@ == "top"@ && c.args@[1].says is Chain ==> empties(t, of),
        c.name@ == "top"@ && limit == Value::Int(1) && c.args@[1].says is Number ==> !empties(
            t,
            of,
        ),
{
}

/// `TOP(5, 1, "asc", id)` has an output field: it empties its `STATS`.
proof fn case_top_with_output(t: Told, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Aggregate,
        c.name@ == "top"@,
        c.args@.len() == 4,
        c.args@[0].says is Number,
    ensures
        empties(t, of),
        !folds(t, c.name@, c),
{
}

/// `VALUES(-null)` keeps the rows; `VALUES(ABS(-5))`, a call of a constant, may
/// keep them or not; `VALUES(null + 1)` empties the `STATS`.
proof fn case_null_constant(t: Told, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Aggregate,
        c.name@ == "values"@,
        c.args@.len() == 1,
    ensures
        c.args@[0].says matches Says::Minus(x) && x.says is Null ==> !empties(t, of) && !may_empty(
            t,
            of,
        ),
        c.args@[0].says matches Says::Call(f) && row_free(c.args@[0]) ==> may_empty(t, of)
            && !empties(t, of),
        c.args@[0].says matches Says::Chain(first, rest) && first.says is Null && rest@.len() == 1
            && rest@[0].1.says is Number ==> empties(t, of),
{
    match c.args@[0].says {
        Says::Chain(first, rest) => if rest@.len() == 1 {
            assert(rest@[0].1.says is Number ==> plain_literal(rest@[0].1));
        },
        _ => {},
    }
}

/// A `STATS` without `BY` beside an aggregate that may empty it has all its
/// rows or none.
proof fn case_may_empty(t: Told, cols: Columns, rows: Table, gives: Seq<Field>, groups: Seq<Group>)
    requires
        gives.len() == 1,
        may_empty(t, gives[0].value),
        !over_constant(t, gives),
        stats_groups(t, cols, rows, Seq::empty(), gives, groups),
    ensures
        groups.len() == 1,
        groups[0].rows.len() == 0 || groups[0].rows.len() == rows.len(),
{
    assert(within(gives[0].value, gives[0].value));
    assert(maybe_over_constant(t, gives));
}

/// Beside an aggregate that may empty it, a `STATS` without `BY` may have no
/// row, and may have all of them.
proof fn case_may_be_empty(t: Told, cols: Columns, rows: Table, gives: Seq<Field>)
    requires
        gives.len() == 1,
        may_empty(t, gives[0].value),
        !over_constant(t, gives),
    ensures
        stats_groups(
            t,
            cols,
            rows,
            Seq::empty(),
            gives,
            seq![Group { values: Seq::empty(), rows: Seq::empty() }],
        ),
        stats_groups(
            t,
            cols,
            rows,
            Seq::empty(),
            gives,
            seq![Group { values: Seq::empty(), rows: Seq::new(rows.len(), |i: int| i) }],
        ),
{
    assert(within(gives[0].value, gives[0].value));
    assert(maybe_over_constant(t, gives));
}

/// Which constants empty a `STATS` beside `VALUES` of them: a cast of `null`, a
/// comparison of two numbers and arithmetic of a null and a number do; arithmetic
/// of nulls alone does not (measured: `VALUES(null::long)`, `VALUES(1 == 1)`
/// and `VALUES(null + 1)` give `COUNT(*)` 0, `VALUES(null - null)` 4).
proof fn case_typed_forms(t: Told, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Aggregate,
        c.name@ == "values"@,
        c.args@.len() == 1,
    ensures
        c.args@[0].says matches Says::Cast(y, _) && y.says is Null ==> empties(t, of),
        c.args@[0].says matches Says::Compare(_, a, b) && a.says is Number && b.says is Number
            ==> empties(t, of),
        c.args@[0].says matches Says::Chain(first, rest) && first.says is Null && rest@.len() == 1
            && rest@[0].1.says is Null ==> !empties(t, of) && !may_empty(t, of),
{
    match c.args@[0].says {
        Says::Chain(first, rest) => if first.says is Null && rest@.len() == 1
            && rest@[0].1.says is Null {
            assert(!plain_literal(*first));
            assert(!plain_literal(rest@[0].1));
            assert(null_constant(c.args@[0]));
            assert(!typed_constant(c.args@[0]));
        },
        Says::Compare(_, a, b) => {
            assert(a.says is Number ==> plain_literal(*a));
            assert(b.says is Number ==> plain_literal(*b));
        },
        _ => {},
    }
}

/// A list of two numbers is a constant that empties a `STATS` beside `VALUES`
/// of it (measured: `VALUES([1, 2])` gives `COUNT(*)` 0).
proof fn case_list_empties(t: Told, of: Expr, c: Call, items: Seq<(bool, Expr)>)
    requires
        of.says == Says::Call(c),
        c.kind is Aggregate,
        c.name@ == "values"@,
        c.args@.len() == 1,
        c.args@[0].says matches Says::List(l) && l@ == items,
        items.len() == 2,
        items[0].1.says is Number,
        items[1].1.says is Number,
    ensures
        empties(t, of),
{
    assert forall|i: int| 0 <= i < items.len() implies plain_literal(#[trigger] items[i].1) by {
        assert(i == 0 || i == 1);
    }
}

/// `ST_CENTROID_AGG` and `ST_EXTENT_AGG` of a constant empty their `STATS`
/// (measured: of `TO_GEOPOINT("POINT(1 2)")` and of `"POINT(1 2)"::geo_point`,
/// `COUNT(*)` 0).
proof fn case_spatial_empties(t: Told, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Aggregate,
        c.name@ == "st_centroid_agg"@ || c.name@ == "st_extent_agg"@,
        c.args@.len() == 1,
        typed_constant(c.args@[0]),
    ensures
        empties(t, of),
{
}

/// `TOP(5, 1, TO_LOWER("ASC"))`: an order that is not a text as it is written
/// is no `MIN` or `MAX`, and it empties its `STATS` (measured: `COUNT(*)` 0).
proof fn case_top_order_written(t: Told, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.kind is Aggregate,
        c.name@ == "top"@,
        c.args@.len() == 3,
        c.args@[0].says is Number,
        c.args@[1].says is Number,
        constant(t, c.args@[1]) == Value::Int(1),
        c.args@[2].says is Call,
    ensures
        !top_of_one(t, c),
        empties(t, of),
{
}

/// An aggregate of a call of constants that the engine keeps in an `EVAL` is
/// over the rows: over none, `COUNT_DISTINCT` of it may be 0 and `SUM` of it
/// null. Of a written number it is only the folded value
/// ([`case_folded_number`]).
proof fn case_moved_to_eval(t: Told, cols: Columns, c: Call, rows: Seq<Record>)
    requires
        c.args@.len() == 1,
        c.args@[0].says is Call,
        row_free(c.args@[0]),
        c.name@ == "count_distinct"@ || c.name@ == "sum"@,
        rows.len() == 0,
    ensures
        moved_to_eval(c.args@[0]),
        c.name@ == "sum"@ ==> aggregate_is(t, cols, c, rows, Value::Missing),
{
    if c.name@ == "sum"@ {
        assert(read_values(column_of_rows(t, cols, c, 0, rows)) =~= Seq::<Value>::empty()) by {
            assert(column_of_rows(t, cols, c, 0, rows) =~= Seq::<Value>::empty());
        }
    }
}

/// What one row reads of a written number: itself.
proof fn lemma_read_one(v: Value)
    requires
        v is Int,
    ensures
        read_values(seq![v]) =~= seq![v],
{
    reveal_with_fuel(read_values, 2);
    assert(seq![v].drop_last() =~= Seq::<Value>::empty());
}

/// The sum of a 5 alone is 5.
proof fn lemma_total_five()
    ensures
        total(seq![Value::Int(5)]) == Value::Int(5),
{
    let own = seq![Value::Int(5)];
    let none = own.drop_last();
    assert(none.len() == 0);
    assert(own.last() == Value::Int(5));
    assert(opentide_semantics::aggregate::sum(none) == (0int, 1int));
    assert(opentide_semantics::number::fraction(own.last()) == (5int, 1int));
    assert(opentide_semantics::aggregate::sum(own) == (5int, 1int)) by {
        assert(0int * 1int + 5int * 1int == 5) by (nonlinear_arith);
    }
    assert(opentide_semantics::aggregate::sort_of(own) is Ints);
}

/// An aggregate of a written number is folded, whatever the rows: over no rows
/// `COUNT_DISTINCT(5)` is only 1 and `SUM(5)` only 0, and over 4 rows `SUM(5)` is
/// only 20 (measured: `FROM t | WHERE id > 100 | STATS c = COUNT_DISTINCT(5), s =
/// SUM(5)` gives 1 and 0, `FROM t | STATS s = SUM(5)` 20 over 4 rows).
proof fn case_folded_number(t: Told, cols: Columns, c: Call, rows: Seq<Record>, v: Value)
    requires
        c.args@.len() == 1,
        c.args@[0].says is Number,
        constant(t, c.args@[0]) == Value::Int(5),
    ensures
        !moved_to_eval(c.args@[0]),
        c.name@ == "count_distinct"@ && rows.len() == 0 ==> (aggregate_is(t, cols, c, rows, v)
            <==> v == Value::Int(1)),
        c.name@ == "sum"@ && rows.len() == 0 ==> (aggregate_is(t, cols, c, rows, v) <==> v
            == Value::Int(0)),
        c.name@ == "sum"@ && rows.len() == 4 ==> (aggregate_is(t, cols, c, rows, v) <==> v
            == Value::Int(20)),
{
    let x = c.args@[0];
    assert(typed_constant(x));
    lemma_read_one(Value::Int(5));
    let own = read_values(seq![constant(t, x)]);
    assert(own =~= seq![Value::Int(5)]);
    if c.name@ == "count_distinct"@ {
        reveal_with_fuel(different, 2);
        assert(own.drop_last() =~= Seq::<Value>::empty());
        assert(different(own) =~= own);
    }
    if c.name@ == "sum"@ {
        assert(!folds(t, c.name@, c));
        lemma_total_five();
    }
}

/// An aggregate of a field, or of a null as it is written, empties nothing.
proof fn case_nothing_empties(t: Told, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.args@.len() > 0,
        c.args@[0].says is Null || c.args@[0].says is Name,
    ensures
        !empties(t, of),
        c.args@[0].says is Null ==> !may_empty(t, of),
{
}

/// A null is a key of its own.
proof fn case_null_key()
    ensures
        keys_in(MissingKey::Same, ListKey::Each, seq![Value::Missing]) =~= seq![
            seq![Value::Missing],
        ],
{
    let values = seq![Value::Missing];
    let ways = values.map_values(|v: Value| opentide_semantics::keys::choices(v, ListKey::Each));
    assert(ways =~= seq![seq![Value::Missing]]);
    reveal_with_fuel(opentide_semantics::keys::product, 3);
    assert(ways.drop_last() =~= Seq::empty());
    let found = opentide_semantics::keys::product(ways);
    let last = seq![Value::Missing];
    let pairs = seq![Seq::<Value>::empty()].map_values(
        |front: Seq<Value>| last.map_values(|v: Value| front.push(v)),
    );
    assert(last.map_values(|v: Value| Seq::<Value>::empty().push(v)) =~= seq![
        seq![Value::Missing],
    ]);
    assert(pairs.len() == 1);
    assert(pairs[0] =~= seq![seq![Value::Missing]]);
    assert(pairs =~= seq![seq![seq![Value::Missing]]]);
    pairs.lemma_flatten_singleton();
    assert(found =~= seq![seq![Value::Missing]]);
    reveal_with_fuel(opentide_semantics::keys::different_keys, 2);
    assert(found.drop_last() =~= Seq::empty());
}

/// An aggregate does not read a null.
proof fn case_nulls_not_read(values: Seq<Value>)
    requires
        values == seq![Value::Int(1), Value::Missing],
    ensures
        read_values(values) =~= seq![Value::Int(1)],
{
    reveal_with_fuel(read_values, 3);
    assert(values.drop_last() =~= seq![Value::Int(1)]);
    assert(seq![Value::Int(1)].drop_last() =~= Seq::empty());
    reveal_with_fuel(one, 2);
}

/// It reads each value of a list.
proof fn case_list_read(a: Value, b: Value, values: Seq<Value>)
    requires
        values == seq![Value::List(seq![a, b])],
    ensures
        read_values(values) =~= seq![a, b],
{
    reveal_with_fuel(read_values, 2);
    reveal_with_fuel(one, 2);
    assert(values.drop_last() =~= Seq::empty());
}

/// What holds no value is null, and one value is itself.
proof fn case_shaped(a: Value, b: Value)
    ensures
        shaped(Seq::empty()) is Missing,
        shaped(seq![a]) == a,
        shaped(seq![a, b]) == Value::List(seq![a, b]),
{
}

/// `SUM`, `AVG`, `VARIANCE` and `STD_DEV` of no value are null.
proof fn case_sums_of_nothing(whole: bool)
    ensures
        sum_of(Seq::empty(), whole) is Missing,
        mean_of(Seq::empty()) is Missing,
        variance_of(Seq::empty()) is Missing,
        deviation_of(Seq::empty()) is Missing,
{
}

/// A `SUM` of whole numbers past a `long` is null.
proof fn case_sum_past_long(values: Seq<Value>)
    requires
        values.len() > 0,
        total(values) == Value::Int(0x8000_0000_0000_0000),
    ensures
        sum_of(values, true) is Missing,
        sum_of(values, false) == Value::Int(0x8000_0000_0000_0000),
{
}

/// The greatest `long` is a sum (one more is null: [`case_sum_past_long`]).
proof fn case_sum_at_long(values: Seq<Value>)
    requires
        values.len() > 0,
        total(values) == Value::Int(0x7fff_ffff_ffff_ffff),
    ensures
        sum_of(values, true) == Value::Int(0x7fff_ffff_ffff_ffff),
{
}

/// `SUM` of the greatest `long`, 1 and -1 may be null: a partial sum passes it.
proof fn case_sum_in_steps()
    ensures
        is_sum(
            seq![Value::Int(0x7fff_ffff_ffff_ffff), Value::Int(1), Value::Int(-1)],
            true,
            Value::Missing,
        ),
{
    reveal_with_fuel(signed_sum, 4);
    let three = seq![Value::Int(0x7fff_ffff_ffff_ffff), Value::Int(1), Value::Int(-1)];
    assert(three.drop_last().drop_last().drop_last() =~= Seq::<Value>::empty());
    assert(three.drop_last().drop_last() =~= seq![Value::Int(0x7fff_ffff_ffff_ffff)]);
    assert(signed_sum(three, true) == 0x8000_0000_0000_0000);
}

/// A sum that no order passes a `long` with is the exact one, never null.
proof fn case_sum_without_steps(values: Seq<Value>)
    requires
        values == seq![Value::Int(2), Value::Int(-1)],
        total(values) == Value::Int(1),
    ensures
        is_sum(values, true, Value::Int(1)),
        !is_sum(values, true, Value::Missing),
{
    reveal_with_fuel(signed_sum, 3);
    assert(values.drop_last().drop_last() =~= Seq::<Value>::empty());
    assert(values.drop_last() =~= seq![Value::Int(2)]);
    assert(signed_sum(values, true) == 2);
    assert(signed_sum(values, false) == -1);
}

/// `VARIANCE` is that of the population: of one value a fraction, where that of
/// a sample would be the whole 0 of nothing to divide by.
proof fn case_variance_of_population()
    ensures
        variance_of(seq![Value::Int(5)]) != Value::Int(0),
{
    let one = seq![Value::Int(5)];
    assert(opentide_semantics::aggregate::degrees(one, Over::Population) == 1);
}

/// `PERCENTILE` reads 0 and 100, and nothing below or past them.
proof fn case_percent_bounds()
    ensures
        !past_percent(Value::Int(0)),
        !past_percent(Value::Int(100)),
        past_percent(Value::Int(-1)),
        past_percent(Value::Int(101)),
        !past_percent(Value::Missing),
{
}

/// The rows of a `TS` come newest first: the older of two is not first.
proof fn case_newest_first(a: Tuple, b: Tuple)
    requires
        a.row == seq![("$time"@, Value::Time(1))],
        b.row == seq![("$time"@, Value::Time(2))],
    ensures
        !newest_first(seq![a, b], seq![a, b]),
{
    reveal_with_fuel(opentide_semantics::value::place, 2);
    assert(value_at(a.row, "$time"@) == Value::Time(1));
    assert(value_at(b.row, "$time"@) == Value::Time(2));
    assert(compared_values(Value::Time(1), Value::Time(2)) is Before);
    let order = |x: Record, y: Record|
        order_of(value_at(x, "$time"@), value_at(y, "$time"@), true, Some(false));
    assert(order(seq![a, b][0].row, seq![a, b][1].row) is After);
}

/// `COUNT_DISTINCT` and `TOP` of one value of a constant are computed from it
/// alone; `TOP` of two is not.
proof fn case_folds(t: Told, c: Call)
    requires
        c.args@.len() == 2,
        c.args@[1].says is Number,
    ensures
        folds(t, "count_distinct"@, c),
        constant(t, c.args@[1]) == Value::Int(1) ==> folds(t, "top"@, c),
        constant(t, c.args@[1]) == Value::Int(2) ==> !folds(t, "top"@, c),
        !folds(t, "values"@, c),
        folded(
            t,
            "count_distinct"@,
            seq![Value::Int(5)],
            Value::Missing,
            Value::Missing,
            Value::Int(1),
        ),
        folded(t, "count_distinct"@, Seq::empty(), Value::Missing, Value::Missing, Value::Int(0)),
        folded(t, "top"@, seq![Value::Int(5)], Value::Int(1), Value::Missing, Value::Int(5)),
{
    reveal_with_fuel(different, 2);
    let one = seq![Value::Int(5)];
    assert(one.drop_last() =~= Seq::<Value>::empty());
    assert(different(one) =~= one);
    assert(is_extreme(one, false, Value::Int(5))) by {
        assert(one[0] == Value::Int(5));
    }
}

/// `MEDIAN` of no value is null, and `PERCENTILE` past 100.
proof fn case_percentile_nulls(t: Told, values: Seq<Value>)
    ensures
        is_percentile(t, Seq::empty(), Value::Int(50), Value::Missing),
        is_percentile(t, values, Value::Int(101), Value::Missing),
        !is_percentile(t, values, Value::Int(101), Value::Int(0)),
{
}

/// `MIN` and `MAX` of no value are null.
proof fn case_extreme_of_nothing(greatest: bool)
    ensures
        is_extreme(Seq::empty(), greatest, Value::Missing),
{
}

/// Of one value they are that value.
proof fn case_extreme_of_one(greatest: bool, v: Value)
    requires
        v == Value::Bool(true),
    ensures
        is_extreme(seq![v], greatest, v),
{
    assert(seq![v][0] == v);
}

proof fn lemma_reordered_empty()
    ensures
        reordered(Seq::empty(), Seq::empty()),
{
    let places = Seq::<int>::empty();
    let values = Seq::<Value>::empty();
    assert(is_order(places, 0));
    assert(places.map_values(|i: int| values[i]) =~= values);
}

/// `VALUES` of no value is null.
proof fn case_values_of_nothing()
    ensures
        in_any_order(Seq::empty(), Value::Missing),
{
    lemma_reordered_empty();
}

/// `TOP` of no value is null.
proof fn case_top_of_nothing(n: int, descending: bool)
    requires
        n >= 0,
    ensures
        is_top(Seq::empty(), n, descending, Value::Missing),
{
    lemma_reordered_empty();
    let none = Seq::<Value>::empty();
    assert(none.take(0) =~= none);
}

/// `SAMPLE` of more than there are takes them all.
proof fn case_sample_all(a: Value)
    ensures
        is_sample(seq![a], 5, a),
{
    let places = seq![0int];
    assert(places.no_duplicates());
    assert(places.map_values(|i: int| seq![a][i]) =~= seq![a]);
}

/// `FIRST` passes over a row that has nothing to be ordered by.
proof fn case_first_skips_null(a: Value, b: Value, pairs: Seq<(Value, Value)>)
    requires
        pairs == seq![(a, Value::Missing), (b, Value::Bool(true))],
    ensures
        is_first(pairs, false, b),
{
    reveal_with_fuel(Seq::filter, 4);
    assert(pairs.drop_last() =~= seq![(a, Value::Missing)]);
    assert(seq![(a, Value::Missing)].drop_last() =~= Seq::empty());
    let among = choosable(pairs);
    assert(among =~= seq![(b, Value::Bool(true))]);
    assert(compared_values(Value::Bool(true), Value::Bool(true)) is Tied);
    assert(none_past(among, 0, false));
}

/// Where no row has one, it gives the value of one of them.
proof fn case_first_of_unordered(a: Value, pairs: Seq<(Value, Value)>)
    requires
        pairs == seq![(a, Value::Missing)],
    ensures
        is_first(pairs, true, a),
{
    reveal_with_fuel(Seq::filter, 3);
    assert(pairs.drop_last() =~= Seq::empty());
    let among = choosable(pairs);
    assert(among =~= pairs);
    assert(compared_values(Value::Missing, Value::Missing) is Tied);
    assert(none_past(among, 0, true));
}

/// `COUNT(*)` counts rows.
proof fn case_count_rows(t: Told, cols: Columns, c: Call, rows: Seq<Record>, v: Value)
    requires
        c.name@ == "count"@,
        c.args@.len() == 0,
        aggregate_is(t, cols, c, rows, v),
    ensures
        v == Value::Int(rows.len() as int),
{
}

/// The precision of `COUNT_DISTINCT` is 3,000, and never over 40,000.
proof fn case_precision()
    ensures
        precision_of(Value::Missing) == 3000,
        precision_of(Value::Int(100000)) == 40000,
        precision_of(Value::Int(5)) == 5,
{
}

/// No value is 0 different ones, also at a precision below it.
proof fn case_distinct_of_nothing(t: Told)
    ensures
        is_distinct(t, Seq::empty(), 3000, Value::Int(0)),
        is_distinct(t, Seq::empty(), -1, Value::Int(0)),
{
}

/// One value is one, at any precision.
proof fn case_distinct_of_one(t: Told, a: Value)
    ensures
        is_distinct(t, seq![a, a], 0, Value::Int(1)),
        !is_distinct(t, seq![a, a], 0, Value::Int(2)),
{
    reveal_with_fuel(different, 3);
    let s = seq![a, a];
    assert(s.drop_last().drop_last() =~= Seq::<Value>::empty());
    assert(different(s.drop_last()) =~= seq![a]);
    assert(key(different(s.drop_last())[0]) == key(s.last()));
    assert(different(s) =~= seq![a]);
}

/// Two values below the precision are two, or what the engine answers.
proof fn case_distinct_of_two(t: Told, a: Value, b: Value)
    requires
        different(seq![a, b]).len() == 2,
    ensures
        is_distinct(t, seq![a, b], 3000, Value::Int(2)),
        !is_distinct(t, seq![a, b], 1, Value::Int(2)) || ask(
            t,
            "COUNT_DISTINCT"@,
            seq![Value::List(in_rank(different(seq![a, b]))), Value::Int(1)],
        ) == Value::Int(2),
{
}

/// A field without a later one of its name stands.
proof fn case_nothing_shadowed(t: Told, fields: Seq<Field>)
    requires
        fields.len() == 1,
    ensures
        last_named(t, fields) =~= fields,
{
    reveal_with_fuel(last_named, 2);
    reveal_with_fuel(Seq::filter, 2);
    assert(fields.drop_last() =~= Seq::empty());
    assert(seq![fields.last()] =~= fields);
}

/// `INLINE STATS`: a row in no group has no value of an aggregate.
proof fn case_inline_no_group(said: Seq<Seq<Value>>, row: int, k: int)
    ensures
        of_its_groups(Seq::empty(), said, row, k).len() == 0,
{
    reveal_with_fuel(Seq::filter, 2);
    let none = Seq::new(0, |g: int| g);
    assert(none =~= Seq::<int>::empty());
    let groups = Seq::<Group>::empty();
    let values = none.filter(|g: int| groups[g].rows.contains(row)).map_values(|g: int| said[g][k]);
    assert(values =~= Seq::<Value>::empty());
}

/// The first branch of a `FORK` is `fork1`.
proof fn case_fork_name()
    ensures
        forked(Seq::empty(), 0) == seq![(doubled("_fork"@), Value::Str("fork"@ + int_text(1)))],
{
}

/// Branches that give nothing are mixed into nothing.
proof fn case_fork_of_nothing()
    ensures
        mixed(Seq::empty(), Seq::empty()),
{
    let parts = Seq::<(int, Tuple)>::empty();
    let places = Seq::<int>::empty();
    let after = Seq::<Tuple>::empty();
    assert(picks(rows_of(parts), after, places));
}

/// `LOOKUP JOIN`: a null key joins nothing.
proof fn case_null_joins_nothing(t: Told, cols: Columns, name: Text, row: Record, other: Record)
    requires
        value_at(row, stored(cols, name)) is Missing,
    ensures
        !joins(t, cols, seq![name], row, other),
{
    reveal_with_fuel(one, 1);
    assert(seq![name][0] == name);
    assert(meet(
        asked(t, cols, row),
        opentide_esql::reading::Compare::Eq,
        value_at(row, stored(cols, seq![name][0])),
        value_at(other, seq![name][0]),
    ) is Unknown);
}

/// A row that nothing joins stays.
proof fn case_left_row_stays(t: Told, cols: Columns, index: Text, on_names: Seq<Text>, left: Tuple)
    ensures
        joined_rows(t, cols, index, on_names, left, Seq::empty()).len() == 1,
        joined_rows(t, cols, index, on_names, left, Seq::empty())[0].behind == left.behind,
{
    reveal_with_fuel(Seq::filter, 2);
}

/// `DISSECT` or `GROK` that does not match sets its names to null.
proof fn case_no_match(row: Record, cols: Columns, name: Text)
    ensures
        filled(row, cols, seq![name], Seq::empty()) == put(row, stored(cols, name), Value::Missing),
{
    reveal_with_fuel(filled, 2);
    assert(seq![name].drop_last() =~= Seq::empty());
}

/// `ENRICH` of no rows gives none.
proof fn case_enrich_nothing(said: spec_fn(Record) -> Value, before: Flow, after: Flow)
    requires
        before.rows.len() == 0,
        columns_command(said, None, before, after),
    ensures
        after.rows.len() == 0,
{
}

/// `COMPLETION` writes `completion`, and `RERANK` `_score`.
proof fn case_default_columns()
    ensures
        written_to(None, false, "completion"@) == "completion"@,
        written_to(None, false, "_score"@) == "_score"@,
{
}

/// The name before `=` is the column written.
proof fn case_assigned_column(name: String)
    ensures
        written_to(Some(name), true, "completion"@) == name@,
{
}

/// `CHANGE_POINT` of no rows gives none.
proof fn case_change_point_nothing(
    t: Told,
    at: ByteSpan,
    parts: Seq<Given>,
    before: Flow,
    after: Flow,
)
    requires
        before.rows.len() == 0,
        change_point_command(t, at, parts, before, after),
    ensures
        after.rows.len() == 0,
{
    assert forall|kept_rows: Table| #[trigger]
        change_point_reads(parts, before, kept_rows) implies kept_rows.len() == 0 by {
        lemma_reads_of_nothing(parts, before, kept_rows);
    }
}

/// `CHANGE_POINT` reads no row of no rows.
proof fn lemma_reads_of_nothing(parts: Seq<Given>, before: Flow, kept_rows: Table)
    requires
        before.rows.len() == 0,
        change_point_reads(parts, before, kept_rows),
    ensures
        kept_rows.len() == 0,
{
    assert forall|places: Seq<int>| #[trigger]
        picks(before.rows, kept_rows, places) implies places.len() == 0 by {
        if places.len() > 0 {
            let first = places[0];
            assert(0 <= first && first < before.rows.len());
            assert(false);
        }
    }
}

/// `CHANGE_POINT` of its value alone reads the first 1,000 rows of 1,001; one
/// that says more reads at least 1,000 of them.
proof fn case_change_point_cut(parts: Seq<Given>, before: Flow, kept_rows: Table)
    requires
        before.rows.len() == 1001,
        change_point_reads(parts, before, kept_rows),
    ensures
        parts.len() == 1 ==> kept_rows.len() == 1000,
        kept_rows.len() >= 1000,
{
    if parts.len() == 1 {
        let sorted = choose|sorted: Table| #[trigger]
            in_order(before.rows, sorted, by_key(before.cols)) && kept_rows == taken_first(
                sorted,
                1000,
            );
        assert(sorted.len() == 1001);
    }
}

/// `SAMPLE` may give no row.
proof fn case_sample_may_give_none(before: Flow, after: Flow)
    requires
        after.cols == before.cols,
        after.series == before.series,
        after.rows.len() == 0,
    ensures
        sample_command(before, after),
{
    assert(picks(before.rows, after.rows, Seq::empty()));
}

/// And it may give every row.
proof fn case_sample_may_give_all(a: Tuple, before: Flow)
    requires
        before.rows == seq![a],
    ensures
        sample_command(before, before),
{
    let places = seq![0int];
    assert(places.no_duplicates());
    assert(picks(before.rows, before.rows, places));
}

/// `DEDUP` of no rows gives none.
proof fn case_dedup_nothing(before: Flow, after: Flow)
    requires
        before.rows.len() == 0,
        dedup_command(before, after),
    ensures
        after.rows.len() == 0,
{
}

/// `SHOW` and the commands nobody reads give as many rows as the answer lists.
proof fn case_show(t: Told, at: ByteSpan, before: Flow, after: Flow)
    requires
        told_table(t, at, before, after),
    ensures
        after.rows.len() == listed(
            ask(t, "ESQL_COMMAND"@, seq![text_at(t, at), as_list(before.cols, before.rows)]),
        ).len(),
{
}

/// `IN (FROM …)` of a subquery with no rows compares with nothing.
proof fn case_in_of_nothing(values: Seq<Value>)
    requires
        reordered(Seq::empty(), values),
    ensures
        values.len() == 0,
{
}

/// A `FROM` of one subquery is no union, and one of a subquery beside an index
/// is one.
proof fn case_union(of: Source)
    ensures
        of.indices@.len() == 0 && of.subqueries@.len() == 1 ==> !is_union(of),
        of.indices@.len() == 1 && of.subqueries@.len() == 1 ==> is_union(of),
        of.subqueries@.len() == 0 ==> !is_union(of),
{
}

/// A subquery of a union whose last `SORT` has no `LIMIT` after it is cut at
/// 10,000 rows; alone it is not.
proof fn case_unbounded_sort_cut(of: Pipeline, full: Flow, out: Flow)
    requires
        unbounded_sort(of.steps@),
        full.rows.len() == 10201,
    ensures
        as_subquery(of, true, full, out) ==> out.rows.len() == 10000,
        as_subquery(of, false, full, out) ==> out.rows.len() == 10201,
{
}

/// The first `LIMIT` of a pipeline is the first its rows meet, and one after a
/// `LIMIT` or a `FORK` is not.
proof fn case_first_cut(steps: Seq<Step>)
    requires
        steps.len() == 2,
        steps[0].does is Fork || (steps[0].does matches Does::Limit(_, by) && by@.len() == 0),
    ensures
        first_cut(steps, 0),
        !first_cut(steps, 1),
{
    assert(cuts_or_unites(steps[0]));
}

/// `@timestamp` that a query writes itself is not the events' time.
proof fn case_clock_written(cols: Columns, c: Column)
    ensures
        !on_the_clock(Columns { known: cols.known.insert("@timestamp"@, c), ..cols }),
{
    assert(Columns { known: cols.known.insert("@timestamp"@, c), ..cols }.known.contains_key(
        "@timestamp"@,
    ));
}

/// A `SORT` or a `STATS` among the steps of a pipeline orders it.
proof fn case_orders(of: Pipeline, i: int)
    requires
        0 <= i < of.steps@.len(),
        of.steps@[i].does is Sort || of.steps@[i].does is Stats,
    ensures
        orders_in(of, of.steps@.len()),
{
    lemma_orders_from(of, i, of.steps@.len());
}

/// What a step orders orders the steps from it on.
proof fn lemma_orders_from(of: Pipeline, i: int, n: nat)
    requires
        0 <= i < n <= of.steps@.len(),
        step_orders(of, i),
    ensures
        orders_in(of, n),
    decreases n,
{
    if i < n - 1 {
        lemma_orders_from(of, i, (n - 1) as nat);
    }
}

/// A query run without a rule's limit is run as it is written, and one that is
/// not aggregating has the rule's limit put after it.
proof fn case_put_after(t: Told, of: Query, n: nat)
    ensures
        put_after(t, of, None) is None,
        !aggregating(of.main.steps@) ==> put_after(t, of, Some(n)) == Some(n),
{
}

} // verus!
