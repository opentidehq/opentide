//! What branches, joins, lookups and correlations mean.
//!
//! A condition is a `spec_fn(Event) -> bool`, a subquery or the stages of a
//! branch a relation between events, an aggregate function a relation between
//! a group's events and its one row. Pages are those of
//! `library.humio.com/crowdstrike-query-language/`, by their names.
//!
//! No page of a function here says in which order the events come out, save
//! `readFile()`, so every other stage allows any order.
//!
//! Only ghost code: a normal build has none of it.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, fold, glob};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, Text, Value, key, keys, scaled, texts, two_to, value_at,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

// ----- Words that several stages share -----
/// Each event makes its own events, apart from the others, and what they all
/// make comes in any order.
pub open spec fn each_makes(
    before: Events,
    makes: spec_fn(Event, Events) -> bool,
    after: Events,
) -> bool {
    exists|made: Seq<Events>|
        #![trigger made.flatten()]
        made.len() == before.len() && (forall|i: int|
            0 <= i < before.len() ==> makes(before[i], #[trigger] made[i])) && in_any_order(
            made.flatten(),
            after,
        )
}

/// `at` takes the best of the numbers below `n` that meet: each once, at most
/// `most` of them, all of them where no more meet, and none is left out that is
/// better than one taken. Which of two equals is taken is the engine's pick.
pub open spec fn takes(
    at: Seq<int>,
    n: nat,
    meets: spec_fn(int) -> bool,
    better: spec_fn(int, int) -> bool,
    most: nat,
) -> bool {
    &&& at.len() <= most
    &&& forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < n && meets(at[i])
    &&& forall|i: int, j: int| 0 <= i < j < at.len() ==> #[trigger] at[i] != #[trigger] at[j]
    &&& forall|j: int| 0 <= j < n && #[trigger] meets(j) && !at.contains(j) ==> at.len() == most
    &&& forall|i: int, j: int|
        0 <= i < at.len() && 0 <= j < n && meets(j) && !at.contains(j) ==> !#[trigger] better(
            j,
            at[i],
        )
}

/// No row is better than another.
pub open spec fn no_better() -> spec_fn(int, int) -> bool {
    |a: int, b: int| false
}

/// Two fields that link: both there, and one value. "Values are basically
/// strings" (syntax-expressions), so a key is its text, compared exactly.
pub open spec fn both_have(a: Value, b: Value) -> bool {
    there(a) && there(b) && same(a, b)
}

/// The fields of an event and the keys of a row hold the same values, pair by
/// pair. "Field and column must have the same length, are matched in order and
/// must all match" (functions-match).
pub open spec fn keys_meet(e: Event, fields: Seq<Text>, row: Event, names: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < fields.len() ==> both_have(e(#[trigger] fields[i]), row(names[i]))
}

/// Which columns or fields a parameter `include` names.
pub ghost enum Include {
    /// None was given where that means all of them, or `*`.
    All,
    /// These.
    Only(Seq<Text>),
}

/// The columns a row is read with: those of `include`.
pub open spec fn only(row: Event, include: Include) -> Event {
    |name: Text|
        match include {
            Include::All => row(name),
            Include::Only(names) => if names.contains(name) {
                row(name)
            } else {
                Value::Missing
            },
        }
}

// ----- case and match -----
/// A branch of `case`, or of `field match`: "Each clause is a pipeline"
/// (syntax-conditional).
pub ghost struct Branch {
    /// What the branch asks of the event first.
    pub guard: spec_fn(Event) -> bool,
    /// The stages after that.
    pub rest: spec_fn(Events, Events) -> bool,
}

/// "A clause matches if its pipeline returns events" (syntax-conditional): this
/// one may give none for the event.
pub open spec fn may_decline(b: Branch, e: Event) -> bool {
    !(b.guard)(e) || (b.rest)(seq![e], Seq::empty())
}

/// What `case` may make of one event: "The clauses are evaluated from top to
/// bottom, one at a time, until a clause matches. This evaluation happens
/// independently for each event" and "If no clause matches, the event is
/// dropped" (syntax-conditional). A `*` clause is one whose guard always holds.
pub open spec fn case_event(branches: Seq<Branch>, e: Event, made: Events) -> bool {
    ||| made.len() == 0 && forall|i: int|
        0 <= i < branches.len() ==> may_decline(#[trigger] branches[i], e)
    ||| exists|i: int|
        0 <= i < branches.len() && made.len() > 0 && ((#[trigger] branches[i]).guard)(e) && (
        branches[i].rest)(seq![e], made) && forall|j: int|
            0 <= j < i ==> may_decline(#[trigger] branches[j], e)
}

/// `case { … ; … }` (syntax-conditional).
pub open spec fn case(q: Asked, before: Events, branches: Seq<Branch>, after: Events) -> bool {
    each_makes(before, |e: Event, made: Events| case_event(branches, e, made), after)
}

/// What stands before `=>` in `field match { … }`.
pub ghost enum Guard {
    /// `*` or `true`: "equivalent and matches everything" (syntax-conditional).
    Every,
    /// `"*"` or `**`: "match if the field exists" (syntax-conditional).
    Exists,
    /// A value, a regular expression or a filter function of the field.
    Test(spec_fn(Value) -> bool),
}

/// Whether what the field holds meets a guard.
pub open spec fn meets_guard(guard: Guard, v: Value) -> bool {
    match guard {
        Guard::Every => true,
        Guard::Exists => there(v),
        Guard::Test(test) => test(v),
    }
}

/// The clauses of `field match { … }` as branches of `case`.
pub open spec fn branches_of(
    field: Text,
    clauses: Seq<(Guard, spec_fn(Events, Events) -> bool)>,
) -> Seq<Branch> {
    clauses.map_values(
        |c: (Guard, spec_fn(Events, Events) -> bool)|
            Branch { guard: |e: Event| meets_guard(c.0, e(field)), rest: c.1 },
    )
}

/// `field match { … }`: "LogScale will apply each clause from top to bottom until
/// one returns a value"; "any events that do not match any of the explicit
/// clauses will be dropped" (syntax-conditional).
pub open spec fn match_on(
    q: Asked,
    before: Events,
    field: Text,
    clauses: Seq<(Guard, spec_fn(Events, Events) -> bool)>,
    after: Events,
) -> bool {
    case(q, before, branches_of(field, clauses), after)
}

// ----- join -----
/// `max`: "defaults to max=1" (functions-join).
pub open spec fn join_max() -> nat {
    1
}

/// `limit`: "Optional … 100000" (functions-join).
pub open spec fn join_limit() -> nat {
    100000
}

/// "Specifies the maximum number of rows in the subquery" (functions-join). No
/// page says which rows are left out.
pub open spec fn within_limit(rows: Events, limit: nat, kept: Events) -> bool {
    exists|at: Seq<int>|
        #![trigger at.len()]
        takes(at, rows.len(), |j: int| true, no_better(), limit) && kept == at.map_values(
            |j: int| rows[j],
        )
}

/// `include`: "those fields are extracted from the result of the subquery, and
/// added to matching events. For events in the subquery that do not have one or
/// more of the named include fields, the output will be the empty string"
/// (functions-join).
pub open spec fn joined(e: Event, row: Event, include: Seq<Text>) -> Event {
    |name: Text|
        if include.contains(name) {
            if there(row(name)) {
                row(name)
            } else {
                Value::Str(Seq::empty())
            }
        } else {
            e(name)
        }
}

/// What a join makes of one event: "If a subquery has multiple events with the
/// same join key, then up to max rows are emitted"; with `mode=left` "events
/// that do not match the join key(s) will also be let through" (functions-join).
pub open spec fn join_event(
    rows: Events,
    field: Seq<Text>,
    names: Seq<Text>,
    include: Seq<Text>,
    max: nat,
    left: bool,
    e: Event,
    made: Events,
) -> bool {
    exists|at: Seq<int>|
        #![trigger at.len()]
        takes(at, rows.len(), |j: int| keys_meet(e, field, rows[j], names), no_better(), max)
            && if at.len() == 0 {
            made =~= if left {
                seq![e]
            } else {
                Seq::empty()
            }
        } else {
            made =~= at.map_values(|j: int| joined(e, rows[j], include))
        }
}

/// `join(query={…}, field=…, key=…)`: "Joins two LogScale searches"
/// (functions-join). `source` are the events the subquery reads, those of its own
/// window and repository (`start`, `end`, `repo`, `view`); `names` is `key`,
/// which "defaults to the value of field".
pub open spec fn join(
    q: Asked,
    before: Events,
    source: Events,
    query: spec_fn(Events, Events) -> bool,
    field: Seq<Text>,
    names: Seq<Text>,
    include: Seq<Text>,
    max: nat,
    limit: nat,
    left: bool,
    after: Events,
) -> bool {
    exists|result: Events, rows: Events|
        #![trigger query(source, result), within_limit(result, limit, rows)]
        query(source, result) && within_limit(result, limit, rows) && each_makes(
            before,
            |e: Event, made: Events| join_event(rows, field, names, include, max, left, e, made),
            after,
        )
}

/// `!join(…)`: "implying the inverse of the result"; "The include parameter is
/// not supported when using a negated join" (functions-join).
pub open spec fn join_not(
    q: Asked,
    before: Events,
    source: Events,
    query: spec_fn(Events, Events) -> bool,
    field: Seq<Text>,
    names: Seq<Text>,
    limit: nat,
    after: Events,
) -> bool {
    exists|result: Events, rows: Events|
        #![trigger query(source, result), within_limit(result, limit, rows)]
        query(source, result) && within_limit(result, limit, rows) && each_makes(
            before,
            |e: Event, made: Events|
                made =~= if exists|j: int|
                    0 <= j < rows.len() && keys_meet(e, field, #[trigger] rows[j], names) {
                    Seq::empty()
                } else {
                    seq![e]
                },
            after,
        )
}

// ----- selfJoinFilter and selfJoin -----
/// The event has each field of the key: "they must all exist in an event, for it
/// to be valid" (functions-selfjoinfilter).
pub open spec fn keyed(e: Event, fields: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < fields.len() ==> there(e(#[trigger] fields[i]))
}

/// The event meets one of the `where` clauses.
pub open spec fn meets_any(e: Event, clauses: Seq<spec_fn(Event) -> bool>) -> bool {
    exists|c: int| 0 <= c < clauses.len() && (#[trigger] clauses[c])(e)
}

/// The event meets each of the `where` clauses.
pub open spec fn meets_all(e: Event, clauses: Seq<spec_fn(Event) -> bool>) -> bool {
    forall|c: int| 0 <= c < clauses.len() ==> (#[trigger] clauses[c])(e)
}

/// Some event with the key of `e` meets the clause.
pub open spec fn clause_met(
    before: Events,
    e: Event,
    fields: Seq<Text>,
    clause: spec_fn(Event) -> bool,
) -> bool {
    exists|k: int|
        0 <= k < before.len() && keys_meet(e, fields, #[trigger] before[k], fields) && clause(
            before[k],
        )
}

/// "Selects the events X where some other A, B, and C events exist with the same
/// keys, but X itself does not have to be an A, B or C. Enabling prefilter means
/// yes, X does have to be an A, B, or C" (functions-selfjoinfilter).
pub open spec fn has_the_key(
    before: Events,
    fields: Seq<Text>,
    clauses: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    e: Event,
) -> bool {
    &&& keyed(e, fields)
    &&& prefilter ==> meets_any(e, clauses)
    &&& forall|c: int|
        0 <= c < clauses.len() ==> clause_met(before, e, fields, #[trigger] clauses[c])
}

/// Which events the filter may let through: "the result can contain false
/// positives, but there will be no false negative result". A wrong one is a
/// wrong key: the filter "lets all events that have one of the determined IDs
/// pass through" (functions-selfjoinfilter).
pub open spec fn may_pass(
    before: Events,
    fields: Seq<Text>,
    clauses: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    passes: spec_fn(Event) -> bool,
) -> bool {
    &&& forall|i: int|
        0 <= i < before.len() && has_the_key(
            before,
            fields,
            clauses,
            prefilter,
            #[trigger] before[i],
        ) ==> passes(before[i])
    &&& forall|i: int|
        0 <= i < before.len() && passes(#[trigger] before[i]) ==> keyed(before[i], fields) && (
        prefilter ==> meets_any(before[i], clauses))
    &&& forall|i: int, j: int|
        0 <= i < before.len() && 0 <= j < before.len() && passes(#[trigger] before[i]) && keys_meet(
            before[i],
            fields,
            #[trigger] before[j],
            fields,
        ) && (prefilter ==> meets_any(before[j], clauses)) ==> passes(before[j])
}

/// `selfJoinFilter(field, where=[…], prefilter)` (functions-selfjoinfilter).
pub open spec fn self_join_filter(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    clauses: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    after: Events,
) -> bool {
    exists|passes: spec_fn(Event) -> bool|
        #![trigger may_pass(before, fields, clauses, prefilter, passes)]
        may_pass(before, fields, clauses, prefilter, passes) && in_any_order(
            before.filter(passes),
            after,
        )
}

/// `!selfJoinFilter(…)`: "implying the inverse of the result"
/// (functions-selfjoinfilter): the events the filter does not let through.
pub open spec fn self_join_filter_not(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    clauses: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    after: Events,
) -> bool {
    exists|passes: spec_fn(Event) -> bool|
        #![trigger may_pass(before, fields, clauses, prefilter, passes)]
        may_pass(before, fields, clauses, prefilter, passes) && in_any_order(
            before.filter(|e: Event| !passes(e)),
            after,
        )
}

/// The keys `selfJoin()` has by itself: "Default is 20,000" (functions-selfjoin).
pub open spec fn self_join_keys() -> nat {
    20000
}

/// The row of a group: the key's fields, and what the aggregate made.
pub open spec fn under_key(made: Event, of: Event, fields: Seq<Text>) -> Event {
    |name: Text|
        if fields.contains(name) {
            of(name)
        } else {
            made(name)
        }
}

/// The events that have the key of `of`.
pub open spec fn group_of(events: Events, fields: Seq<Text>, of: Event) -> Events {
    events.filter(|e: Event| keys_meet(of, fields, e, fields))
}

/// The row of the group that has the key of `of`.
pub open spec fn group_row(
    events: Events,
    fields: Seq<Text>,
    of: Event,
    aggregate: spec_fn(Events, Event) -> bool,
    row: Event,
) -> bool {
    exists|made: Event| #[trigger]
        aggregate(group_of(events, fields, of), made) && row == under_key(made, of, fields)
}

/// One row for each key, of at most `limit` keys: "These limits apply to the
/// number of join key values" (functions-selfjoin). No page says which keys are
/// left out.
pub open spec fn grouped(
    events: Events,
    fields: Seq<Text>,
    limit: nat,
    aggregate: spec_fn(Events, Event) -> bool,
    rows: Events,
) -> bool {
    // Each key is counted at the first event that has it.
    let first = |j: int|
        keyed(events[j], fields) && forall|k: int|
            0 <= k < j ==> !keys_meet(#[trigger] events[k], fields, events[j], fields);
    exists|at: Seq<int>|
        #![trigger at.len()]
        takes(at, events.len(), first, no_better(), limit) && rows.len() == at.len() && forall|
            i: int,
        |
            0 <= i < at.len() ==> group_row(
                events,
                fields,
                events[at[i]],
                aggregate,
                #[trigger] rows[i],
            )
}

/// `selfJoin(field, where=[…], collect|select, prefilter, postfilter, limit)`:
/// the events of the keys that meet every clause are "passed into the
/// GroupBy()", which "uses either collect() or selectLast()" (functions-selfjoin):
/// `aggregate`. `postfilter` asks to "re-run the and of the where clauses after
/// collating results": `again` is that and, asked of a row.
pub open spec fn self_join(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    clauses: Seq<spec_fn(Event) -> bool>,
    prefilter: bool,
    postfilter: bool,
    limit: nat,
    aggregate: spec_fn(Events, Event) -> bool,
    again: spec_fn(Event) -> bool,
    after: Events,
) -> bool {
    exists|passed: Events, rows: Events|
        #![trigger
            self_join_filter(q, before, fields, clauses, prefilter, passed),
            grouped(passed, fields, limit, aggregate, rows)]
        self_join_filter(q, before, fields, clauses, prefilter, passed) && grouped(
            passed,
            fields,
            limit,
            aggregate,
            rows,
        ) && if postfilter {
            in_any_order(rows.filter(again), after)
        } else {
            after == rows
        }
}

// ----- match and matchAsArray -----
/// `mode` (functions-match).
pub ghost enum Mode {
    /// `string`, the default: "exact string matching".
    Exact,
    /// "The key is interpreted as a CIDR subnet".
    Cidr,
    /// The value in the file "is interpreted as a globbing pattern".
    Glob,
}

/// The table and the parameters of `match()` or `matchAsArray()`.
pub ghost struct Lookup {
    /// `field`: the event's fields.
    pub fields: Seq<Text>,
    /// `column`, which "defaults to the field parameter".
    pub columns: Seq<Text>,
    /// `mode`.
    pub mode: Mode,
    /// `ignoreCase`, false unless given.
    pub ignore_case: bool,
    /// `include`: "If no argument is given, include all columns, except the key
    /// columns".
    pub include: Include,
    /// `nrows`, `max` being `match_most_rows()`.
    pub nrows: nat,
    /// `strict`, true unless given.
    pub strict: bool,
}

/// `nrows`: "optional … 1" (functions-match).
pub open spec fn match_rows() -> nat {
    1
}

/// `nrows=max`: "Use the maximum number of matches. Maximum 500"
/// (functions-match).
pub open spec fn match_most_rows() -> nat {
    500
}

/// How `ignoreCase` folds: A to Z, or all of Unicode (the open `cql:ignore_case`).
pub open spec fn ignoring_case(q: Asked) -> Case {
    if second(q.env, "cql:ignore_case"@) {
        Case::Simple
    } else {
        Case::Ascii
    }
}

/// A pattern of `mode=glob`: "You must add the * to the beginning and end of the
/// string" (functions-match); `*` "cannot be escaped" (syntax-operators).
pub open spec fn stars(pattern: Text) -> Seq<Piece> {
    pattern.map_values(
        |c: char|
            if c == '*' {
                Piece::Run
            } else {
                Piece::Is(seq![c])
            },
    )
}

/// Whether a value of the event meets the value of a column (functions-match).
pub open spec fn meets_cell(mode: Mode, case: Case, v: Value, cell: Value) -> bool {
    &&& there(v)
    &&& there(cell)
    &&& match mode {
        Mode::Exact => fold(case, text_of(v)) == fold(case, text_of(cell)),
        Mode::Cidr => in_network(Value::Str(text_of(v)), Value::Str(text_of(cell))) == Truth::True,
        Mode::Glob => glob(fold(case, text_of(v)), stars(fold(case, text_of(cell)))),
    }
}

/// Whether an event matches a row: every field its column.
pub open spec fn row_meets(q: Asked, t: Lookup, e: Event, row: Event) -> bool {
    let case = if t.ignore_case {
        ignoring_case(q)
    } else {
        Case::Exact
    };
    forall|i: int|
        0 <= i < t.fields.len() ==> meets_cell(
            t.mode,
            case,
            e(#[trigger] t.fields[i]),
            row(t.columns[i]),
        )
}

/// How narrow a subnet is: the length of its prefix.
pub open spec fn prefix_length(network: Value) -> nat {
    match read_network(text_of(network)) {
        Some((six, _, None)) => if six {
            128
        } else {
            32
        },
        Some((_, _, Some(length))) => length,
        None => 0,
    }
}

/// Whether row `j` is taken before row `i` where both match: "the last matching
/// row in the file" is used; of subnets "the most specific one is selected or an
/// arbitrary one"; of patterns "according to their Unicode (or lexicographical)
/// order", the first (functions-match).
pub open spec fn preferred(t: Lookup, rows: Events, j: int, i: int) -> bool {
    let column = t.columns[0];
    match t.mode {
        Mode::Exact => j > i,
        Mode::Cidr => prefix_length(rows[j](column)) > prefix_length(rows[i](column)),
        Mode::Glob => texts(text_of(rows[j](column)), text_of(rows[i](column))) == Order::Before,
    }
}

/// The rows of the table an event is matched with: at most `nrows`, the preferred
/// ones.
pub open spec fn found(q: Asked, rows: Events, t: Lookup, e: Event, at: Seq<int>) -> bool {
    takes(
        at,
        rows.len(),
        |j: int| row_meets(q, t, e, rows[j]),
        |j: int, i: int| preferred(t, rows, j, i),
        t.nrows,
    )
}

/// Whether `include` takes a column: what it names, or else every column but the
/// keys.
pub open spec fn taken_column(t: Lookup, column: Text) -> bool {
    match t.include {
        Include::All => !t.columns.contains(column),
        Include::Only(names) => names.contains(column),
    }
}

/// The columns of a row in the event.
pub open spec fn enriched(e: Event, row: Event, t: Lookup) -> Event {
    |name: Text|
        if taken_column(t, name) && there(row(name)) {
            row(name)
        } else {
            e(name)
        }
}

/// What `match()` makes of one event: "Each matching row will generate a separate
/// event"; strict "selects only the events that match a key in the file; if false
/// lets all events through" (functions-match).
pub open spec fn match_event(q: Asked, rows: Events, t: Lookup, e: Event, made: Events) -> bool {
    exists|at: Seq<int>|
        #![trigger at.len()]
        found(q, rows, t, e, at) && if at.len() == 0 {
            made =~= if t.strict {
                Seq::empty()
            } else {
                seq![e]
            }
        } else {
            made =~= at.map_values(|j: int| enriched(e, rows[j], t))
        }
}

// ---- A key with more rows than are taken
/// What LogScale is told of such an event: the text of the call, the column that is added,
/// and the event's fields of the key.
pub open spec fn row_inputs(written: Text, column: Text, e: Event, fields: Seq<Text>) -> Seq<
    Value,
> {
    seq![Value::Str(written), Value::Str(column)] + fields.map_values(|name: Text| e(name))
}

/// What an included column holds where the event's key has more rows than `nrows`: what
/// LogScale answers. The page says which row is taken ("the function will use the last
/// matching row in the file", functions-match), and the rows of a plan's reference have no
/// places, so a module cannot tell which one that is.
pub open spec fn row_answer(
    vendor: Env,
    written: Text,
    column: Text,
    e: Event,
    fields: Seq<Text>,
) -> Value {
    one(answer(vendor, "match row"@, row_inputs(written, column, e, fields)))
}

/// Whether more rows meet the event than are taken.
pub open spec fn crowded(q: Asked, rows: Events, t: Lookup, e: Event) -> bool {
    exists|at: Seq<int>| #[trigger]
        at.no_duplicates() && at.len() > t.nrows && forall|i: int|
            0 <= i < at.len() ==> 0 <= #[trigger] at[i] < rows.len() && row_meets(
                q,
                t,
                e,
                rows[at[i]],
            )
}

/// The event with each included column as LogScale answers it.
pub open spec fn answered(e: Event, t: Lookup, asked: spec_fn(Text) -> Value) -> Event {
    |name: Text|
        if taken_column(t, name) {
            asked(name)
        } else {
            e(name)
        }
}

/// What `match()` of one row makes of one event, where a module cannot place the rows: the
/// event with what LogScale answers where the key has more rows than one, and else as
/// [`match_event`].
pub open spec fn match_event_counted(
    q: Asked,
    rows: Events,
    t: Lookup,
    e: Event,
    made: Events,
    asked: spec_fn(Text) -> Value,
) -> bool {
    if crowded(q, rows, t, e) {
        made =~= seq![answered(e, t, asked)]
    } else {
        match_event(q, rows, t, e, made)
    }
}

/// `match(file|table, …)`: `rows` are the file's in its order, or those of the
/// table `defineTable()` made (functions-match).
pub open spec fn match_table(
    q: Asked,
    before: Events,
    rows: Events,
    t: Lookup,
    after: Events,
) -> bool {
    each_makes(before, |e: Event, made: Events| match_event(q, rows, t, e, made), after)
}

/// `!match(…)`, and `!matchAsArray(…)`: "passes through events with no matching
/// entry … No column data from the lookup file is added" (functions-match).
pub open spec fn match_table_not(
    q: Asked,
    before: Events,
    rows: Events,
    t: Lookup,
    after: Events,
) -> bool {
    each_makes(
        before,
        |e: Event, made: Events|
            made =~= if exists|j: int|
                0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]) {
                Seq::empty()
            } else {
                seq![e]
            },
        after,
    )
}

/// The field of an array that holds a column of its `i`th row.
pub open spec fn element(array: Text, i: int, column: Text) -> Text {
    nth(array, i as nat) + seq!['.'] + column
}

/// The event with the rows found in its array `asArray`: "adds matching rows to
/// the original event" (functions-matchasarray).
pub open spec fn holds_rows(
    e: Event,
    made: Event,
    rows: Events,
    at: Seq<int>,
    t: Lookup,
    array: Text,
) -> bool {
    &&& forall|i: int, column: Text|
        0 <= i < at.len() && taken_column(t, column) && there(rows[at[i]](column)) ==> made(
            #[trigger] element(array, i, column),
        ) == rows[at[i]](column)
    &&& forall|name: Text|
        (forall|i: int, column: Text|
            0 <= i < at.len() && taken_column(t, column) && there(rows[at[i]](column)) ==> name
                != #[trigger] element(array, i, column)) ==> #[trigger] made(name) == e(name)
}

/// `matchAsArray(…, nrows, asArray)`: one event for one; "the latest nrows are
/// selected", and "match order may vary". It "only supports exact matching", and
/// `strict` is that of `match()` (functions-matchasarray). `array` is `asArray`
/// without its `[]`.
pub open spec fn match_as_array(
    q: Asked,
    before: Events,
    rows: Events,
    t: Lookup,
    array: Text,
    after: Events,
) -> bool {
    let t = Lookup { mode: Mode::Exact, ..t };
    each_makes(
        before,
        |e: Event, made: Events|
            exists|at: Seq<int>|
                #![trigger at.len()]
                found(q, rows, t, e, at) && if at.len() == 0 {
                    made =~= if t.strict {
                        Seq::empty()
                    } else {
                        seq![e]
                    }
                } else {
                    made.len() == 1 && holds_rows(e, made[0], rows, at, t, array)
                },
        after,
    )
}

// ----- readFile and defineTable -----
/// `readFile(file, include, limit)`: "The files or tables will be outputted in
/// the order specified … the rows will be outputted as events in the order they
/// are in the file or table"; "Using the function later in the query will always
/// discard anything before it" (functions-readfile).
pub open spec fn read_file(
    q: Asked,
    before: Events,
    files: Seq<Events>,
    include: Include,
    limit: Option<nat>,
    after: Events,
) -> bool {
    let all = files.flatten().map_values(|row: Event| only(row, include));
    after =~= match limit {
        Some(n) => if n < all.len() {
            all.take(n as int)
        } else {
            all
        },
        None => all,
    }
}

/// The table `defineTable(query={…}, include=[…])` makes: "Executes a subquery
/// that generates an in-memory, ad-hoc table based on its results"
/// (functions-definetable). No page says in which order it has its rows.
pub open spec fn table_of(
    q: Asked,
    source: Events,
    query: spec_fn(Events, Events) -> bool,
    include: Include,
    table: Events,
) -> bool {
    exists|result: Events| #[trigger]
        query(source, result) && in_any_order(
            result.map_values(|row: Event| only(row, include)),
            table,
        )
}

/// `defineTable(…) | …`: "Must Come Before Main query", and the table is "Used
/// to reference the table in other functions within the primary query"
/// (functions-definetable): the events go on as they are, and a function that
/// names the table reads what [`table_of`] gives.
pub open spec fn define_table(q: Asked, before: Events, after: Events) -> bool {
    after == before
}

/// A row of a lookup file as an event: its columns, none of them empty.
pub open spec fn file_row(row: Record) -> Event {
    |name: Text|
        if name.len() == 0 {
            Value::Map(stored(row))
        } else {
            value_at(stored(row), name)
        }
}

// ----- the pipeline, saved searches, parameters -----
/// "Each expression separated by a pipe": each stage is given what the one before
/// it gave (query-operation-pipeline).
pub open spec fn pipeline(
    stages: Seq<spec_fn(Events, Events) -> bool>,
    before: Events,
    after: Events,
) -> bool {
    exists|between: Seq<Events>|
        #![trigger between.len()]
        between.len() == stages.len() + 1 && between[0] == before && between.last() == after
            && forall|i: int|
            0 <= i < stages.len() ==> (#[trigger] stages[i])(between[i], between[i + 1])
}

/// The glob `*`, what a parameter without a value is (syntax-fields-user-input).
pub open spec fn anything() -> Value {
    Value::Str(seq!['*'])
}

/// What `?name` stands for in a saved search: the argument of the call, else its
/// default `?{name=value}`, else `*` (syntax-function-user,
/// syntax-fields-user-input).
pub open spec fn argument(args: Map<Text, Value>, defaults: Map<Text, Value>, name: Text) -> Value {
    if args.contains_key(name) {
        args[name]
    } else if defaults.contains_key(name) {
        defaults[name]
    } else {
        anything()
    }
}

/// `$name(…)`: the stages of the saved search in the call's place, "a prefix of
/// another query" (syntax-function-user). `body` are those stages, given what
/// each of its parameters stands for.
pub open spec fn saved_search(
    q: Asked,
    before: Events,
    body: spec_fn(spec_fn(Text) -> Value) -> spec_fn(Events, Events) -> bool,
    defaults: Map<Text, Value>,
    args: Map<Text, Value>,
    after: Events,
) -> bool {
    (body(|name: Text| argument(args, defaults, name)))(before, after)
}

/// What `?name` stands for in the query that is run: the value `given`, or else:
/// "Default values are only supported for saved searches. Within the user
/// interface or dashboards, the glob * value is used"
/// (syntax-fields-user-input). Which of the two reads a default is the open
/// `cql:parameter_default`.
pub open spec fn parameter(q: Asked, given: Option<Value>, default: Option<Value>) -> Value {
    match given {
        Some(v) => v,
        None => match default {
            Some(v) => if second(q.env, "cql:parameter_default"@) {
                anything()
            } else {
                v
            },
            None => anything(),
        },
    }
}

// ----- correlate -----
/// A named query of `correlate()`.
pub ghost struct Node {
    /// Its name, the prefix of its fields.
    pub name: Text,
    /// Its filters, and what they set, without its links.
    pub query: spec_fn(Events, Events) -> bool,
    /// Its `include`.
    pub include: Include,
}

/// `field <=> other.other_field`: events that "share a value in particular
/// fields" (functions-correlate).
pub ghost struct Link {
    /// The query that writes it, by its number; of no use in an aggregation.
    pub node: int,
    /// Its field.
    pub field: Text,
    /// The query it names.
    pub other: int,
    /// The field there.
    pub other_field: Text,
}

/// `"Name +5m"`: the time of the event of a query, and an offset in milliseconds
/// (functions-correlate).
pub ghost struct Anchor {
    /// The query.
    pub node: int,
    /// The offset.
    pub offset: int,
}

/// A query of `aggregation=[…]`.
pub ghost struct Extra {
    /// Its name, the prefix of its fields.
    pub name: Text,
    /// Its filters.
    pub query: spec_fn(Events, Events) -> bool,
    /// Its links, which "filter only against values already established".
    pub links: Seq<Link>,
    /// `after`.
    pub after: Option<Anchor>,
    /// `before`.
    pub before: Option<Anchor>,
    /// Its aggregate: one row of the events it counts, of none too.
    pub aggregate: spec_fn(Events, Event) -> bool,
}

/// A call of `correlate()`. Times are in milliseconds.
pub ghost struct Correlate {
    /// The named queries, in the order written.
    pub nodes: Seq<Node>,
    /// The links of all of them.
    pub links: Seq<Link>,
    /// `globalConstraints`.
    pub global: Seq<Text>,
    /// `sequence`, false unless given.
    pub sequence: bool,
    /// `sequenceBy`, `by_time()` unless given.
    pub sequence_by: Seq<Text>,
    /// `jitterTolerance`.
    pub jitter: Option<int>,
    /// `within`.
    pub within: Option<int>,
    /// `maxPerRoot`, `per_root()` unless given.
    pub per_root: nat,
    /// `root`, by its number: "first query" unless given.
    pub root: int,
    /// `includeMatchesOnceOnly`, false unless given.
    pub once: bool,
    /// `includeConstraintValues`, true unless given.
    pub include_constraints: bool,
    /// `aggregation`.
    pub aggregations: Seq<Extra>,
}

/// `maxPerRoot`: "optional … 1" (functions-correlate).
pub open spec fn per_root() -> nat {
    1
}

/// `sequenceBy`: "Defaults to the timestamp" (functions-correlate).
pub open spec fn by_time() -> Seq<Text> {
    seq!["@timestamp"@]
}

/// A match: for each query, the event it was made of, and which of the events
/// the query made of that one.
pub type Pick = Seq<(int, int)>;

/// What a query made of each event.
pub type Made = Seq<Events>;

/// A query makes its events of each event by itself: "The query cannot contain
/// aggregate query functions" (functions-correlate).
pub open spec fn made_of(
    before: Events,
    query: spec_fn(Events, Events) -> bool,
    made: Made,
) -> bool {
    made.len() == before.len() && forall|s: int|
        0 <= s < before.len() ==> query(seq![before[s]], #[trigger] made[s])
}

/// The event of a match that the query with number `n` gave.
pub open spec fn ev(made: Seq<Made>, m: Pick, n: int) -> Event {
    made[n][m[n].0][m[n].1]
}

/// The milliseconds an event's `@timestamp` reads as.
pub open spec fn millis(e: Event) -> int {
    match number_of(e("@timestamp"@)) {
        Value::Int(n) => n,
        Value::Real(bits) => scaled(bits) / (two_to(1074) as int),
        _ => 0,
    }
}

/// How two values of a `sequenceBy` field stand: numbers as numbers, else texts
/// by code point. No page says how a custom field compares.
pub open spec fn compared(a: Value, b: Value) -> Order {
    if number_of(a) is Missing || number_of(b) is Missing {
        texts(text_of(a), text_of(b))
    } else {
        keys(key(number_of(a)), key(number_of(b)))
    }
}

/// "The first field in the array will be compared between two events, in the
/// event they are equal, correlate() will try to compare by the next field and
/// so on. The @id field will automatically be used in the end as the final
/// tiebreaker" (functions-correlate).
pub open spec fn earlier(a: Event, b: Event, by: Seq<Text>) -> bool {
    let all = by.push("@id"@);
    exists|i: int|
        0 <= i < all.len() && compared(a(all[i]), b(all[i])) == Order::Before && forall|j: int|
            0 <= j < i ==> compared(a(#[trigger] all[j]), b(all[j])) == Order::Tied
}

/// `sequence=true` for the events of queries `a` and `b`, `a` written first: they
/// "occur in sequence", or with `jitterTolerance` one is at most that much
/// "before, rather than after" the other (functions-correlate).
pub open spec fn in_turn(c: Correlate, made: Seq<Made>, m: Pick, a: int, b: int) -> bool {
    ||| m[a].0 != m[b].0 && !earlier(ev(made, m, b), ev(made, m, a), c.sequence_by)
    ||| c.jitter matches Some(j) && millis(ev(made, m, a)) - millis(ev(made, m, b)) <= j
}

/// Whether the order is asked of queries `a` and `b`: of every two, or with a
/// tolerance perhaps only of neighbours (the open `cql:jitter_pairs`).
pub open spec fn asked_in_turn(q: Asked, c: Correlate, a: int, b: int) -> bool {
    c.jitter is Some && second(q.env, "cql:jitter_pairs"@) ==> b == a + 1
}

/// Whether `m` picks one event for each query.
pub open spec fn is_pick(c: Correlate, made: Seq<Made>, m: Pick) -> bool {
    &&& m.len() == c.nodes.len()
    &&& forall|n: int|
        0 <= n < c.nodes.len() ==> 0 <= (#[trigger] m[n]).0 < made[n].len() && 0 <= m[n].1
            < made[n][m[n].0].len()
}

/// The links hold.
pub open spec fn links_hold(c: Correlate, made: Seq<Made>, m: Pick) -> bool {
    forall|l: int|
        0 <= l < c.links.len() ==> {
            let link = #[trigger] c.links[l];
            both_have(ev(made, m, link.node)(link.field), ev(made, m, link.other)(link.other_field))
        }
}

/// "All events within a constellation must agree on" the fields of
/// `globalConstraints` (functions-correlate).
pub open spec fn agree(c: Correlate, made: Seq<Made>, m: Pick) -> bool {
    forall|f: int, a: int, b: int|
        0 <= f < c.global.len() && 0 <= a < c.nodes.len() && 0 <= b < c.nodes.len() ==> both_have(
            #[trigger] ev(made, m, a)(c.global[f]),
            #[trigger] ev(made, m, b)(c.global[f]),
        )
}

/// A match, a "constellation": events that fulfil their queries, the links and
/// the constraints; `within` is "the maximum time span between earliest and
/// latest matching events". Whether one event can be two queries' is not said:
/// `distinct`.
pub open spec fn is_match(
    q: Asked,
    c: Correlate,
    made: Seq<Made>,
    distinct: bool,
    m: Pick,
) -> bool {
    &&& is_pick(c, made, m)
    &&& links_hold(c, made, m)
    &&& agree(c, made, m)
    &&& c.within matches Some(w) ==> forall|a: int, b: int|
        0 <= a < c.nodes.len() && 0 <= b < c.nodes.len() ==> millis(#[trigger] ev(made, m, a))
            - millis(#[trigger] ev(made, m, b)) <= w
    &&& c.sequence ==> forall|a: int, b: int|
        0 <= a < b < c.nodes.len() && asked_in_turn(q, c, a, b) ==> #[trigger] in_turn(
            c,
            made,
            m,
            a,
            b,
        )
    &&& distinct ==> forall|a: int, b: int|
        0 <= a < b < c.nodes.len() ==> (#[trigger] m[a]).0 != (#[trigger] m[b]).0
}

/// A match every reading of "first" puts before another: no event of it is later,
/// and one is earlier.
pub open spec fn sooner(c: Correlate, made: Seq<Made>, m: Pick, other: Pick) -> bool {
    &&& forall|n: int|
        0 <= n < c.nodes.len() ==> !earlier(
            #[trigger] ev(made, other, n),
            ev(made, m, n),
            c.sequence_by,
        )
    &&& exists|n: int|
        0 <= n < c.nodes.len() && earlier(
            #[trigger] ev(made, m, n),
            ev(made, other, n),
            c.sequence_by,
        )
}

/// Two matches that `includeMatchesOnceOnly` cannot both have: an event "only
/// once for each supplied query", or anywhere (the open `cql:once_scope`).
pub open spec fn share(q: Asked, c: Correlate, m: Pick, other: Pick) -> bool {
    exists|a: int, b: int|
        0 <= a < m.len() && 0 <= b < other.len() && (second(q.env, "cql:once_scope"@) || a == b)
            && (#[trigger] m[a]).0 == (#[trigger] other[b]).0
}

/// The matches of `list` that have the root event of `m`.
pub open spec fn of_root(c: Correlate, list: Seq<Pick>, m: Pick) -> Seq<Pick> {
    list.filter(|k: Pick| k[c.root].0 == m[c.root].0)
}

/// What is kept of the matches in `pool`, the first ones first: no two that
/// `clash`, at most `maxPerRoot` for one event of the root query ("the first
/// match"), and one left out either clashes with a kept one that it is not
/// sooner than, or its root has its number, none of them later than it.
pub open spec fn kept_from(
    c: Correlate,
    made: Seq<Made>,
    pool: spec_fn(Pick) -> bool,
    clash: spec_fn(Pick, Pick) -> bool,
    kept: Seq<Pick>,
) -> bool {
    &&& kept.no_duplicates()
    &&& forall|i: int| 0 <= i < kept.len() ==> pool(#[trigger] kept[i])
    &&& forall|i: int, j: int|
        0 <= i < j < kept.len() ==> !clash(#[trigger] kept[i], #[trigger] kept[j])
    &&& forall|i: int|
        0 <= i < kept.len() ==> of_root(c, kept, #[trigger] kept[i]).len() <= c.per_root
    &&& forall|m: Pick| #[trigger]
        pool(m) && !kept.contains(m) ==> {
            ||| exists|i: int|
                0 <= i < kept.len() && clash(#[trigger] kept[i], m) && !sooner(c, made, m, kept[i])
            ||| of_root(c, kept, m).len() == c.per_root && forall|i: int|
                0 <= i < of_root(c, kept, m).len() ==> !sooner(
                    c,
                    made,
                    m,
                    #[trigger] of_root(c, kept, m)[i],
                )
        }
}

/// The matches that come out. With `includeMatchesOnceOnly`, `maxPerRoot` counts
/// every match of a root and then those that reuse an event go, or counts only
/// those that stay (the open `cql:once_root`).
pub open spec fn kept_matches(
    q: Asked,
    c: Correlate,
    made: Seq<Made>,
    distinct: bool,
    kept: Seq<Pick>,
) -> bool {
    let all = |m: Pick| is_match(q, c, made, distinct, m);
    let never = |m: Pick, other: Pick| false;
    let clash = |m: Pick, other: Pick| c.once && share(q, c, m, other);
    if c.once && !second(q.env, "cql:once_root"@) {
        exists|first: Seq<Pick>| #[trigger]
            kept_from(c, made, all, never, first) && kept_from(
                c,
                made,
                |m: Pick| first.contains(m),
                clash,
                kept,
            )
    } else {
        kept_from(c, made, all, clash, kept)
    }
}

/// A link or a global constraint names this field of this query.
pub open spec fn constrained(c: Correlate, n: int, field: Text) -> bool {
    ||| c.global.contains(field)
    ||| exists|l: int|
        0 <= l < c.links.len() && ((#[trigger] c.links[l]).node == n && c.links[l].field == field
            || c.links[l].other == n && c.links[l].other_field == field)
}

/// The fields of a query's event that a match shows: "By default … only … the
/// fields defined in the connection constraints", and those of its `include`
/// (functions-correlate).
pub open spec fn shown(c: Correlate, made: Seq<Made>, m: Pick, n: int, field: Text) -> bool {
    &&& there(ev(made, m, n)(field))
    &&& {
        ||| c.include_constraints && constrained(c, n, field)
        ||| match c.nodes[n].include {
            Include::All => true,
            Include::Only(names) => names.contains(field),
        }
    }
}

/// "All event results include the following additional fields as standard"
/// (functions-correlate).
pub open spec fn standard(field: Text) -> bool {
    field == "@id"@ || field == "@timestamp"@ || field == "@ingesttimestamp"@
}

/// "Each field in the returned event is composed from the query name and the
/// individual field" (functions-correlate): `LoginA.user.email`.
pub open spec fn dotted(name: Text, field: Text) -> Text {
    name + seq!['.'] + field
}

/// Whether an aggregation's time window has an event at time `t`. `after` and
/// `before` are inclusive; a side left open is bounded by `within`, from the
/// match's first or last event, and both by the match where neither is given
/// (functions-correlate, "How after/before Interact with within").
pub open spec fn in_window(c: Correlate, made: Seq<Made>, m: Pick, x: Extra, t: int) -> bool {
    let at = |a: Anchor| millis(ev(made, m, a.node)) + a.offset;
    &&& match x.after {
        Some(a) => at(a) <= t,
        None => c.within matches Some(w) ==> if x.before is Some {
            // the last event of the match, less `within`
            forall|n: int| 0 <= n < c.nodes.len() ==> millis(#[trigger] ev(made, m, n)) - w <= t
        } else {
            exists|n: int| 0 <= n < c.nodes.len() && millis(#[trigger] ev(made, m, n)) <= t
        },
    }
    &&& match x.before {
        Some(a) => t <= at(a),
        None => c.within matches Some(w) ==> if x.after is Some {
            // the first event of the match, and `within`
            forall|n: int| 0 <= n < c.nodes.len() ==> t <= millis(#[trigger] ev(made, m, n)) + w
        } else {
            exists|n: int| 0 <= n < c.nodes.len() && t <= millis(#[trigger] ev(made, m, n))
        },
    }
}

/// Whether an aggregation of a match counts an event of its query: its links and
/// the global constraints against the match, and its window.
pub open spec fn counts(c: Correlate, made: Seq<Made>, m: Pick, x: Extra, e: Event) -> bool {
    &&& forall|l: int|
        0 <= l < x.links.len() ==> {
            let link = #[trigger] x.links[l];
            both_have(e(link.field), ev(made, m, link.other)(link.other_field))
        }
    &&& forall|f: int, n: int|
        0 <= f < c.global.len() && 0 <= n < c.nodes.len() ==> both_have(
            e(#[trigger] c.global[f]),
            #[trigger] ev(made, m, n)(c.global[f]),
        )
    &&& in_window(c, made, m, x, millis(e))
}

/// The row of one aggregation for one match: its aggregate of the events it
/// counts, of all those that `correlate()` reads.
pub open spec fn aggregation_row(
    before: Events,
    c: Correlate,
    made: Seq<Made>,
    m: Pick,
    x: Extra,
    row: Event,
) -> bool {
    exists|seen: Events| #[trigger]
        (x.aggregate)(seen, row) && each_makes(
            before,
            |e: Event, of: Events|
                exists|result: Events| #[trigger]
                    (x.query)(seq![e], result) && of == result.filter(
                        |r: Event| counts(c, made, m, x, r),
                    ),
            seen,
        )
}

/// The row has an aggregation's fields, each after its name.
pub open spec fn prefixed_by(
    before: Events,
    c: Correlate,
    made: Seq<Made>,
    m: Pick,
    x: Extra,
    row: Event,
) -> bool {
    exists|sum: Event| #[trigger]
        aggregation_row(before, c, made, m, x, sum) && forall|f: Text|
            row(#[trigger] dotted(x.name, f)) == sum(f)
}

/// The event that a match is.
pub open spec fn is_row(
    q: Asked,
    before: Events,
    c: Correlate,
    made: Seq<Made>,
    m: Pick,
    row: Event,
) -> bool {
    // Each query's fields, by its name.
    &&& forall|n: int, f: Text|
        0 <= n < c.nodes.len() && shown(c, made, m, n, f) ==> row(
            #[trigger] dotted(c.nodes[n].name, f),
        ) == ev(made, m, n)(
            f,
        )
    // The standard fields of each query's event may be there too.
    &&& forall|n: int, f: Text|
        0 <= n < c.nodes.len() && standard(f) && there(row(#[trigger] dotted(c.nodes[n].name, f)))
            ==> row(dotted(c.nodes[n].name, f)) == ev(made, m, n)(
            f,
        )
    // `@timestamp` of the match's first event or of the root's (the open `cql:correlate_time`).
    &&& if second(q.env, "cql:correlate_time"@) {
        row("@timestamp"@) == ev(made, m, c.root)("@timestamp"@)
    } else {
        exists|n: int|
            0 <= n < c.nodes.len() && row("@timestamp"@) == (#[trigger] ev(made, m, n))(
                "@timestamp"@,
            ) && forall|k: int|
                0 <= k < c.nodes.len() ==> millis(ev(made, m, n)) <= millis(
                    #[trigger] ev(made, m, k),
                )
    }
    // `@id` and `@ingesttimestamp` of one of its events; no page says of which.
    &&& exists|n: int| 0 <= n < c.nodes.len() && row("@id"@) == (#[trigger] ev(made, m, n))("@id"@)
    &&& exists|n: int|
        0 <= n < c.nodes.len() && row("@ingesttimestamp"@) == (#[trigger] ev(made, m, n))(
            "@ingesttimestamp"@,
        )
    // "Aggregation query results are prefixed with the aggregation query name".
    &&& forall|a: int|
        0 <= a < c.aggregations.len() ==> prefixed_by(
            before,
            c,
            made,
            m,
            #[trigger] c.aggregations[a],
            row,
        )
    // Nothing else.
    &&& forall|name: Text|
        there(#[trigger] row(name)) ==> {
            ||| standard(name)
            ||| exists|n: int, f: Text|
                0 <= n < c.nodes.len() && (shown(c, made, m, n, f) || standard(f)) && name
                    == #[trigger] dotted(c.nodes[n].name, f)
            ||| exists|a: int, f: Text|
                0 <= a < c.aggregations.len() && name == #[trigger] dotted(
                    c.aggregations[a].name,
                    f,
                )
        }
}

/// `correlate()`: "searches for groups of events matching that pattern"; "The
/// result of the function is a list of constellations" (functions-correlate).
/// Its queries read the events that come to it.
pub open spec fn correlate(q: Asked, before: Events, c: Correlate, after: Events) -> bool {
    exists|made: Seq<Made>, kept: Seq<Pick>, rows: Events|
        #![trigger kept_matches(q, c, made, true, kept), rows.len()]
        made.len() == c.nodes.len() && (forall|n: int|
            0 <= n < c.nodes.len() ==> made_of(before, c.nodes[n].query, #[trigger] made[n])) && (
        kept_matches(q, c, made, true, kept) || kept_matches(q, c, made, false, kept)) && rows.len()
            == kept.len() && (forall|i: int|
            0 <= i < kept.len() ==> is_row(q, before, c, made, kept[i], #[trigger] rows[i]))
            && in_any_order(rows, after)
}

// ----- Each meaning is neither empty nor everything -----
#[cfg(verus_keep_ghost)]
mod sane {
    use super::*;

    /// An event with one field.
    spec fn one_field(name: Text, v: Value) -> Event {
        |n: Text|
            if n == name {
                v
            } else {
                Value::Missing
            }
    }

    proof fn keeps_order(s: Events)
        ensures
            in_any_order(s, s),
    {
        let order = Seq::new(s.len(), |i: int| i);
        assert(is_order(order, s.len()));
        assert(s =~= order.map_values(|i: int| s[i]));
    }

    proof fn of_one(a: Events, b: Events)
        requires
            in_any_order(a, b),
            a.len() == 1,
        ensures
            b.len() == 1,
            b[0] == a[0],
    {
        let order = choose|order: Seq<int>|
            #![trigger is_order(order, a.len())]
            is_order(order, a.len()) && b =~= order.map_values(|i: int| a[i]);
        assert(0 <= order[0] < 1);
    }

    proof fn flat_one(a: Seq<Events>)
        requires
            a.len() == 1,
        ensures
            a.flatten() =~= a[0],
    {
        reveal_with_fuel(Seq::flatten, 3);
        assert(a.drop_first() =~= Seq::<Events>::empty());
    }

    proof fn flat_two(a: Seq<Events>)
        requires
            a.len() == 2,
        ensures
            a.flatten() =~= a[0] + a[1],
    {
        reveal_with_fuel(Seq::flatten, 3);
        assert(a.drop_first().drop_first() =~= Seq::<Events>::empty());
    }

    /// The one event of a stream of one makes what `makes` says.
    proof fn single(e: Event, makes: spec_fn(Event, Events) -> bool, made: Events)
        requires
            makes(e, made),
        ensures
            each_makes(seq![e], makes, made),
    {
        let all = seq![made];
        flat_one(all);
        keeps_order(made);
        assert(all.flatten() == made);
    }

    proof fn single_only(e: Event, makes: spec_fn(Event, Events) -> bool, after: Events) -> (made:
        Events)
        requires
            each_makes(seq![e], makes, after),
        ensures
            makes(e, made),
            in_any_order(made, after),
            after.len() == made.len(),
    {
        let all = choose|all: Seq<Events>|
            #![trigger all.flatten()]
            all.len() == seq![e].len() && (forall|i: int|
                0 <= i < seq![e].len() ==> makes(seq![e][i], #[trigger] all[i])) && in_any_order(
                all.flatten(),
                after,
            );
        flat_one(all);
        assert(makes(seq![e][0], all[0]));
        assert(all.flatten() == all[0]);
        all[0]
    }

    /// "a row that meets none is dropped", and the second branch takes what the
    /// first does not.
    proof fn case_sane(q: Asked, x: Text, y: Text, a: Value, b: Value, one: Value, two: Value)
        requires
            x != y,
            a != b,
            one != two,
    {
        let e = one_field(x, b);
        let set_one = |i: Events, o: Events| o =~= i.map_values(|r: Event| set(r, y, one));
        let set_two = |i: Events, o: Events| o =~= i.map_values(|r: Event| set(r, y, two));
        let first = Branch { guard: |r: Event| r(x) == a, rest: set_one };
        let other = Branch { guard: |r: Event| true, rest: set_two };
        let branches = seq![first, other];
        let out = seq![set(e, y, two)];
        let makes = |r: Event, made: Events| case_event(branches, r, made);
        assert(seq![e].map_values(|r: Event| set(r, y, two)) =~= out);
        assert(may_decline(branches[0], e));
        assert((branches[1].rest)(seq![e], out));
        assert(case_event(branches, e, out));
        single(e, makes, out);
        assert(case(q, seq![e], branches, out));
        let wrong = seq![set(e, y, one)];
        if case(q, seq![e], branches, wrong) {
            let made = single_only(e, makes, wrong);
            assert(seq![e].map_values(|r: Event| set(r, y, two)) =~= out);
            assert(!may_decline(branches[1], e));
            let i = choose|i: int|
                0 <= i < branches.len() && made.len() > 0 && ((#[trigger] branches[i]).guard)(e)
                    && (branches[i].rest)(seq![e], made) && forall|j: int|
                    0 <= j < i ==> may_decline(#[trigger] branches[j], e);
            assert(i == 1);
            assert(made =~= out);
            of_one(made, wrong);
            assert(set(e, y, one)(y) == one);
            assert(set(e, y, two)(y) == two);
            assert(false);
        }
    }

    /// `x match { ** => … }` drops an event without the field.
    proof fn match_on_sane(q: Asked, x: Text) {
        let e: Event = |n: Text| Value::Missing;
        let kept = |i: Events, o: Events| o == i;
        let clauses = seq![(Guard::Exists, kept)];
        let branches = branches_of(x, clauses);
        let makes = |r: Event, made: Events| case_event(branches, r, made);
        let none = Seq::<Event>::empty();
        assert(may_decline(branches[0], e));
        assert(case_event(branches, e, none));
        single(e, makes, none);
        assert(match_on(q, seq![e], x, clauses, none));
        if match_on(q, seq![e], x, clauses, seq![e]) {
            let made = single_only(e, makes, seq![e]);
            assert(!(branches[0].guard)(e));
            assert(false);
        }
    }

    proof fn all_of_one(
        at: Seq<int>,
        meets: spec_fn(int) -> bool,
        better: spec_fn(int, int) -> bool,
        most: nat,
    )
        requires
            takes(at, 1, meets, better, most),
            meets(0),
            most >= 1,
        ensures
            at =~= seq![0int],
    {
        if !at.contains(0) {
            assert(at.len() == most);
            assert(0 <= at[0] < 1);
        }
        if at.len() >= 2 {
            assert(0 <= at[0] < 1 && 0 <= at[1] < 1);
            assert(at[0] != at[1]);
        }
        assert(at.len() == 1);
        assert(0 <= at[0] < 1);
    }

    proof fn takes_the_one(
        meets: spec_fn(int) -> bool,
        better: spec_fn(int, int) -> bool,
        most: nat,
    )
        requires
            meets(0),
            most >= 1,
        ensures
            takes(seq![0int], 1, meets, better, most),
    {
        let at = seq![0int];
        assert forall|j: int| 0 <= j < 1 implies at.contains(j) by {
            assert(at[0] == j);
        }
    }

    /// An inner join keeps the event whose key the subquery has, with its field;
    /// the negated join drops it.
    proof fn join_sane(q: Asked, u: Text, dept: Text, bob: Value, it: Value)
        requires
            u != dept,
            there(bob),
            there(it),
    {
        let e = one_field(u, bob);
        let r = set(e, dept, it);
        let source = seq![r];
        let query = |i: Events, o: Events| o == i;
        let field = seq![u];
        let include = seq![dept];
        assert(keys_meet(e, field, r, field));
        let zero = seq![0int];
        takes_the_one(|j: int| true, no_better(), join_limit());
        assert(source =~= zero.map_values(|j: int| source[j]));
        assert(zero.len() == 1);
        assert(within_limit(source, join_limit(), source));
        let out = seq![joined(e, r, include)];
        takes_the_one(|j: int| keys_meet(e, field, source[j], field), no_better(), join_max());
        assert(out =~= zero.map_values(|j: int| joined(e, source[j], include)));
        assert(join_event(source, field, field, include, join_max(), false, e, out));
        let makes = |x: Event, made: Events|
            join_event(source, field, field, include, join_max(), false, x, made);
        single(e, makes, out);
        assert(query(source, source));
        assert(join(
            q,
            seq![e],
            source,
            query,
            field,
            field,
            include,
            join_max(),
            join_limit(),
            false,
            out,
        ));
        // Without the event is wrong.
        if join(
            q,
            seq![e],
            source,
            query,
            field,
            field,
            include,
            join_max(),
            join_limit(),
            false,
            Seq::empty(),
        ) {
            let rows = choose|rows: Events|
                #![trigger within_limit(source, join_limit(), rows)]
                within_limit(source, join_limit(), rows) && each_makes(
                    seq![e],
                    |x: Event, made: Events|
                        join_event(rows, field, field, include, join_max(), false, x, made),
                    Seq::empty(),
                );
            let at = choose|at: Seq<int>|
                #![trigger at.len()]
                takes(at, source.len(), |j: int| true, no_better(), join_limit()) && rows
                    == at.map_values(|j: int| source[j]);
            all_of_one(at, |j: int| true, no_better(), join_limit());
            assert(rows =~= source);
            let of_rows = |x: Event, made: Events|
                join_event(rows, field, field, include, join_max(), false, x, made);
            let made = single_only(e, of_rows, Seq::empty());
            let taken = choose|taken: Seq<int>|
                #![trigger taken.len()]
                takes(
                    taken,
                    rows.len(),
                    |j: int| keys_meet(e, field, rows[j], field),
                    no_better(),
                    join_max(),
                ) && if taken.len() == 0 {
                    made =~= Seq::<Event>::empty()
                } else {
                    made =~= taken.map_values(|j: int| joined(e, rows[j], include))
                };
            let same_key = |j: int| keys_meet(e, field, rows[j], field);
            all_of_one(taken, same_key, no_better(), join_max());
            assert(false);
        }
        // The negated join gives nothing, and not the event.

        if join_not(q, seq![e], source, query, field, field, join_limit(), seq![e]) {
            let result = choose|result: Events, rows: Events|
                #![trigger query(source, result), within_limit(result, join_limit(), rows)]
                query(source, result) && within_limit(result, join_limit(), rows) && each_makes(
                    seq![e],
                    |x: Event, made: Events|
                        made =~= if exists|j: int|
                            0 <= j < rows.len() && keys_meet(x, field, #[trigger] rows[j], field) {
                            Seq::empty()
                        } else {
                            seq![x]
                        },
                    seq![e],
                );
            let rows = choose|rows: Events|
                #![trigger within_limit(source, join_limit(), rows)]
                within_limit(source, join_limit(), rows) && each_makes(
                    seq![e],
                    |x: Event, made: Events|
                        made =~= if exists|j: int|
                            0 <= j < rows.len() && keys_meet(x, field, #[trigger] rows[j], field) {
                            Seq::empty()
                        } else {
                            seq![x]
                        },
                    seq![e],
                );
            let at = choose|at: Seq<int>|
                #![trigger at.len()]
                takes(at, source.len(), |j: int| true, no_better(), join_limit()) && rows
                    == at.map_values(|j: int| source[j]);
            all_of_one(at, |j: int| true, no_better(), join_limit());
            assert(rows[0] == r);
            let not_it = |x: Event, made: Events|
                made =~= if exists|j: int|
                    0 <= j < rows.len() && keys_meet(x, field, #[trigger] rows[j], field) {
                    Seq::empty()
                } else {
                    seq![x]
                };
            let made = single_only(e, not_it, seq![e]);
            assert(keys_meet(e, field, rows[0], field));
            assert(false);
        }
    }

    /// The event that meets the clause passes; one without the key cannot, even as
    /// a false positive.
    proof fn self_join_filter_sane(q: Asked, id: Text, from: Text, n: Value, peter: Value)
        requires
            id != from,
            there(n),
            there(peter),
    {
        let a = set(one_field(id, n), from, peter);
        let b = one_field(from, peter);
        let before = seq![a, b];
        let fields = seq![id];
        let clause = |e: Event| e(from) == peter;
        let clauses = seq![clause];
        let passes = |e: Event| there(e(id));
        assert(fields[0] == id);
        assert(keyed(a, fields));
        assert(!keyed(b, fields)) by {
            assert(b(fields[0]) == Value::Missing);
        }
        assert forall|i: int| 0 <= i < 2 && passes(#[trigger] before[i]) implies keyed(
            before[i],
            fields,
        ) by {
            assert(i == 0);
        }
        assert forall|i: int|
            0 <= i < 2 && has_the_key(
                before,
                fields,
                clauses,
                false,
                #[trigger] before[i],
            ) implies passes(before[i]) by {
            assert(i == 0);
        }
        assert forall|i: int, j: int|
            0 <= i < 2 && 0 <= j < 2 && passes(#[trigger] before[i]) && keys_meet(
                before[i],
                fields,
                #[trigger] before[j],
                fields,
            ) implies passes(before[j]) by {
            assert(there(before[j](fields[0])));
        }
        assert(may_pass(before, fields, clauses, false, passes));
        reveal_with_fuel(Seq::filter, 3);
        assert(before.drop_last() =~= seq![a]);
        assert(seq![a].drop_last() =~= Seq::<Event>::empty());
        assert(before.filter(passes) =~= seq![a]);
        keeps_order(seq![a]);
        assert(self_join_filter(q, before, fields, clauses, false, seq![a]));
        // Nothing is not an answer: there is no false negative.
        if self_join_filter(q, before, fields, clauses, false, Seq::empty()) {
            let p = choose|p: spec_fn(Event) -> bool|
                #![trigger may_pass(before, fields, clauses, false, p)]
                may_pass(before, fields, clauses, false, p) && in_any_order(
                    before.filter(p),
                    Seq::empty(),
                );
            assert(clause_met(before, a, fields, clauses[0])) by {
                assert(before[0] == a);
                assert(keys_meet(a, fields, before[0], fields));
            }
            assert(before[0] == a);
            assert(has_the_key(before, fields, clauses, false, before[0]));
            assert(p(a));
            assert(before[1] == b);
            assert(!p(b));
            assert(before.filter(p) =~= seq![a]);
            of_one(seq![a], Seq::empty());
            assert(false);
        }
    }

    /// A key that meets the clauses gives its one row.
    proof fn self_join_sane(q: Asked, id: Text, count: Text, n: Value)
        requires
            id != count,
            there(n),
    {
        let a = one_field(id, n);
        let before = seq![a];
        let fields = seq![id];
        let clauses = Seq::<spec_fn(Event) -> bool>::empty();
        let aggregate = |g: Events, m: Event| m == one_field(count, Value::Int(g.len() as int));
        let passes = |e: Event| there(e(id));
        assert(fields[0] == id);
        assert(keyed(a, fields));
        assert(keys_meet(a, fields, a, fields));
        assert(may_pass(before, fields, clauses, false, passes));
        reveal_with_fuel(Seq::filter, 3);
        assert(before.drop_last() =~= Seq::<Event>::empty());
        assert(before.filter(passes) =~= before);
        keeps_order(before);
        assert(self_join_filter(q, before, fields, clauses, false, before));
        let row = under_key(one_field(count, Value::Int(1)), a, fields);
        let same_key = |e: Event| keys_meet(a, fields, e, fields);
        assert(before.filter(same_key) =~= before);
        assert(group_of(before, fields, a) =~= before);
        assert(aggregate(group_of(before, fields, a), one_field(count, Value::Int(1))));
        let first = |j: int|
            keyed(before[j], fields) && forall|k: int|
                0 <= k < j ==> !keys_meet(#[trigger] before[k], fields, before[j], fields);
        takes_the_one(first, no_better(), self_join_keys());
        assert(seq![0int].len() == 1);
        let rows = seq![row];
        assert(group_row(before, fields, before[seq![0int][0]], aggregate, rows[0]));
        assert(grouped(before, fields, self_join_keys(), aggregate, rows));
        assert(self_join(
            q,
            before,
            fields,
            clauses,
            false,
            false,
            self_join_keys(),
            aggregate,
            |r: Event| true,
            rows,
        ));
        // Its one key gives a row: none is wrong.
        assert(!(rows =~= Seq::<Event>::empty()));
        let none = Seq::<Event>::empty();
        if grouped(before, fields, self_join_keys(), aggregate, none) {
            let at = choose|at: Seq<int>|
                #![trigger at.len()]
                takes(at, before.len(), first, no_better(), self_join_keys()) && none.len()
                    == at.len() && forall|i: int|
                    0 <= i < at.len() ==> group_row(
                        before,
                        fields,
                        before[at[i]],
                        aggregate,
                        #[trigger] none[i],
                    );
            assert(first(0));
            all_of_one(at, first, no_better(), self_join_keys());
            assert(false);
        }
        if self_join(
            q,
            before,
            fields,
            clauses,
            false,
            false,
            self_join_keys(),
            aggregate,
            |r: Event| true,
            none,
        ) {
            let passed = choose|passed: Events|
                #![trigger self_join_filter(q, before, fields, clauses, false, passed)]
                self_join_filter(q, before, fields, clauses, false, passed) && grouped(
                    passed,
                    fields,
                    self_join_keys(),
                    aggregate,
                    none,
                );
            let p = choose|p: spec_fn(Event) -> bool|
                #![trigger may_pass(before, fields, clauses, false, p)]
                may_pass(before, fields, clauses, false, p) && in_any_order(
                    before.filter(p),
                    passed,
                );
            assert(before[0] == a);
            assert(has_the_key(before, fields, clauses, false, before[0]));
            assert(before.filter(p) =~= before);
            of_one(before, passed);
            assert(passed =~= before);
            assert(false);
        }
    }

    /// The negated join keeps an event whose key the subquery lacks.
    proof fn join_not_sane(q: Asked, e: Event, u: Text) {
        let source = Seq::<Event>::empty();
        let query = |i: Events, o: Events| o == i;
        let field = seq![u];
        let zero = Seq::<int>::empty();
        assert(source =~= zero.map_values(|j: int| source[j]));
        assert(zero.len() == 0);
        assert(within_limit(source, join_limit(), source));
        let makes = |x: Event, made: Events|
            made =~= if exists|j: int|
                0 <= j < source.len() && keys_meet(x, field, #[trigger] source[j], field) {
                Seq::empty()
            } else {
                seq![x]
            };
        assert(makes(e, seq![e]));
        single(e, makes, seq![e]);
        assert(query(source, source));
        assert(join_not(q, seq![e], source, query, field, field, join_limit(), seq![e]));
    }

    /// The negated `selfJoinFilter` keeps the event without the key, and it alone
    /// cannot be left out.
    proof fn self_join_filter_not_sane(q: Asked, id: Text, b: Event)
        requires
            b(id) == Value::Missing,
    {
        let before = seq![b];
        let fields = seq![id];
        let clauses = Seq::<spec_fn(Event) -> bool>::empty();
        let none = |e: Event| false;
        assert(fields[0] == id);
        assert(!keyed(b, fields));
        assert forall|i: int|
            0 <= i < 1 && has_the_key(
                before,
                fields,
                clauses,
                false,
                #[trigger] before[i],
            ) implies none(before[i]) by {}
        assert(may_pass(before, fields, clauses, false, none));
        reveal_with_fuel(Seq::filter, 2);
        assert(before.drop_last() =~= Seq::<Event>::empty());
        assert(before.filter(|e: Event| !none(e)) =~= before);
        keeps_order(before);
        assert(self_join_filter_not(q, before, fields, clauses, false, before));
        if self_join_filter_not(q, before, fields, clauses, false, Seq::empty()) {
            let p = choose|p: spec_fn(Event) -> bool|
                #![trigger may_pass(before, fields, clauses, false, p)]
                may_pass(before, fields, clauses, false, p) && in_any_order(
                    before.filter(|e: Event| !p(e)),
                    Seq::empty(),
                );
            assert(before[0] == b);
            assert(!p(b));
            assert(before.filter(|e: Event| !p(e)) =~= before);
            of_one(before, Seq::empty());
            assert(false);
        }
    }

    /// The negated `match` keeps an event the table lacks, and no other answer.
    proof fn match_not_sane(q: Asked, t: Lookup, e: Event) {
        let rows = Seq::<Event>::empty();
        let makes = |x: Event, made: Events|
            made =~= if exists|j: int|
                0 <= j < rows.len() && row_meets(q, t, x, #[trigger] rows[j]) {
                Seq::empty()
            } else {
                seq![x]
            };
        assert(makes(e, seq![e]));
        single(e, makes, seq![e]);
        assert(match_table_not(q, seq![e], rows, t, seq![e]));
        if match_table_not(q, seq![e], rows, t, Seq::empty()) {
            let made = single_only(e, makes, Seq::empty());
            assert(made =~= seq![e]);
            assert(false);
        }
    }

    /// Of patterns that match, the first in the order of texts is taken.
    proof fn glob_order_sane(column: Text, star: Value, web: Value, t: Lookup)
        requires
            t.mode == Mode::Glob,
            t.columns == seq![column],
            text_of(star) == seq!['*', '1'],
            text_of(web) == seq!['w', '*'],
    {
        let rows = seq![one_field(column, web), one_field(column, star)];
        reveal_with_fuel(texts, 2);
        assert(t.columns[0] == column);
        assert(preferred(t, rows, 1, 0));
        assert(!preferred(t, rows, 0, 1));
    }

    /// "Given mandatory events A (at t=100s) and B (at t=200s), with
    /// within=\"150s\"": `after: "A +10s"` alone is [110s, 250s], `before:
    /// "B -20s"` alone [50s, 180s] (functions-correlate).
    proof fn window_sane(c: Correlate, made: Seq<Made>, m: Pick, x: Extra, y: Extra)
        requires
            c.nodes.len() == 2,
            c.within == Some(150000int),
            millis(ev(made, m, 0)) == 100000,
            millis(ev(made, m, 1)) == 200000,
            x.after == Some(Anchor { node: 0, offset: 10000 }),
            x.before is None,
            y.after is None,
            y.before == Some(Anchor { node: 1, offset: -20000int }),
    {
        assert(in_window(c, made, m, x, 250000));
        assert(!in_window(c, made, m, x, 250001)) by {
            assert(millis(ev(made, m, 0)) == 100000);
        }
        assert(!in_window(c, made, m, x, 109999));
        assert(in_window(c, made, m, y, 50000));
        assert(!in_window(c, made, m, y, 49999)) by {
            assert(millis(ev(made, m, 1)) == 200000);
        }
        assert(!in_window(c, made, m, y, 180001));
    }

    /// Of two matches that cannot both be kept, the sooner one is.
    proof fn once_sane(c: Correlate, e1: Event, e2: Event)
        requires
            c.nodes.len() == 1,
            c.root == 0,
            c.per_root == 1,
            earlier(e1, e2, c.sequence_by),
            !earlier(e2, e1, c.sequence_by),
    {
        hide(earlier);
        let made: Seq<Made> = seq![seq![seq![e1], seq![e2]]];
        let m1: Pick = seq![(0int, 0int)];
        let m2: Pick = seq![(1int, 0int)];
        assert(ev(made, m1, 0) == e1);
        assert(ev(made, m2, 0) == e2);
        assert(sooner(c, made, m1, m2));
        assert(!sooner(c, made, m2, m1));
        assert(m1[0] != m2[0]);
        let pool = |m: Pick| m == m1 || m == m2;
        let clash = |m: Pick, o: Pick| true;
        let kept = seq![m1];
        reveal_with_fuel(Seq::filter, 2);
        assert(kept.drop_last() =~= Seq::<Pick>::empty());
        assert(of_root(c, kept, m1) =~= kept);
        assert(kept_from(c, made, pool, clash, kept)) by {
            assert forall|m: Pick| #[trigger] pool(m) && !kept.contains(m) implies exists|i: int|
                0 <= i < kept.len() && clash(#[trigger] kept[i], m) && !sooner(
                    c,
                    made,
                    m,
                    kept[i],
                ) by {
                assert(kept[0] == m1);
                assert(m == m2);
            }
        }
        let wrong = seq![m2];
        if kept_from(c, made, pool, clash, wrong) {
            assert(pool(m1));
            assert(!wrong.contains(m1)) by {
                if wrong.contains(m1) {
                    let i = choose|i: int| 0 <= i < wrong.len() && wrong[i] == m1;
                    assert(wrong[i] == m2);
                }
            }
            assert(wrong.drop_last() =~= Seq::<Pick>::empty());
            assert(of_root(c, wrong, m1) =~= Seq::<Pick>::empty()) by {
                assert(wrong.last() == m2);
            }
            assert(false);
        }
    }

    /// The lookup of the last of two rows that have the key.
    spec fn last_of(k: Text, v: Text) -> Lookup {
        Lookup {
            fields: seq![k],
            columns: seq![k],
            mode: Mode::Exact,
            ignore_case: false,
            include: Include::Only(seq![v]),
            nrows: match_rows(),
            strict: true,
        }
    }

    spec fn two_rows(e: Event, v: Text, first: Value, last: Value) -> Seq<Event> {
        seq![set(e, v, first), set(e, v, last)]
    }

    /// Both rows have the key of the event, so the array of what is found is the last.
    proof fn both_meet(q: Asked, k: Text, v: Text, c: Value, first: Value, last: Value)
        requires
            k != v,
            there(c),
        ensures
            row_meets(
                q,
                last_of(k, v),
                one_field(k, c),
                two_rows(one_field(k, c), v, first, last)[0],
            ),
            row_meets(
                q,
                last_of(k, v),
                one_field(k, c),
                two_rows(one_field(k, c), v, first, last)[1],
            ),
    {
        assert(last_of(k, v).fields[0] == k);
    }

    /// Of two rows with the key "the last matching row" is used, and a strict
    /// match drops what none has.
    proof fn match_gives_the_last(q: Asked, k: Text, v: Text, c: Value, first: Value, last: Value)
        requires
            k != v,
            there(c),
        ensures
            match_table(
                q,
                seq![one_field(k, c)],
                two_rows(one_field(k, c), v, first, last),
                last_of(k, v),
                seq![enriched(one_field(k, c), set(one_field(k, c), v, last), last_of(k, v))],
            ),
    {
        let e = one_field(k, c);
        let rows = two_rows(e, v, first, last);
        let t = last_of(k, v);
        both_meet(q, k, v, c, first, last);
        let meets = |j: int| row_meets(q, t, e, rows[j]);
        let better = |j: int, i: int| preferred(t, rows, j, i);
        let at = seq![1int];
        assert(at[0] == 1);
        assert(at.contains(1));
        assert(meets(1));
        assert(takes(at, 2, meets, better, 1));
        let out = seq![enriched(e, rows[1], t)];
        assert(out =~= at.map_values(|j: int| enriched(e, rows[j], t)));
        assert(match_event(q, rows, t, e, out));
        let makes = |x: Event, made: Events| match_event(q, rows, t, x, made);
        single(e, makes, out);
    }

    proof fn match_refuses_the_first(
        q: Asked,
        k: Text,
        v: Text,
        c: Value,
        first: Value,
        last: Value,
    )
        requires
            k != v,
            there(c),
            there(first),
            there(last),
            first != last,
        ensures
            !match_table(
                q,
                seq![one_field(k, c)],
                two_rows(one_field(k, c), v, first, last),
                last_of(k, v),
                seq![enriched(one_field(k, c), set(one_field(k, c), v, first), last_of(k, v))],
            ),
    {
        let e = one_field(k, c);
        let rows = two_rows(e, v, first, last);
        let t = last_of(k, v);
        both_meet(q, k, v, c, first, last);
        let meets = |j: int| row_meets(q, t, e, rows[j]);
        let better = |j: int, i: int| preferred(t, rows, j, i);
        let makes = |x: Event, made: Events| match_event(q, rows, t, x, made);
        let wrong = seq![enriched(e, rows[0], t)];
        assert(seq![v][0] == v);
        assert(enriched(e, rows[0], t)(v) == first);
        assert(enriched(e, rows[1], t)(v) == last);
        if match_table(q, seq![e], rows, t, wrong) {
            let made = single_only(e, makes, wrong);
            let b = choose|b: Seq<int>|
                #![trigger b.len()]
                found(q, rows, t, e, b) && if b.len() == 0 {
                    made =~= if t.strict {
                        Seq::empty()
                    } else {
                        seq![e]
                    }
                } else {
                    made =~= b.map_values(|j: int| enriched(e, rows[j], t))
                };
            assert(meets(1));
            if !b.contains(1) {
                assert(b.len() == 1);
                assert(!better(1, b[0]));
                assert(0 <= b[0] < 2);
                assert(b[0] == 1);
            }
            let i = choose|i: int| 0 <= i < b.len() && b[i] == 1;
            assert(b[0] == 1);
            of_one(made, wrong);
            assert(false);
        }
    }

    /// The row found is in the array, so the event as it was is wrong.
    proof fn match_as_array_sane(q: Asked, k: Text, v: Text, h: Text, c: Value, it: Value)
        requires
            k != v,
            there(c),
            there(it),
            element(h, 0, v) != k,
    {
        let e = one_field(k, c);
        let r = set(e, v, it);
        let rows = seq![r];
        let t = Lookup {
            fields: seq![k],
            columns: seq![k],
            mode: Mode::Exact,
            ignore_case: false,
            include: Include::Only(seq![v]),
            nrows: 1,
            strict: true,
        };
        assert(t.fields[0] == k);
        assert(row_meets(q, t, e, r));
        let meets = |j: int| row_meets(q, t, e, rows[j]);
        let better = |j: int, i: int| preferred(t, rows, j, i);
        takes_the_one(meets, better, 1);
        let at = seq![0int];
        assert(at.len() == 1);
        let got = set(e, element(h, 0, v), it);
        assert(seq![v][0] == v);
        assert forall|i: int, column: Text|
            0 <= i < at.len() && taken_column(t, column) && there(rows[at[i]](column)) implies got(
            #[trigger] element(h, i, column),
        ) == rows[at[i]](column) by {
            assert(column == v);
        }
        assert forall|name: Text|
            (forall|i: int, column: Text|
                0 <= i < at.len() && taken_column(t, column) && there(rows[at[i]](column)) ==> name
                    != #[trigger] element(h, i, column)) implies #[trigger] got(name) == e(
            name,
        ) by {
            assert(taken_column(t, v));
            assert(name != element(h, 0, v));
        }
        assert(holds_rows(e, got, rows, at, t, h));
        let makes = |x: Event, made: Events|
            exists|b: Seq<int>|
                #![trigger b.len()]
                found(q, rows, t, x, b) && if b.len() == 0 {
                    made =~= if t.strict {
                        Seq::empty()
                    } else {
                        seq![x]
                    }
                } else {
                    made.len() == 1 && holds_rows(x, made[0], rows, b, t, h)
                };
        assert(found(q, rows, t, e, at));
        assert(makes(e, seq![got]));
        single(e, makes, seq![got]);
        assert(match_as_array(q, seq![e], rows, t, h, seq![got]));
        if match_as_array(q, seq![e], rows, t, h, seq![e]) {
            let made = single_only(e, makes, seq![e]);
            let b = choose|b: Seq<int>|
                #![trigger b.len()]
                found(q, rows, t, e, b) && if b.len() == 0 {
                    made =~= if t.strict {
                        Seq::empty()
                    } else {
                        seq![e]
                    }
                } else {
                    made.len() == 1 && holds_rows(e, made[0], rows, b, t, h)
                };
            all_of_one(b, meets, better, 1);
            of_one(made, seq![e]);
            assert(e(element(h, 0, v)) == Value::Missing);
            assert(made[0](element(h, 0, v)) == rows[b[0]](v));
            assert(false);
        }
    }

    /// The files' rows in their order, up to the limit; a table keeps its rows;
    /// a pipeline hands on what its stage gives.
    proof fn files_tables_pipelines(q: Asked, a: Event, b: Event, c: Event, before: Events) {
        let files = seq![seq![a, b], seq![c]];
        reveal_with_fuel(Seq::flatten, 3);
        assert(files.drop_first().drop_first() =~= Seq::<Events>::empty());
        assert(files.flatten() =~= seq![a, b, c]);
        assert(only(a, Include::All) =~= a);
        assert(only(b, Include::All) =~= b);
        assert(only(c, Include::All) =~= c);
        assert(read_file(q, before, files, Include::All, Some(2), seq![a, b]));
        assert(!read_file(q, before, files, Include::All, Some(2), seq![a]));
        // defineTable
        let query = |i: Events, o: Events| o == i;
        let source = seq![a];
        assert(source.map_values(|row: Event| only(row, Include::All)) =~= source);
        keeps_order(source);
        assert(query(source, source));
        assert(table_of(q, source, query, Include::All, source));
        assert(!table_of(q, source, query, Include::All, Seq::empty())) by {
            assert forall|result: Events| #[trigger] query(source, result) implies !in_any_order(
                result.map_values(|row: Event| only(row, Include::All)),
                Seq::empty(),
            ) by {
                if in_any_order(
                    result.map_values(|row: Event| only(row, Include::All)),
                    Seq::empty(),
                ) {
                    of_one(result.map_values(|row: Event| only(row, Include::All)), Seq::empty());
                }
            }
        }
        assert(define_table(q, source, source));
        assert(!define_table(q, source, Seq::empty())) by {
            assert(source.len() == 1);
        }
        // pipeline

        let stage = |i: Events, o: Events| i.len() > 0 && o =~= i.drop_last();
        let stages = seq![stage];
        let two = seq![a, b];
        let one = seq![a];
        let between = seq![two, one];
        assert(two.drop_last() =~= one);
        assert((stages[0])(between[0], between[1]));
        assert(between.len() == 2);
        assert(pipeline(stages, two, one));
        if pipeline(stages, two, two) {
            let w = choose|w: Seq<Events>|
                #![trigger w.len()]
                w.len() == stages.len() + 1 && w[0] == two && w.last() == two && forall|i: int|
                    0 <= i < stages.len() ==> (#[trigger] stages[i])(w[i], w[i + 1]);
            assert((stages[0])(w[0], w[1]));
            assert(false);
        }
    }

    /// An argument is used rather than the default, and `*` where there is
    /// neither.
    proof fn parameters_sane(q: Asked, user: Text, admin: Value, bob: Value, a: Event) {
        let defaults = Map::<Text, Value>::empty().insert(user, admin);
        let none = Map::<Text, Value>::empty();
        assert(argument(none.insert(user, bob), defaults, user) == bob);
        assert(argument(none, defaults, user) == admin);
        assert(argument(none, none, user) == anything());
        assert(parameter(q, None, None) == anything());
        assert(parameter(q, Some(bob), Some(admin)) == bob);
        // The call's stages: keep the events that have the value.
        let body = |p: spec_fn(Text) -> Value|
            |i: Events, o: Events| o =~= i.filter(|e: Event| e(user) == p(user));
        let before = seq![one_field(user, admin)];
        reveal_with_fuel(Seq::filter, 2);
        assert(before.drop_last() =~= Seq::<Event>::empty());
        assert(saved_search(q, before, body, defaults, none, before));
        assert(!saved_search(q, before, body, defaults, none, Seq::empty()));
    }

    proof fn two_to_positive(n: nat)
        ensures
            two_to(n) > 0,
        decreases n,
    {
        reveal_with_fuel(two_to, 2);
        if n > 0 {
            two_to_positive((n - 1) as nat);
        }
    }

    /// The query that keeps the events with one value of a field.
    spec fn having(l: Text, v: Value) -> spec_fn(Events, Events) -> bool {
        |i: Events, o: Events| o == i.filter(|e: Event| e(l) == v)
    }

    /// `correlate(A: {l=S}, B: {l=F}, sequence=true, within=10ms)`.
    spec fn two_queries(l: Text, s: Value, f: Value) -> Correlate {
        Correlate {
            nodes: seq![
                Node { name: seq!['A'], query: having(l, s), include: Include::Only(Seq::empty()) },
                Node { name: seq!['B'], query: having(l, f), include: Include::Only(Seq::empty()) },
            ],
            links: Seq::empty(),
            global: Seq::empty(),
            sequence: true,
            sequence_by: by_time(),
            jitter: None,
            within: Some(10),
            per_root: per_root(),
            root: 0,
            once: false,
            include_constraints: true,
            aggregations: Seq::empty(),
        }
    }

    /// The `S` event at time 1, then the `F` event at time 2.
    spec fn two_events(l: Text, s: Value, f: Value, t1: Value, t2: Value) -> Events {
        seq![set(one_field(l, s), "@timestamp"@, t1), set(one_field(l, f), "@timestamp"@, t2)]
    }

    /// What the two queries make of them.
    spec fn two_made(before: Events) -> Seq<Made> {
        seq![seq![seq![before[0]], Seq::empty()], seq![Seq::empty(), seq![before[1]]]]
    }

    spec fn the_match() -> Pick {
        seq![(0int, 0int), (1int, 0int)]
    }

    proof fn the_queries(l: Text, s: Value, f: Value, before: Events, mm: Seq<Made>)
        requires
            s != f,
            before.len() == 2,
            before[0](l) == s,
            before[1](l) == f,
        ensures
            made_of(before, having(l, s), two_made(before)[0]),
            made_of(before, having(l, f), two_made(before)[1]),
            mm.len() == 2 && made_of(before, having(l, s), mm[0]) && made_of(
                before,
                having(l, f),
                mm[1],
            ) ==> mm =~= two_made(before),
    {
        reveal_with_fuel(Seq::filter, 2);
        let is_s = |e: Event| e(l) == s;
        let is_f = |e: Event| e(l) == f;
        let e1 = before[0];
        let e2 = before[1];
        assert(seq![e1].drop_last() =~= Seq::<Event>::empty());
        assert(seq![e2].drop_last() =~= Seq::<Event>::empty());
        assert(seq![e1].filter(is_s) =~= seq![e1]);
        assert(seq![e2].filter(is_s) =~= Seq::<Event>::empty());
        assert(seq![e1].filter(is_f) =~= Seq::<Event>::empty());
        assert(seq![e2].filter(is_f) =~= seq![e2]);
        let made = two_made(before);
        assert forall|i: int| 0 <= i < 2 implies (having(l, s))(
            seq![before[i]],
            #[trigger] made[0][i],
        ) by {}
        assert forall|i: int| 0 <= i < 2 implies (having(l, f))(
            seq![before[i]],
            #[trigger] made[1][i],
        ) by {}
        if mm.len() == 2 && made_of(before, having(l, s), mm[0]) && made_of(
            before,
            having(l, f),
            mm[1],
        ) {
            assert forall|i: int| 0 <= i < 2 implies #[trigger] mm[0][i] == made[0][i] by {
                assert((having(l, s))(seq![before[i]], mm[0][i]));
                assert((having(l, s))(seq![before[i]], made[0][i]));
            }
            assert forall|i: int| 0 <= i < 2 implies #[trigger] mm[1][i] == made[1][i] by {
                assert((having(l, f))(seq![before[i]], mm[1][i]));
                assert((having(l, f))(seq![before[i]], made[1][i]));
            }
            assert(mm[0] =~= made[0]);
            assert(mm[1] =~= made[1]);
        }
    }

    /// Time 2 is after time 1.
    proof fn two_after_one(t1: Value, t2: Value)
        requires
            number_of(t1) == Value::Int(1),
            number_of(t2) == Value::Int(2),
        ensures
            compared(t2, t1) == Order::After,
    {
        two_to_positive(1074);
        let unit = two_to(1074) as int;
        assert(1 * unit < 2 * unit) by (nonlinear_arith)
            requires
                unit > 0,
        ;
    }

    /// The later event is not earlier.
    proof fn not_earlier(a: Event, b: Event)
        requires
            compared(b("@timestamp"@), a("@timestamp"@)) == Order::After,
        ensures
            !earlier(b, a, by_time()),
    {
        let all = by_time().push("@id"@);
        assert(all[0] == "@timestamp"@);
        assert forall|i: int|
            0 <= i < all.len() && compared(b(all[i]), a(all[i])) == Order::Before && (forall|j: int|

                0 <= j < i ==> compared(b(#[trigger] all[j]), a(all[j]))
                    == Order::Tied) implies false by {
            if i > 0 {
                assert(compared(b(all[0]), a(all[0])) == Order::Tied);
            }
        }
    }

    /// Only one pick is there to make.
    proof fn one_pick(l: Text, s: Value, f: Value, before: Events, k: Pick)
        requires
            is_pick(two_queries(l, s, f), two_made(before), k),
        ensures
            k == the_match(),
    {
        let made = two_made(before);
        assert(0 <= k[0].0 < 2 && 0 <= k[0].1 < made[0][k[0].0].len());
        assert(0 <= k[1].0 < 2 && 0 <= k[1].1 < made[1][k[1].0].len());
        assert(k =~= the_match());
    }

    /// The two events are in turn, and are a match.
    proof fn the_one_match(q: Asked, l: Text, s: Value, f: Value, before: Events, distinct: bool)
        requires
            before.len() == 2,
            millis(before[0]) == 1,
            millis(before[1]) == 2,
            !earlier(before[1], before[0], by_time()),
        ensures
            is_match(q, two_queries(l, s, f), two_made(before), distinct, the_match()),
    {
        hide(compared);
        hide(earlier);
        let c = two_queries(l, s, f);
        let made = two_made(before);
        let m = the_match();
        assert(ev(made, m, 0) == before[0]);
        assert(ev(made, m, 1) == before[1]);
        assert(in_turn(c, made, m, 0, 1));
        assert(is_pick(c, made, m));
        assert(links_hold(c, made, m));
        assert(agree(c, made, m));
    }

    /// The match's row: the first event's time, and no other field.
    proof fn the_row(q: Asked, l: Text, s: Value, f: Value, before: Events)
        requires
            before.len() == 2,
            millis(before[0]) == 1,
            millis(before[1]) == 2,
            !second(q.env, "cql:correlate_time"@),
            there(before[0]("@timestamp"@)),
            before[0]("@id"@) == Value::Missing,
            before[0]("@ingesttimestamp"@) == Value::Missing,
        ensures
            is_row(
                q,
                before,
                two_queries(l, s, f),
                two_made(before),
                the_match(),
                one_field("@timestamp"@, before[0]("@timestamp"@)),
            ),
    {
        reveal_strlit("@timestamp");
        reveal_strlit("@id");
        reveal_strlit("@ingesttimestamp");
        let c = two_queries(l, s, f);
        let made = two_made(before);
        let m = the_match();
        let ts = "@timestamp"@;
        let row = one_field(ts, before[0](ts));
        assert(ev(made, m, 0) == before[0]);
        assert(ev(made, m, 1) == before[1]);
        assert forall|n: int, x: Text| 0 <= n < 2 implies !shown(c, made, m, n, x) by {}
        assert forall|n: int, x: Text| 0 <= n < 2 && standard(x) implies !there(
            row(#[trigger] dotted(c.nodes[n].name, x)),
        ) by {
            let d = dotted(c.nodes[n].name, x);
            assert(d[1] == '.');
            assert(ts[1] != '.');
        }
        assert(row("@id"@) == Value::Missing);
        assert(row("@ingesttimestamp"@) == Value::Missing);
        assert(standard(ts));
    }

    /// `S` and then `F` is one match, so its row comes out, and no answer without
    /// one is allowed.
    proof fn correlate_sane(q: Asked, l: Text, s: Value, f: Value, t1: Value, t2: Value)
        requires
            l != "@timestamp"@,
            l != "@id"@,
            l != "@ingesttimestamp"@,
            s != f,
            number_of(t1) == Value::Int(1),
            number_of(t2) == Value::Int(2),
            there(t1),
            !second(q.env, "cql:correlate_time"@),
    {
        hide(compared);
        hide(earlier);
        reveal_strlit("@timestamp");
        reveal_strlit("@id");
        reveal_strlit("@ingesttimestamp");
        let ts = "@timestamp"@;
        let c = two_queries(l, s, f);
        let before = two_events(l, s, f, t1, t2);
        let made = two_made(before);
        let m = the_match();
        assert(before[0](ts) == t1);
        assert(before[1](ts) == t2);
        assert(before[0](l) == s);
        assert(before[1](l) == f);
        assert(before[0]("@id"@) == Value::Missing);
        assert(before[0]("@ingesttimestamp"@) == Value::Missing);
        two_after_one(t1, t2);
        not_earlier(before[0], before[1]);
        the_queries(l, s, f, before, made);
        the_one_match(q, l, s, f, before, true);
        the_one_match(q, l, s, f, before, false);
        let kept = seq![m];
        let all = |k: Pick| is_match(q, c, made, true, k);
        let clash = |k: Pick, o: Pick| c.once && share(q, c, k, o);
        assert(of_root(c, kept, m) =~= kept) by {
            reveal_with_fuel(Seq::filter, 2);
            assert(kept.drop_last() =~= Seq::<Pick>::empty());
        }
        assert(kept_from(c, made, all, clash, kept)) by {
            assert forall|k: Pick| #[trigger] all(k) implies kept.contains(k) by {
                one_pick(l, s, f, before, k);
                assert(kept[0] == k);
            }
        }
        assert(kept_matches(q, c, made, true, kept));
        let row = one_field(ts, before[0](ts));
        the_row(q, l, s, f, before);
        let rows = seq![row];
        keeps_order(rows);
        assert forall|n: int| 0 <= n < 2 implies made_of(
            before,
            c.nodes[n].query,
            #[trigger] made[n],
        ) by {}
        assert(rows.len() == 1);
        assert(correlate(q, before, c, rows));
        // No match at all is not an answer.
        if correlate(q, before, c, Seq::empty()) {
            let (mm, kk, rr) = choose|mm: Seq<Made>, kk: Seq<Pick>, rr: Events|
                #![trigger kept_matches(q, c, mm, true, kk), rr.len()]
                mm.len() == c.nodes.len() && (forall|n: int|
                    0 <= n < c.nodes.len() ==> made_of(before, c.nodes[n].query, #[trigger] mm[n]))
                    && (kept_matches(q, c, mm, true, kk) || kept_matches(q, c, mm, false, kk))
                    && rr.len() == kk.len() && (forall|i: int|
                    0 <= i < kk.len() ==> is_row(q, before, c, mm, kk[i], #[trigger] rr[i]))
                    && in_any_order(rr, Seq::empty());
            assert(rr.len() == 0);
            assert(made_of(before, c.nodes[0].query, mm[0]));
            assert(made_of(before, c.nodes[1].query, mm[1]));
            the_queries(l, s, f, before, mm);
            assert(mm =~= made);
            let empty = Seq::<Pick>::empty();
            assert(kk =~= empty);
            assert(of_root(c, empty, m).len() == 0) by {
                reveal_with_fuel(Seq::filter, 1);
            }
            assert(!empty.contains(m));
            if kept_matches(q, c, made, true, kk) {
                let p = |k: Pick| is_match(q, c, made, true, k);
                assert(kept_from(c, made, p, clash, empty));
                assert(p(m));
            } else {
                let p = |k: Pick| is_match(q, c, made, false, k);
                assert(kept_from(c, made, p, clash, empty));
                assert(p(m));
            }
            assert(false);
        }
    }

}

} // verus!
