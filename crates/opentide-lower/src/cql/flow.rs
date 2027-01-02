//! The rows of a plan as the events that a stage of CQL reads, and what each kind of
//! node does to them.
//!
//! A flow is a plan, what the pipeline has made of its columns, and what its events
//! stand in the order of. [`flows`] says that the plan always gives a table, that its
//! rows are events that the stages so far may give, and that they are so in every
//! order that nothing rules out: a table has none of its own. The lemmas take a flow
//! over a node, with the stage's meaning as a relation of the events before and after.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply, Scope, Stop, Table, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{admits, blank, nowhere};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, over, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, KeepTies, PastKeep, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::first_in;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{directions, is_sorted, set_on, stands, within};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_on, lemma_keep_sorted_on, lemma_map_on};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, kept, tells, worth};

#[cfg(verus_keep_ghost)]
use super::held::{laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Layout, field};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::{Event, Events};

#[cfg(verus_keep_ghost)]
pub mod aggregates;
#[cfg(verus_keep_ghost)]
pub mod arrays;
#[cfg(verus_keep_ghost)]
pub mod boxes;
#[cfg(verus_keep_ghost)]
pub mod boxes_said;
#[cfg(verus_keep_ghost)]
pub mod branches;
#[cfg(verus_keep_ghost)]
pub mod bridge;
#[cfg(verus_keep_ghost)]
pub mod buckets;
#[cfg(verus_keep_ghost)]
pub mod chain;
#[cfg(verus_keep_ghost)]
pub mod columns;
#[cfg(verus_keep_ghost)]
pub mod correlate;
#[cfg(verus_keep_ghost)]
pub mod csv_stage;
pub mod csv_text;
#[cfg(verus_keep_ghost)]
pub mod drops;
#[cfg(verus_keep_ghost)]
pub mod fields;
#[cfg(verus_keep_ghost)]
pub mod fields_set;
#[cfg(verus_keep_ghost)]
pub mod fills;
#[cfg(verus_keep_ghost)]
pub mod filters;
#[cfg(verus_keep_ghost)]
pub mod flags;
#[cfg(verus_keep_ghost)]
pub mod folds;
#[cfg(verus_keep_ghost)]
pub mod folds_collect;
#[cfg(verus_keep_ghost)]
pub mod folds_count;
#[cfg(verus_keep_ghost)]
pub mod folds_distinct;
#[cfg(verus_keep_ghost)]
pub mod folds_extreme;
#[cfg(verus_keep_ghost)]
pub mod folds_latest;
#[cfg(verus_keep_ghost)]
pub mod folds_latest_said;
#[cfg(verus_keep_ghost)]
pub mod folds_list;
#[cfg(verus_keep_ghost)]
pub mod folds_mean;
#[cfg(verus_keep_ghost)]
pub mod folds_noughts;
pub mod folds_picked;
#[cfg(verus_keep_ghost)]
pub mod folds_row;
#[cfg(verus_keep_ghost)]
pub mod folds_sum;
#[cfg(verus_keep_ghost)]
pub mod joins;
#[cfg(verus_keep_ghost)]
pub mod joins_all;
#[cfg(verus_keep_ghost)]
pub mod joins_made;
#[cfg(verus_keep_ghost)]
pub mod joins_meets;
#[cfg(verus_keep_ghost)]
pub mod joins_pairs;
#[cfg(verus_keep_ghost)]
pub mod joins_parts;
#[cfg(verus_keep_ghost)]
pub mod joins_right;
#[cfg(verus_keep_ghost)]
pub mod json_nulls;
#[cfg(verus_keep_ghost)]
pub mod json_path;
#[cfg(verus_keep_ghost)]
pub mod json_plain;
#[cfg(verus_keep_ghost)]
pub mod json_prefixed;
#[cfg(verus_keep_ghost)]
pub mod json_reads;
#[cfg(verus_keep_ghost)]
pub mod json_stage;
#[cfg(verus_keep_ghost)]
pub mod json_terms;
#[cfg(verus_keep_ghost)]
pub mod json_top;
#[cfg(verus_keep_ghost)]
pub mod json_written;
#[cfg(verus_keep_ghost)]
pub mod keeps;
#[cfg(verus_keep_ghost)]
pub mod kv_classes;
#[cfg(verus_keep_ghost)]
pub mod kv_found;
#[cfg(verus_keep_ghost)]
pub mod kv_holds;
#[cfg(verus_keep_ghost)]
pub mod kv_lean;
#[cfg(verus_keep_ghost)]
pub mod kv_named;
#[cfg(verus_keep_ghost)]
pub mod kv_part;
#[cfg(verus_keep_ghost)]
pub mod kv_reads;
#[cfg(verus_keep_ghost)]
pub mod kv_regex;
#[cfg(verus_keep_ghost)]
pub mod kv_repeat;
#[cfg(verus_keep_ghost)]
pub mod kv_stage;
#[cfg(verus_keep_ghost)]
pub mod kv_text;
#[cfg(verus_keep_ghost)]
pub mod layouts;
#[cfg(verus_keep_ghost)]
pub mod mapped_by;
#[cfg(verus_keep_ghost)]
pub mod maps;
#[cfg(verus_keep_ghost)]
pub mod named;
#[cfg(verus_keep_ghost)]
pub mod orders;
#[cfg(verus_keep_ghost)]
pub mod parsed;
#[cfg(verus_keep_ghost)]
pub mod puts;
#[cfg(verus_keep_ghost)]
pub mod self_joins;
#[cfg(verus_keep_ghost)]
pub mod sets;
#[cfg(verus_keep_ghost)]
pub mod sieves;
#[cfg(verus_keep_ghost)]
pub mod sieves_stage;
#[cfg(verus_keep_ghost)]
pub mod sort_ends;
#[cfg(verus_keep_ghost)]
pub mod sort_keep;
#[cfg(verus_keep_ghost)]
pub mod sort_keyed;
pub mod sort_keys;
#[cfg(verus_keep_ghost)]
pub mod sort_made;
#[cfg(verus_keep_ghost)]
pub mod sort_names;
#[cfg(verus_keep_ghost)]
pub mod sort_nodes;
#[cfg(verus_keep_ghost)]
pub mod sort_number;
#[cfg(verus_keep_ghost)]
pub mod sort_page;
#[cfg(verus_keep_ghost)]
pub mod sort_reads;
#[cfg(verus_keep_ghost)]
pub mod sort_ready;
#[cfg(verus_keep_ghost)]
pub mod sort_rows;
#[cfg(verus_keep_ghost)]
pub mod sort_stages;
#[cfg(verus_keep_ghost)]
pub mod sort_terms;
#[cfg(verus_keep_ghost)]
pub mod sort_turned;
#[cfg(verus_keep_ghost)]
pub mod sorts;
#[cfg(verus_keep_ghost)]
pub mod tables;
#[cfg(verus_keep_ghost)]
pub mod turns;
#[cfg(verus_keep_ghost)]
pub mod ways;
#[cfg(verus_keep_ghost)]
pub mod widths;
#[cfg(verus_keep_ghost)]
pub mod windows;
#[cfg(verus_keep_ghost)]
use columns::settled;
#[cfg(verus_keep_ghost)]
use orders::*;

verus! {

// ---- Rows as events
/// What is asked of a row that no list function looks into: as `held::asked_of`.
pub open spec fn asked(g: Ground, query: Text, cols: Layout, row: Record) -> Asked {
    Asked {
        env: g.env,
        own: g.own,
        query,
        now: g.run.now,
        start: g.run.start,
        end: g.run.end,
        row,
        cols,
        held: Map::empty(),
    }
}

/// The event that a row is. Under the empty name, which no field has, it holds the
/// whole row: a condition may be a box that is asked of all of it.
pub open spec fn event_of(g: Ground, query: Text, cols: Layout, row: Record) -> Event {
    |name: Text|
        if name.len() == 0 {
            Value::Map(row)
        } else {
            field(asked(g, query, cols, row), name)
        }
}

/// Whether two events have the same in every field.
pub open spec fn alike(a: Event, b: Event) -> bool {
    forall|name: Text| name.len() > 0 ==> #[trigger] a(name) == #[trigger] b(name)
}

/// The same of some events, one by one.
pub open spec fn all_alike(a: Events, b: Events) -> bool {
    a.len() == b.len() && forall|i: int|
        0 <= i < a.len() ==> alike(#[trigger] a[i], #[trigger] b[i])
}

/// Whether a value is one that a field or an array of LogScale's may be: "a field
/// holds one string", and "an array is several fields" (profile, "lists"). The column of
/// an array holds its elements with no gap: none of them is missing.
pub open spec fn flat(v: Value) -> bool {
    !(v is Map) && (v matches Value::List(items) ==> forall|i: int|
        0 <= i < items.len() ==> !(#[trigger] items[i] is Map) && !(items[i] is List) && !(
        items[i] is Missing))
}

/// What holds of each row of a flow: its columns hold what the layout says, and no
/// field holds a map, which would hide another field behind a dot in its name.
pub open spec fn sound(g: Ground, query: Text, cols: Layout, row: Record) -> bool {
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& laid_out(asked(g, query, cols, row))
    &&& forall|name: Text| #[trigger] cols.numbers.contains(name) ==> !own(name)
    &&& forall|name: Text| !own(name) ==> flat(#[trigger] value_at(row, name))
    &&& one_strings(cols, row)
    &&& a_time(value_at(row, "$time"@))
    &&& a_time(value_at(row, "$arrived"@))
    &&& events_timed(cols, row)
}

/// While no stage has made rows of its own or taken the time from them, a row that has a
/// time of arrival has its time: an event "happened" at one (specs/mir.md, "Traces"). A row
/// that the query writes (`createEvents()`) has neither.
pub open spec fn events_timed(cols: Layout, row: Record) -> bool {
    !cols.changed && !cols.no_time && !(value_at(row, "$arrived"@) is Missing) ==> value_at(
        row,
        "$time"@,
    ) is Time
}

/// What a field holds that is no array: one string, and so does the id of an event that no
/// stage has changed. A column of an array holds its elements ([`flat`]).
pub open spec fn one_strings(cols: Layout, row: Record) -> bool {
    &&& forall|name: Text|
        !own(name) && !cols.lists.contains(name) ==> one_string(#[trigger] value_at(row, name))
    &&& !cols.changed ==> one_string(value_at(row, "$id"@))
}

/// Whether a value is a time whose milliseconds are a timestamp's
/// ([`super::seen::timestamped`]), or nothing.
pub open spec fn a_time(v: Value) -> bool {
    v is Missing || (v matches Value::Time(m) && super::seen::timestamped(m))
}

// ---- Flows
/// What a stage may make of some events, in a run.
pub type Stage = spec_fn(Ground, Events, Events) -> bool;

/// What the stages so far may have given, in a run.
pub type May = spec_fn(Ground, Events) -> bool;

/// Whether one row may stand before another, in a run.
pub type By = spec_fn(Ground, Record, Record) -> bool;

/// A flow, but for its plan.
pub ghost struct Shape {
    /// The text of the query.
    pub query: Text,
    /// What the pipeline has made of the columns.
    pub cols: Layout,
    /// What the events stand in the order of.
    pub by: By,
    /// What else is known of each row.
    pub also: spec_fn(Ground, Record) -> bool,
}

/// Whether a row is one of a flow: it is sound, and what else is known of it holds.
pub open spec fn fit(g: Ground, s: Shape, row: Record) -> bool {
    sound(g, s.query, s.cols, row) && (s.also)(g, row)
}

/// The events of a table, in the order it is written in, which says nothing.
pub open spec fn events(g: Ground, s: Shape, rows: Table) -> Events {
    rows.map_values(|t: Tuple| event_of(g, s.query, s.cols, t.row))
}

/// Some events in an order.
pub open spec fn arranged(of: Events, order: Seq<int>) -> Events {
    order.map_values(|i: int| of[i])
}

/// Whether an order puts no row behind one that has to stand after it.
pub open spec fn in_turn(g: Ground, by: By, rows: Table, order: Seq<int>) -> bool {
    &&& is_order(order, rows.len())
    &&& forall|i: int, j: int|
        0 <= i < j < order.len() ==> by(
            g,
            rows[#[trigger] order[i]].row,
            rows[#[trigger] order[j]].row,
        )
}

/// Whether the rows of a table are events that the stages so far may give, in every
/// order they may stand in, of which there is one.
pub open spec fn sits(g: Ground, s: Shape, may: May, rows: Table) -> bool {
    &&& forall|i: int| 0 <= i < rows.len() ==> fit(g, s, (#[trigger] rows[i]).row)
    &&& exists|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order)
    &&& forall|order: Seq<int>| #[trigger]
        in_turn(g, s.by, rows, order) ==> may(g, arranged(events(g, s, rows), order))
}

/// Whether a plan of a draft is a flow of this shape: it gives a table in every run,
/// and one that `sits`.
pub open spec fn flows(j: formal::Json, names: Names, s: Shape, may: May) -> bool {
    table_of(j, names, |g: Ground, rows: Table| sits(g, s, may, rows))
}

/// What there may be behind one more stage. The stage says what each field holds, and
/// not how the module writes the row.
pub open spec fn behind(may: May, stage: Stage) -> May {
    |g: Ground, after: Events|
        exists|before: Events, made: Events| #[trigger]
            may(g, before) && #[trigger] stage(g, before, made) && all_alike(made, after)
}

/// Whether a record is one that a row of LogScale's may be: fields that hold what a
/// field may hold, none under a name of the module's own.
pub open spec fn a_row(r: Record) -> bool {
    forall|i: int| 0 <= i < r.len() ==> !own((#[trigger] r[i]).0) && one_string(r[i].1)
}

/// Whether what is answered for rows holds rows of LogScale's where it holds records.
pub open spec fn answers_rows(v: Value) -> bool {
    &&& one(v) matches Value::Map(r) ==> a_row(r)
    &&& forall|i: int|
        0 <= i < listed(v).len() ==> (one(#[trigger] listed(v)[i]) matches Value::Map(r) ==> a_row(
            r,
        ))
}

/// What is taken for granted of one event of a run: a field holds what a field may hold,
/// none is under a name of the module's own, and the milliseconds of its time and of its
/// arrival are timestamps ([`super::seen::timestamped`]).
pub open spec fn logged(v: opentide_semantics::env::Event) -> bool {
    &&& a_row(v.fields)
    &&& super::seen::timestamped(v.time)
    &&& super::seen::timestamped(v.arrived)
}

/// The same of every event of a run.
pub open spec fn logged_fields(g: Ground) -> bool {
    forall|i: int| 0 <= i < g.run.events.len() ==> logged(#[trigger] g.run.events[i])
}

/// Whether a value is one text, or none.
pub open spec fn a_text(v: Value) -> bool {
    v is Str || v is Missing
}

/// What is taken for granted of the lookup files of a run, and of nothing else of the
/// environment: a cell is one text, or missing. An uploaded file is CSV or JSON, and
/// `match()` compares its cells "using exact string matching" (functions-match).
#[verifier::opaque]
pub open spec fn text_files(g: Ground) -> bool {
    forall|file: Text, i: int, name: Text|
        0 <= i < (g.env.references)(file).len() ==> a_text(
            #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), name),
        )
}

/// A run has a file with a row that meets it, so that it asks for more than files
/// without rows.
pub proof fn lemma_some_file_is_text() -> (g: Ground)
    ensures
        text_files(g),
        (g.env.references)(Seq::empty()).len() == 1,
{
    let row: Record = Seq::empty();
    let env = Env { references: |file: Text| seq![row], ..blank() };
    let g = Ground { env, own: Map::empty(), run: arbitrary() };
    reveal(text_files);
    assert forall|file: Text, i: int, name: Text|
        0 <= i < (g.env.references)(file).len() implies a_text(
        #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), name),
    ) by {
        reveal_with_fuel(Seq::filter, 1);
        assert(stored(row) =~= Seq::<(Text, Value)>::empty());
        reveal_with_fuel(opentide_semantics::value::place, 1);
    }
    g
}

/// A run has events that meet it: here one that happened in 2026 and arrived a second later.
pub proof fn lemma_some_event_is_logged() -> (g: Ground)
    ensures
        logged_fields(g),
        g.run.events.len() == 1,
{
    let time = 1_770_000_000_000_000_000int;
    let v = opentide_semantics::env::Event {
        id: Seq::empty(),
        source: Seq::empty(),
        time,
        arrived: time + 1_000_000_000,
        fields: Seq::empty(),
    };
    let run = opentide_semantics::env::Run { events: seq![v], ..arbitrary() };
    Ground { env: arbitrary(), own: Map::empty(), run }
}

/// What is taken for granted of LogScale's answers: a field holds one value, and an
/// array is several fields. So no answer about an event is a map or a list in a list.
///
/// And of a function of LogScale's that nothing here computes: it always answers, for a
/// value with one string ([`super::seen::vendors`]), and for rows with rows of such fields,
/// none under a name of the module's own. A box for which something is vouched (`holds`) is
/// left out of the last two, since it may only answer what meets that: asking for both would
/// leave no environment (#5417).
pub open spec fn vendors(g: Ground) -> bool {
    &&& super::seen::vendors(g.env)
    &&& forall|ask: Ask| #[trigger]
        (g.env.boxes)(ask) matches Reply::Gives(v) ==> (ask.inputs.len() > 0
            && ask.call.holds is None ==> answers_rows(v))
}

/// Some run of any module meets what a flow takes for granted of the vendor, so that no
/// theorem over a flow is about nothing. (Which row, and which plans, is the caller's: the
/// plans a world has are those of its module, and its rows are those of its events.)
pub proof fn lemma_some_flow_is_met(m: Module)
    ensures
        exists|w: World|
            w.module == m && admits(m, w.env) && vendors(#[trigger] ground(w)) && logged_fields(
                ground(w),
            ) && text_files(ground(w)),
{
    super::seen::lemma_answering(m);
    let e = super::seen::answering(m);
    let w = World { env: e, ..nowhere(m) };
    assert(answers_rows(Value::Missing)) by {
        assert(listed(Value::Missing) =~= seq![Value::Missing]);
    }
    assert(vendors(ground(w)));
    assert(logged_fields(ground(w)));
    assert(text_files(ground(w))) by {
        reveal(text_files);
    }
}

/// The plans a session has names for, in a run of a query of LogScale's.
pub open spec fn names_of(plans: Seq<(Text, formal::Json)>, once: Seq<Text>) -> Names {
    Names { plans, once, given: |g: Ground| vendors(g) && logged_fields(g) && text_files(g) }
}

// ---- What a value is asked of
/// Whether an event is the row that something is asked of.
pub open spec fn is_row(g: Ground, q: Asked, e: Event) -> bool {
    &&& q == asked(g, q.query, q.cols, q.row)
    &&& sound(g, q.query, q.cols, q.row)
    &&& e == event_of(g, q.query, q.cols, q.row)
}

/// What an expression, a condition or a function says of what it is asked of.
pub type Says = spec_fn(Asked) -> Value;

/// What several of them say, one after another.
pub type Each = spec_fn(Asked) -> Seq<Value>;

/// What a stage may make of one event, in a run.
pub type Does = spec_fn(Ground, Event, Event) -> bool;

/// `field := value`: "f is unchanged" where the value is none.
pub open spec fn assigns(name: Text, value: Says) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event|
        exists|q: Asked| #[trigger]
            is_row(g, q, x) && y == super::stages::rows::assigned(x, name, value(q))
}

/// Whether the terms of a map, a filter or a key are asked of rows that fit the columns.
pub open spec fn worth_there(
    names: Names,
    query: Text,
    cols: Layout,
    term: Term,
    value: Says,
) -> bool {
    forall|w: World, here: Scope|
        has_plans(w, names) && #[trigger] sound(ground(w), query, cols, here.row)
            ==> #[trigger] worth(w, term, here, value(asked(ground(w), query, cols, here.row)))
}

/// Whether what is said of a row that fits is what a field may hold, and a number or
/// nothing where it is said to be one.
pub open spec fn holds_field(
    names: Names,
    query: Text,
    cols: Layout,
    value: Says,
    number: bool,
) -> bool {
    forall|w: World, row: Record|
        #![trigger has_plans(w, names), sound(ground(w), query, cols, row)]
        has_plans(w, names) && sound(ground(w), query, cols, row) ==> {
            let v = value(asked(ground(w), query, cols, row));
            settled(v) && one_string(v) && (number ==> numeral(v) || v is Missing)
        }
}

// ---- Orders
/// Whether one event may stand before another, in a run.
pub type Before = spec_fn(Ground, Event, Event) -> bool;

/// Whether rows that stand in one order are events that stand in the other.
pub open spec fn stands_as(s: Shape, by: By, is: Before) -> bool {
    forall|g: Ground, a: Record, b: Record| #[trigger]
        by(g, a, b) && fit(g, s, a) && fit(g, s, b) ==> is(
            g,
            event_of(g, s.query, s.cols, a),
            event_of(g, s.query, s.cols, b),
        )
}

/// The first `n` of the events in an order: `rows::first_of`, with the order apart.
pub open spec fn firsts(by: Before, n: nat) -> Stage {
    |g: Ground, before: Events, after: Events|
        super::stages::rows::first_of(before, |a: Event, b: Event| by(g, a, b), n, after)
}

/// Each event as `does` changes it.
pub open spec fn each_by(does: spec_fn(Ground, Event, Event) -> bool) -> Stage {
    |g: Ground, before: Events, after: Events|
        super::stages::rows::each(before, |x: Event, y: Event| does(g, x, y), after)
}

// ---- What each node does
/// The first rows in an order, as a table of a flow.
proof fn lemma_first_sits(
    g: Ground,
    s: Shape,
    by: By,
    is: Before,
    may: May,
    rows: Table,
    found: Seq<int>,
    n: nat,
)
    requires
        sits(g, s, may, rows),
        stands_as(s, by, is),
        in_turn(g, by, rows, found),
    ensures
        sits(g, Shape { by, ..s }, behind(may, firsts(is, n)), first_in(rows, found, n)),
{
    let stage = firsts(is, n);
    let t = Shape { by, ..s };
    let out = first_in(rows, found, n);
    let m = out.len();
    let len = rows.len();
    let (all, few) = (events(g, s, rows), events(g, t, out));
    assert forall|i: int| 0 <= i < m implies out[i] == rows[#[trigger] found[i]] && few[i]
        == all[found[i]] by {}
    assert forall|i: int| 0 <= i < m implies fit(g, t, (#[trigger] out[i]).row) by {
        assert(out[i] == rows[found[i]]);
    }
    let same = Seq::new(m, |i: int| i);
    assert(in_turn(g, by, out, same)) by {
        assert forall|i: int, j: int| 0 <= i < j < m implies by(
            g,
            out[#[trigger] same[i]].row,
            out[#[trigger] same[j]].row,
        ) by {
            assert(by(g, rows[found[i]].row, rows[found[j]].row));
        }
    }
    let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    let before = arranged(all, was);
    assert(may(g, before));
    assert forall|order: Seq<int>| #[trigger] in_turn(g, by, out, order) implies behind(may, stage)(
        g,
        arranged(few, order),
    ) by {
        let after = arranged(few, order);
        let turned = moved(found, order);
        lemma_moved(found, order, len, m);
        let seen = seen_from(was, turned);
        lemma_seen_from(was, turned, len);
        let not_after = |a: Event, b: Event| is(g, a, b);
        assert forall|i: int| 0 <= i < len implies before[#[trigger] seen[i]] == all[turned[i]] by {
            assert(was[seen[i]] == turned[i]);
        }
        assert forall|i: int, j: int| 0 <= i < j < seen.len() implies not_after(
            before[#[trigger] seen[i]],
            before[#[trigger] seen[j]],
        ) by {
            assert(0 <= turned[i] < len && 0 <= turned[j] < len);
            assert(by(g, rows[turned[i]].row, rows[turned[j]].row)) by {
                if j < m {
                    assert(by(g, out[order[i]].row, out[order[j]].row));
                    assert(0 <= order[i] < m && 0 <= order[j] < m);
                } else if i < m {
                    assert(0 <= order[i] < m);
                    assert(by(g, rows[found[order[i]]].row, rows[found[j]].row));
                } else {
                    assert(by(g, rows[found[i]].row, rows[found[j]].row));
                }
            }
        }
        assert(after =~= Seq::new(
            super::stages::rows::fewer(n, before.len()),
            |i: int| before[seen[i]],
        )) by {
            assert forall|i: int| 0 <= i < m implies #[trigger] after[i] == before[seen[i]] by {
                assert(0 <= order[i] < m);
                assert(after[i] == few[order[i]]);
            }
        }
        assert(is_order(seen, before.len()));
        assert(super::stages::rows::first_of(before, not_after, n, after));
        assert(may(g, before) && stage(g, before, after) && all_alike(after, after));
        assert(behind(may, stage)(g, after));
    }
    assert(in_turn(g, t.by, out, same));
}

/// A `keep` gives the first events in the order that its keys say, whatever the engine
/// makes of a tie. `by` is that order, `is` the same as the stage says it, and `values`
/// what the keys read of a row.
pub proof fn lemma_keep_flows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    by: By,
    is: Before,
    n: nat,
    values: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        flows(input, names, s, may),
        stands_as(s, by, is),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> keeps_by(
                w,
                p,
                input,
                s,
                by,
                n,
                values,
            ),
    ensures
        flows(j, names, Shape { by, ..s }, behind(may, firsts(is, n))),
{
    let stage = firsts(is, n);
    let t = Shape { by, ..s };
    let last = |g: Ground, rows: Table| sits(g, t, behind(may, stage), rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(keeps_by(w, p, input, s, by, n, values));
        if let means::Plan::Keep { input: q, n: count, per, order, ties, past } = p {
            lemma_table_of(w, input, *q, at.part(0), names, first);
            let rows = table(w, *q, at.part(0))->Ok_0;
            let of = |row: Record| values(g, row);
            let good = |row: Record| fit(g, s, row);
            assert forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k
                    < order->Set_0.len() implies #[trigger] gives(
                w,
                order->Set_0[k].by,
                here,
                of(here.row)[k],
            ) by {}
            assert forall|row: Record| #[trigger] of(row).len() == p->Keep_order->Set_0.len() by {}
            lemma_keep_sorted_on(w, p, at, of, good);
            let ways = directions(w.env, order->Set_0);
            let found = choose|found: Seq<int>| #[trigger]
                is_order(found, rows.len()) && is_sorted(rows, found, ways, of) && table(w, p, at)
                    == Ok::<Table, Stop>(first_in(rows, found, taken(w.env, count)));
            assert(in_turn(g, by, rows, found)) by {
                assert forall|i: int, k: int| 0 <= i < k < found.len() implies by(
                    g,
                    rows[#[trigger] found[i]].row,
                    rows[#[trigger] found[k]].row,
                ) by {
                    assert(0 <= found[i] < rows.len() && 0 <= found[k] < rows.len());
                    let (a, b) = (rows[found[i]].row, rows[found[k]].row);
                    assert(good(a) && good(b));
                }
            }
            lemma_first_sits(g, s, by, is, may, rows, found, n);
        }
    }
    reveal(table_of);
}

/// Whether a plan is a `keep` over `input` whose keys read `values` of a sound row,
/// and put the rows in the order `by`.
pub open spec fn keeps_by(
    w: World,
    p: means::Plan,
    input: formal::Json,
    s: Shape,
    by: By,
    n: nat,
    values: spec_fn(Ground, Record) -> Seq<Value>,
) -> bool {
    let g = ground(w);
    p matches means::Plan::Keep { input: q, n: count, per, order, ties, past } && {
        &&& says_plan(input, *q)
        &&& taken(w.env, count) == n
        &&& per.terms.len() == 0
        &&& ties == means::Choice::Set(KeepTies::Pick)
        &&& past == means::Choice::Set(PastKeep::Cut)
        &&& order matches means::Choice::Set(keys) && {
            &&& forall|row: Record| (#[trigger] values(g, row)).len() == keys.len()
            &&& forall|here: Scope, k: int|
                fit(g, s, here.row) && 0 <= k < keys.len() ==> #[trigger] gives(
                    w,
                    keys[k].by,
                    here,
                    values(g, here.row)[k],
                )
            &&& forall|a: Record, b: Record| #[trigger]
                fit(g, s, a) && #[trigger] fit(g, s, b) && !(stands(
                    directions(w.env, keys),
                    as_keys(values(g, a)),
                    as_keys(values(g, b)),
                    keys.len(),
                ) is After) ==> by(g, a, b)
        }
    }
}

/// Of any two rows one may stand before the other, and so on from one to the next.
pub open spec fn an_order(by: By) -> bool {
    &&& forall|g: Ground, a: Record, b: Record| #[trigger] by(g, a, b) || by(g, b, a)
    &&& forall|g: Ground, a: Record, b: Record, c: Record| #[trigger]
        by(g, a, b) && #[trigger] by(g, b, c) ==> by(g, a, c)
}

/// The events that a condition holds of.
pub open spec fn only(holds: spec_fn(Ground, Event) -> bool) -> Stage {
    |g: Ground, before: Events, after: Events| after == before.filter(|e: Event| holds(g, e))
}

/// The rows a condition holds of, as a table of a flow. An order they may stand in is
/// what is left of one that all may stand in.
pub proof fn lemma_kept_sits(
    g: Ground,
    s: Shape,
    may: May,
    rows: Table,
    holds: spec_fn(Ground, Event) -> bool,
)
    requires
        sits(g, s, may, rows),
        an_order(s.by),
    ensures
        sits(
            g,
            s,
            behind(may, only(holds)),
            kept(rows, |row: Record| holds(g, event_of(g, s.query, s.cols, row))),
        ),
{
    let passes = |row: Record| holds(g, event_of(g, s.query, s.cols, row));
    let out = kept(rows, passes);
    let n = rows.len();
    let (all, few) = (events(g, s, rows), events(g, s, out));
    let is = |e: Event| holds(g, e);
    let p = |i: int| 0 <= i < n && is(all[i]);
    let not = |i: int| !p(i);
    let le = |i: int, j: int| (s.by)(g, rows[i].row, rows[j].row);
    assert(a_line(le));
    // Where each row that is kept stood.
    let numbers = Seq::new(n, |i: int| i);
    let places = numbers.filter(p);
    lemma_filter_in_line(numbers, |i: int, j: int| true, p);
    lemma_filter_made(numbers, |i: int| rows[i], |one: Tuple| passes(one.row), p);
    assert(numbers.map_values(|i: int| rows[i]) =~= rows);
    assert(out == places.map_values(|i: int| rows[i]));
    assert forall|x: int| #[trigger] numbers.contains(x) <==> 0 <= x < n by {
        if 0 <= x < n {
            assert(numbers[x] == x);
        }
    }
    let m = out.len();
    assert forall|k: int| 0 <= k < m implies p(#[trigger] places[k]) && out[k] == rows[places[k]]
        && few[k] == all[places[k]] by {
        assert(places.contains(places[k]));
    }
    assert forall|i: int| 0 <= i < m implies fit(g, s, (#[trigger] out[i]).row) by {
        assert(out[i] == rows[places[i]]);
    }
    let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
    assert(in_line(was, le));
    assert(was.no_duplicates());
    assert forall|x: int| #[trigger] was.contains(x) <==> 0 <= x < n by {
        if 0 <= x < n {
            lemma_order_has(was, n, x);
        }
    }
    lemma_filter_in_line(was, le, p);
    lemma_filter_in_line(was, le, not);
    let lost = was.filter(not);
    // There is an order.
    let stay = was.filter(p);
    let at = |x: int| choose|k: int| 0 <= k < m && #[trigger] places[k] == x;
    let first = stay.map_values(at);
    assert forall|i: int| 0 <= i < stay.len() implies 0 <= #[trigger] first[i] < m
        && places[first[i]] == stay[i] by {
        assert(stay.contains(stay[i]));
        assert(places.contains(stay[i]));
    }
    assert forall|x: int| #[trigger] first.contains(x) <==> 0 <= x < m by {
        if 0 <= x < m {
            assert(places.contains(places[x]));
            assert(stay.contains(places[x]));
            let i = choose|i: int| 0 <= i < stay.len() && stay[i] == places[x];
            assert(places[first[i]] == places[x]);
            assert(first[i] == x);
        }
    }
    assert(first.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < j < first.len() implies first[i] != first[j] by {
            assert(stay[i] != stay[j]);
            assert(places[first[i]] == stay[i] && places[first[j]] == stay[j]);
        }
    }
    lemma_is_order(first, m);
    assert(in_turn(g, s.by, out, first)) by {
        assert forall|i: int, j: int| 0 <= i < j < first.len() implies (s.by)(
            g,
            out[#[trigger] first[i]].row,
            out[#[trigger] first[j]].row,
        ) by {
            assert(le(stay[i], stay[j]));
        }
    }
    // And each is what is left of one that all may stand in.
    assert forall|order: Seq<int>| #[trigger] in_turn(g, s.by, out, order) implies behind(
        may,
        only(holds),
    )(g, arranged(few, order)) by {
        let a = order.map_values(|k: int| places[k]);
        assert forall|i: int| 0 <= i < a.len() implies p(#[trigger] a[i]) && 0 <= order[i] < m by {}
        assert(a.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < a.len() implies a[i] != a[j] by {
                assert(order[i] != order[j]);
                assert(places[order[i]] != places[order[j]]);
            }
        }
        assert(in_line(a, le)) by {
            assert forall|i: int, j: int| 0 <= i < j < a.len() implies le(
                #[trigger] a[i],
                #[trigger] a[j],
            ) by {
                assert((s.by)(g, out[order[i]].row, out[order[j]].row));
            }
        }
        assert forall|i: int| 0 <= i < lost.len() implies !p(#[trigger] lost[i]) by {
            assert(lost.contains(lost[i]));
        }
        lemma_merged(a, lost, le, p);
        let whole = merged(a, lost, le);
        assert forall|x: int| #[trigger] whole.contains(x) <==> 0 <= x < n by {
            if a.contains(x) {
                let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
                assert(p(a[i]));
            }
            if 0 <= x < n {
                assert(was.contains(x));
                if p(x) {
                    assert(places.contains(x));
                    let k = choose|k: int| 0 <= k < m && places[k] == x;
                    lemma_order_has(order, m, k);
                    let i = choose|i: int| 0 <= i < m && order[i] == k;
                    assert(a[i] == x);
                } else {
                    assert(lost.contains(x));
                }
            }
            if lost.contains(x) {
                assert(was.contains(x));
            }
        }
        lemma_is_order(whole, n);
        assert(in_turn(g, s.by, rows, whole));
        let before = arranged(all, whole);
        assert(may(g, before));
        assert forall|i: int| 0 <= i < whole.len() implies p(#[trigger] whole[i]) == is(
            all[whole[i]],
        ) by {
            assert(whole.contains(whole[i]));
        }
        lemma_filter_made(whole, |i: int| all[i], is, p);
        let after = arranged(few, order);
        assert(after =~= a.map_values(|i: int| all[i]));
        assert(only(holds)(g, before, after));
        assert(all_alike(after, after));
    }
}

/// Whether a plan is a filter over `input` whose condition says of a sound row what the
/// stage's does.
pub open spec fn filters_by(
    w: World,
    p: means::Plan,
    input: formal::Json,
    s: Shape,
    holds: spec_fn(Ground, Event) -> bool,
) -> bool {
    let g = ground(w);
    p matches means::Plan::Filter { input: q, condition } && {
        &&& says_plan(input, *q)
        &&& forall|here: Scope|
            fit(g, s, here.row) ==> #[trigger] tells(
                w,
                condition,
                here,
                holds(g, event_of(g, s.query, s.cols, here.row)),
            )
    }
}

/// A filter keeps the events its condition holds of, and the order they stand in.
pub proof fn lemma_filter_flows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    holds: spec_fn(Ground, Event) -> bool,
)
    requires
        flows(input, names, s, may),
        an_order(s.by),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> filters_by(w, p, input, s, holds),
    ensures
        flows(j, names, s, behind(may, only(holds))),
{
    let last = |g: Ground, rows: Table| sits(g, s, behind(may, only(holds)), rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(filters_by(w, p, input, s, holds));
        if let means::Plan::Filter { input: q, condition } = p {
            lemma_table_of(w, input, *q, at.part(0), names, first);
            let rows = table(w, *q, at.part(0))->Ok_0;
            let passes = |row: Record| holds(g, event_of(g, s.query, s.cols, row));
            let good = |row: Record| fit(g, s, row);
            lemma_filter_on(w, p, at, passes, good);
            lemma_kept_sits(g, s, may, rows, holds);
        }
    }
    reveal(table_of);
}

/// Whether an event is what a stage may make of another, but for the parts of the row
/// that no field reads.
pub open spec fn changes(
    g: Ground,
    does: spec_fn(Ground, Event, Event) -> bool,
    before: Event,
    after: Event,
) -> bool {
    exists|made: Event| #[trigger] does(g, before, made) && alike(made, after)
}

/// A `map` changes each event as the stage says, and no order: `does` is what the
/// stage may make of one event.
pub proof fn lemma_map_flows(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    does: spec_fn(Ground, Event, Event) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        flows(input, names, s, may),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> maps_by(
                w,
                p,
                input,
                s,
                t,
                does,
                values,
            ),
    ensures
        flows(j, names, t, behind(may, each_by(does))),
{
    let stage = each_by(does);
    let last = |g: Ground, rows: Table| sits(g, t, behind(may, stage), rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(maps_by(w, p, input, s, t, does, values));
        if let means::Plan::Map { input: q, set, keep, drop } = p {
            lemma_table_of(w, input, *q, at.part(0), names, first);
            let rows = table(w, *q, at.part(0))->Ok_0;
            let of = |row: Record| values(g, row);
            let good = |row: Record| fit(g, s, row);
            assert forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < set.len() implies #[trigger] gives(
                w,
                set[k].1,
                here,
                of(here.row)[k],
            ) by {}
            lemma_map_on(w, p, at, of, good);
            let to = |row: Record| set_on(row, set, keep, drop, values(g, row));
            let out = rows.map_values(|x: Tuple| Tuple { row: to(x.row), ..x });
            assert(table(w, p, at)->Ok_0 =~= out);
            let (old, new) = (events(g, s, rows), events(g, t, out));
            assert forall|i: int| 0 <= i < rows.len() implies {
                &&& fit(g, t, (#[trigger] out[i]).row)
                &&& changes(g, does, old[i], new[i])
            } by {
                assert(good(rows[i].row));
            }
            assert forall|i: int, k: int|
                0 <= i < rows.len() && 0 <= k < rows.len() implies #[trigger] (t.by)(
                g,
                out[i].row,
                out[k].row,
            ) == (s.by)(g, rows[i].row, rows[k].row) by {
                assert(good(rows[i].row) && good(rows[k].row));
            }
            assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, out, order) implies in_turn(
                g,
                s.by,
                rows,
                order,
            ) && behind(may, stage)(g, arranged(new, order)) by {
                assert forall|i: int, k: int| 0 <= i < k < order.len() implies (s.by)(
                    g,
                    rows[#[trigger] order[i]].row,
                    rows[#[trigger] order[k]].row,
                ) by {
                    assert(0 <= order[i] < rows.len() && 0 <= order[k] < rows.len());
                    assert((t.by)(g, out[order[i]].row, out[order[k]].row));
                }
                let (before, after) = (arranged(old, order), arranged(new, order));
                assert(in_turn(g, s.by, rows, order));
                assert(may(g, before));
                let made = Seq::new(
                    before.len(),
                    |i: int|
                        choose|e: Event| #[trigger] does(g, before[i], e) && alike(e, after[i]),
                );
                assert forall|i: int| 0 <= i < before.len() implies does(
                    g,
                    before[i],
                    #[trigger] made[i],
                ) && alike(made[i], after[i]) by {
                    assert(0 <= order[i] < rows.len());
                    assert(changes(g, does, old[order[i]], new[order[i]]));
                }
                assert(may(g, before) && stage(g, before, made) && all_alike(made, after));
            }
            let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
            assert(in_turn(g, t.by, out, was)) by {
                assert forall|i: int, k: int| 0 <= i < k < was.len() implies (t.by)(
                    g,
                    out[#[trigger] was[i]].row,
                    out[#[trigger] was[k]].row,
                ) by {
                    assert(0 <= was[i] < rows.len() && 0 <= was[k] < rows.len());
                }
            }
        }
    }
    reveal(table_of);
}

/// Whether a plan is a `map` over `input` whose terms have `values` on a sound row, and
/// make of it what the stage does; and whether the events stand to each other as they
/// did.
pub open spec fn maps_by(
    w: World,
    p: means::Plan,
    input: formal::Json,
    s: Shape,
    t: Shape,
    does: spec_fn(Ground, Event, Event) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
) -> bool {
    let g = ground(w);
    p matches means::Plan::Map { input: q, set, keep, drop } && {
        let to = |row: Record| set_on(row, set, keep, drop, values(g, row));
        &&& says_plan(input, *q)
        &&& forall|here: Scope, k: int|
            fit(g, s, here.row) && 0 <= k < set.len() ==> #[trigger] gives(
                w,
                set[k].1,
                here,
                values(g, here.row)[k],
            )
        &&& forall|row: Record| #[trigger]
            fit(g, s, row) ==> {
                &&& fit(g, t, to(row))
                &&& changes(
                    g,
                    does,
                    event_of(g, s.query, s.cols, row),
                    event_of(g, t.query, t.cols, to(row)),
                )
            }
        &&& forall|a: Record, b: Record| #[trigger]
            fit(g, s, a) && #[trigger] fit(g, s, b) ==> (t.by)(g, to(a), to(b)) == (s.by)(g, a, b)
    }
}

} // verus!
