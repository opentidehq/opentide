//! What a call means as a stage, by its name: the reading of its family. A family
//! without a reading of its own yet is a name that its proof is to define.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Assignment, Call, Called, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::BoxRows;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Says, Stage, all_alike, assigns, each_by};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::captures::regex_groups;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::values::call_value;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    self, Asked, Layout, args_of, argument, column_of, last_open, list_column, room, unticked,
};
#[cfg(verus_keep_ghost)]
pub use super::super::arrays::array_means;
#[cfg(verus_keep_ghost)]
pub use super::super::parsed::{field_means, parse_means};
#[cfg(verus_keep_ghost)]
use super::super::{self as stages, Event, Events, rows};
#[cfg(verus_keep_ghost)]
use super::boxes::{all_box, left_open};
#[cfg(verus_keep_ghost)]
use super::columns::{
    assign_stage, default_stage, drop_stage, items_given, name_in, rename_stage, rows_asked,
    select_stage, spelled,
};
#[cfg(verus_keep_ghost)]
use super::filters::{Captures, Test, passing, takes};
// `sort()`, `table()`, `head()` and `tail()`: their reading is in `orders`.
#[cfg(verus_keep_ghost)]
pub use super::orders::sort_means;
// The aggregate functions and `[f(), g()]` (`aggregates`), named here as every family is.
#[cfg(verus_keep_ghost)]
pub use super::aggregates::{aggregate_means, stats_means};
#[cfg(verus_keep_ghost)]
pub use super::joins::{correlate_means, join_means, join_not_means, sequence_means};

verus! {

// ---- Words the stages share
/// Whether a stage is one that a box may be: it says nothing beyond what is known of
/// its rows: what LogScale answered when it was asked for it.
pub open spec fn is_box(stage: Stage) -> bool {
    exists|name: Text, rows: BoxRows, fields: Option<Set<Text>>|
        stage == #[trigger] left_open(name, rows, fields)
}

/// One stage, and then another.
pub open spec fn then(first: Stage, second: Stage) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|made: Events, between: Events|
            #![trigger first(g, before, made), second(g, between, after)]
            first(g, before, made) && all_alike(made, between) && second(g, between, after)
}

/// Some stages, one after another; there is at least one.
pub open spec fn composed(stages: Seq<Stage>) -> Stage
    decreases stages.len(),
{
    if stages.len() <= 1 {
        stages[0]
    } else {
        then(composed(stages.drop_last()), stages.last())
    }
}

/// Whether a name can be written as a column: it is not empty, and it is no
/// element of an array that is one column. A name that only begins like an element, as
/// `a[0].x`, is a field of its own.
pub open spec fn writable(cols: Layout, name: Text) -> bool {
    let at = last_open(name);
    &&& name.len() > 0
    &&& !cols.lists.contains(column_of(name))
    &&& !(0 <= at && name.last() == ']' && cols.lists.contains(list_column(name.take(at))))
}

/// A stage, and then the fields that the named groups of its expressions add.
pub open spec fn captured(stage: Stage, query: Text, cols: Layout, of: Captures) -> Stage {
    if of.len() == 0 {
        stage
    } else {
        then(stage, each_by(takes(query, cols, of)))
    }
}

/// What the named groups of a filter function add. Only `regex()` takes a regular
/// expression whose groups are fields. `test()` "evaluates an arbitrary expression as a
/// boolean value" (functions-test): no page says that it adds a field, also where a
/// `regex()` stands in the expression.
pub open spec fn call_captures(query: Text, call: Call, depth: nat) -> Captures {
    if call.name@ == "regex"@ {
        regex_groups(call)
    } else {
        Seq::empty()
    }
}

// ---- What the catalogue says of a function
/// The parameter that `field =~ f()` gives the field to: the function's `field` or
/// `string`, where it has one.
pub uninterp spec fn field_parameter(call: Call) -> Option<Text>;

/// Whether the function has an `as` parameter.
pub uninterp spec fn takes_as(call: Call) -> bool;

/// The column that a function writes by default, where it has a default.
pub uninterp spec fn default_output(call: Call) -> Option<Text>;

/// The unnamed parameter of a function where it is not of text: the field it reads.
pub uninterp spec fn input_parameter(call: Call) -> Option<Text>;

/// Whether two places of a query's text read the same.
pub uninterp spec fn written_alike(query: Text, a: ByteSpan, b: ByteSpan) -> bool;

// ---- `field =~ f()` and `field := f()`
/// The call that `field =~ f()` is: "the field as the argument of the function"
/// (`operators.toml`), once also where the call names it.
pub open spec fn binds_field(query: Text, call: Call, field: Arg, bound: Call) -> bool {
    let name = match field_parameter(call) {
        Some(p) => p,
        None => "field"@,
    };
    let said = exists|i: int|
        0 <= i < args_of(call).len() && (#[trigger] args_of(call)[i]).0 == name && written_alike(
            query,
            args_of(call)[i].1.at,
            field.at,
        );
    &&& bound.name == call.name
    &&& bound.known == call.known
    &&& bound.at == call.at
    &&& bound.negated == call.negated
    &&& bound.stray == (call.stray || field_parameter(call) is None)
    &&& args_of(bound) == if said {
        args_of(call)
    } else {
        args_of(call).insert(0, (name, field))
    }
}

/// The call as it is, or with the field of `=~`.
pub open spec fn bound_as(query: Text, call: Call, field: Option<Arg>, bound: Call) -> bool {
    match field {
        Some(f) => binds_field(query, call, f, bound),
        None => bound == call,
    }
}

/// The call that `field := f()` is where `f` is a stage: "the assignment is rewritten
/// to specify the as= argument" (syntax-fields).
pub open spec fn with_output(call: Call, field: Arg, bound: Call) -> bool {
    &&& bound.name == call.name
    &&& bound.known == call.known
    &&& bound.at == call.at
    &&& bound.negated == call.negated
    &&& bound.stray == (call.stray || !takes_as(call) || call.name@ == "array:reduceColumn"@)
    &&& args_of(bound) == args_of(call).push(("as"@, field))
}

// ---- Filter functions and values as stages
/// Whether a call of a filter, negated or not, holds of a row.
pub open spec fn says_call(call: Call, negated: bool, depth: nat) -> Test {
    |q: Asked| meaning::filtered(q, call.name@, args_of(call), call.stray, negated, call.at, depth)
}

/// What a call gives as a value.
pub open spec fn value_of_call(call: Call, depth: nat) -> Says {
    |q: Asked| call_value(q, call, depth)
}

/// A function that is a filter: the events it holds of, with the fields of its named
/// groups. A negated one adds none.
pub open spec fn test_means(
    query: Text,
    before: Layout,
    call: Call,
    negated: bool,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    let filtered = passing(query, before, says_call(call, negated, depth));
    if negated {
        stage == filtered
    } else {
        let of = call_captures(query, call, depth);
        if forall|i: int| 0 <= i < of.len() ==> writable(before, (#[trigger] of[i]).0) {
            stage == captured(filtered, query, before, of)
        } else {
            stage == all_box(call.name@)
        }
    }
}

/// The column a function writes as a stage: its `as`, or its default, or else the
/// field it reads.
pub open spec fn output_column(call: Call) -> Option<Text> {
    let args = args_of(call);
    let output = match argument(args, "as"@) {
        Some(arg) => match spelled(arg) {
            Some(n) => if n.len() > 0 {
                Some(n)
            } else {
                None
            },
            None => None,
        },
        None => default_output(call),
    };
    let input = if call.name@ == "replace"@ {
        match argument(args, "field"@) {
            Some(arg) => spelled(arg),
            None => Some("@rawstring"@),
        }
    } else {
        match input_parameter(call) {
            Some(p) => match argument(args, p) {
                Some(arg) => spelled(arg),
                None => None,
            },
            None => None,
        }
    };
    match output {
        Some(n) => Some(unticked(n)),
        None => match input {
            Some(n) => Some(unticked(n)),
            None => None,
        },
    }
}

/// A function that gives a value, as a stage: the assignment of its value to the column
/// it writes (`rows::assign`).
pub open spec fn value_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    output_column(call) matches Some(column) && writable(before, column) && stage == each_by(
        assigns(column, value_of_call(call, depth)),
    )
}

// ---- createEvents(), dropEvent()
/// `createEvents()`: it "discards all incoming events and outputs the generated ones"
/// (`rows::create_events`). `rawstring` may stand without its name.
pub open spec fn create_events_means(call: Call, stage: Stage) -> bool {
    let items = items_given(args_of(call), "rawstring"@);
    &&& forall|i: int| 0 <= i < items.len() ==> spelled(#[trigger] items[i]) is Some
    &&& stage == (|g: Ground, before: Events, after: Events|
        rows::create_events(
            rows_asked(g),
            before,
            Seq::new(items.len(), |i: int| spelled(items[i])->0),
            after,
        ))
}

/// `dropEvent()` as a stage (`rows::drop_event`).
pub open spec fn drop_event_stage() -> Stage {
    |g: Ground, before: Events, after: Events| rows::drop_event(rows_asked(g), before, after)
}

// ---- eval, assignments and a call as a whole
/// Whether a call is one of the functions of rows that write fields.
pub open spec fn field_function(name: Text) -> bool {
    name == "lowercase"@ || name == "parseFixedWidth"@ || name == "bitfield:extractFlags"@ || name
        == "bitfield:extractFlagsAsArray"@ || name == "beta:param"@ || name == "beta:repeating"@
}

/// Which family a call is of.
pub ghost enum Kinds {
    /// A function that gives rows for groups of events, such as `count()` or `groupBy()`.
    Aggregate,
    /// `parseCsv()`, `kvParse()` or `parseJson()`, which make fields from a text.
    Parse,
    /// A function that reads events in their order, such as `neighbor()` or `session()`.
    Sequence,
    /// `head()`, `tail()`, `sort()` or `table()`.
    Sort,
    /// `rename()`.
    Rename,
    /// `drop()`.
    Drop,
    /// `select()`.
    Select,
    /// `default()`.
    Default,
    /// `array:filter()`, `array:eval()`, `array:append()`, `array:sort()`,
    /// `array:reduceColumn()`, `array:reduceAll()`, `split()`, or `splitString()` with no `index`.
    Array,
    /// `correlate()`.
    Correlate,
    /// `createEvents()`.
    CreateEvents,
    /// `dropEvent()`.
    DropEvent,
    /// `eval()`.
    Eval,
    /// A join or a lookup, such as `join()`, `match()`, `defineTable()` or `readFile()`.
    Join,
    /// Any other name: a function that writes fields, tests an event or gives a value.
    Other,
}

/// The family of a function by its name. `splitString()` with an `index` gives a
/// value.
pub open spec fn family(name: Text, indexed: bool) -> Kinds {
    if name == "count"@ || name == "sum"@ || name == "avg"@ || name == "min"@ || name == "max"@
        || name == "range"@ || name == "stdDev"@ || name == "percentile"@ || name == "collect"@
        || name == "selectLast"@ || name == "selectFromMax"@ || name == "selectFromMin"@ || name
        == "stats"@ || name == "percentage"@ || name == "array:union"@ || name == "groupBy"@ || name
        == "top"@ || name == "sankey"@ || name == "bucket"@ || name == "timeChart"@ || name
        == "array:intersection"@ || name == "appendAggregation"@ {
        Kinds::Aggregate
    } else if name == "parseCsv"@ || name == "kvParse"@ || name == "parseJson"@ {
        Kinds::Parse
    } else if name == "accumulate"@ || name == "neighbor"@ || name == "partition"@ || name
        == "session"@ || name == "slidingTimeWindow"@ || name == "slidingWindow"@ {
        Kinds::Sequence
    } else if name == "head"@ || name == "tail"@ || name == "sort"@ || name == "table"@ {
        Kinds::Sort
    } else if name == "rename"@ {
        Kinds::Rename
    } else if name == "drop"@ {
        Kinds::Drop
    } else if name == "select"@ {
        Kinds::Select
    } else if name == "default"@ {
        Kinds::Default
    } else if name == "split"@ || (name == "splitString"@ && !indexed) || name == "array:filter"@
        || name == "array:eval"@ || name == "array:append"@ || name == "array:sort"@ || name
        == "array:reduceColumn"@ || name == "array:reduceAll"@ {
        Kinds::Array
    } else if name == "correlate"@ {
        Kinds::Correlate
    } else if name == "createEvents"@ {
        Kinds::CreateEvents
    } else if name == "dropEvent"@ {
        Kinds::DropEvent
    } else if name == "eval"@ {
        Kinds::Eval
    } else if name == "join"@ || name == "selfJoin"@ || name == "selfJoinFilter"@ || name
        == "match"@ || name == "matchAsArray"@ || name == "defineTable"@ || name == "readFile"@ {
        Kinds::Join
    } else {
        Kinds::Other
    }
}

/// A call as a stage, at most `fuel` assignments of a function inside each other. A
/// box may stand for any call: a function the catalogue lacks, one that would write a
/// part of an array, and one that is not lowered.
pub open spec fn run_says(
    fuel: nat,
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 4nat, fuel, 3nat,
{
    ||| is_box(stage)
    ||| match family(call.name@, argument(args_of(call), "index"@) is Some) {
        Kinds::Aggregate => aggregate_means(query, before, call, depth, stage, after),
        Kinds::Parse => parse_means(query, before, call, depth, stage, after),
        Kinds::Sequence => sequence_means(query, before, call, depth, stage, after),
        Kinds::Sort => sort_means(query, before, call, depth, stage, after),
        Kinds::Rename => rename_stage(call) == Some(stage),
        Kinds::Drop => drop_stage(call) == Some(stage),
        Kinds::Select => select_stage(call) == Some(stage),
        Kinds::Default => default_stage(call) == Some(stage),
        Kinds::Array => array_means(query, before, call, depth, stage, after),
        Kinds::Correlate => correlate_means(query, before, call, depth, stage, after),
        Kinds::CreateEvents => create_events_means(call, stage),
        Kinds::DropEvent => args_of(call).len() == 0 && !call.stray && stage == drop_event_stage(),
        Kinds::Eval => eval_says(fuel, query, before, call, depth, stage, after),
        Kinds::Join => join_means(query, before, call, depth, stage, after),
        Kinds::Other => {
            ||| field_function(call.name@) && field_means(query, before, call, depth, stage, after)
            ||| test_means(query, before, call, false, depth, stage, after)
            ||| value_means(query, before, call, depth, stage, after)
        },
    }
}

/// What an argument that is an expression holds: in `eval()` "identifiers always denote
/// field values" (functions-eval).
pub open spec fn value_of_arg(arg: Arg, depth: nat) -> Says {
    |q: Asked| meaning::expr_arg(q, arg, depth)
}

/// What one argument of `eval()` does: an assignment, or `name = value`.
pub open spec fn evaluated(
    fuel: nat,
    query: Text,
    before: Layout,
    name: Text,
    arg: Arg,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 4nat, fuel, 2nat,
{
    match arg.is {
        Given::Assign(a) => assign_says(fuel, query, before, a, depth, stage, after),
        _ => {
            ||| writable(before, unticked(name)) && stage == each_by(
                assigns(unticked(name), value_of_arg(arg, depth)),
            )
            ||| is_box(stage)
        },
    }
}

/// A name for a chain of assignments and the columns around one argument, by which
/// the proofs find them.
pub open spec fn chained(less: nat, between: Layout, next: Layout) -> bool {
    true
}

/// What argument `k` of `eval()` may do, in a chain of fewer than `fuel` assignments.
pub open spec fn argument_says(
    fuel: nat,
    query: Text,
    call: Call,
    depth: nat,
    k: int,
    stage: Stage,
) -> bool
    decreases room(depth), 4nat, fuel, 1nat,
{
    exists|less: nat, between: Layout, next: Layout| #[trigger]
        chained(less, between, next) && less < fuel && evaluated(
            less,
            query,
            between,
            args_of(call)[k].0,
            args_of(call)[k].1,
            depth,
            stage,
            next,
        )
}

/// `eval()`: "the order of evaluation of arguments is left to right" (`rows::eval`).
pub open spec fn eval_says(
    fuel: nat,
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 4nat, fuel, 2nat,
{
    exists|said: Seq<Stage>|
        {
            &&& said.len() == args_of(call).len()
            &&& said.len() > 0
            &&& stage == composed(said)
            &&& forall|i: int|
                0 <= i < said.len() ==> argument_says(
                    fuel,
                    query,
                    call,
                    depth,
                    i,
                    #[trigger] said[i],
                )
        }
}

/// `field := value`. A function that is a stage writes the column itself.
pub open spec fn assign_says(
    fuel: nat,
    query: Text,
    before: Layout,
    a: Assignment,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 4nat, fuel, 1nat,
{
    ||| assign_stage(a, depth) == Some(stage)
    ||| a.value.is matches Kind::Call(c) && fuel > 0 && exists|bound: Call| #[trigger]
        with_output(c, *a.field, bound) && run_says(
            (fuel - 1) as nat,
            query,
            before,
            bound,
            depth,
            stage,
            after,
        )
    ||| is_box(stage)
}

/// A fuel that is tried for a call or an assignment. It is true: it is the trigger of
/// the two `exists` below, a function that is not in the decreasing group, so that a
/// proof can pick the fuel it knows (Verus triggers a quantifier on a call of the group
/// only at the group's own fuel, which no proof can name).
pub open spec fn fuel_tried(fuel: nat, query: Text, depth: nat) -> bool {
    true
}

/// A call as a stage.
pub open spec fn run_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 5nat, 0nat, 0nat,
{
    exists|fuel: nat| #[trigger]
        fuel_tried(fuel, query, depth) && run_says(fuel, query, before, call, depth, stage, after)
}

/// `field := value` as a stage.
pub open spec fn assign_means(
    query: Text,
    before: Layout,
    a: Assignment,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 5nat, 0nat, 0nat,
{
    exists|fuel: nat| #[trigger]
        fuel_tried(fuel, query, depth) && assign_says(fuel, query, before, a, depth, stage, after)
}

/// `f()`, or `field =~ f()`, as a stage.
pub open spec fn call_means(
    query: Text,
    before: Layout,
    call: Call,
    field: Option<Arg>,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 6nat, 0nat, 0nat,
{
    exists|bound: Call| #[trigger]
        bound_as(query, call, field, bound) && run_means(query, before, bound, depth, stage, after)
}

/// Whether a negated call of a function is one of the joins.
pub open spec fn negates_join(name: Text) -> bool {
    name == "match"@ || name == "matchAsArray"@ || name == "selfJoinFilter"@ || name == "join"@
}

/// `!f()`, or `field =~ !f()`, as a stage.
pub open spec fn negated_means(
    query: Text,
    before: Layout,
    call: Call,
    field: Option<Arg>,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 6nat, 0nat, 0nat,
{
    exists|bound: Call| #[trigger]
        bound_as(query, call, field, bound) && {
            ||| negates_join(bound.name@) && join_not_means(
                query,
                before,
                bound,
                depth,
                stage,
                after,
            )
            ||| test_means(query, before, bound, true, depth, stage, after)
            ||| is_box(stage)
        }
}

/// `field =~ f()` and `field =~ !f()`.
pub open spec fn shorthand_means(
    query: Text,
    before: Layout,
    field: Arg,
    called: Called,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 7nat, 0nat, 0nat,
{
    match called {
        Called::Plain(call) => call_means(query, before, call, Some(field), depth, stage, after),
        Called::Not(_, call) => negated_means(
            query,
            before,
            call,
            Some(field),
            depth,
            stage,
            after,
        ),
        Called::Broken => stage == all_box("=~"@),
    }
}

} // verus!
