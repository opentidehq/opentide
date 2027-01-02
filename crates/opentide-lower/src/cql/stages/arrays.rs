//! What the stages of arrays mean: `split()`, `splitString()` without an `index`,
//! `array:filter()`, `array:eval()`, `array:append()`, `array:sort()`,
//! `array:reduceAll()` and `array:reduceColumn()`.
//!
//! "An array is several fields named `a[0]`, `a[1]` and so on" (profile, "lists"), and
//! a stage reads its elements "up to the first gap" ([`rows::reads`]), however many
//! there are: no page has a limit. The array `a` and the field `a` are two fields, so
//! writing the one leaves the other: `splitString(by="\n", as=@rawstring) |
//! split(@rawstring)` (functions-splitstring) splits a field into the array of its own
//! name.
//!
//! Written from LogScale's pages (`library.humio.com/crowdstrike-query-language/`, by
//! their names), without reading the lowering.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Stage as Written;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Asks, Call, Called, Filter, Given, Kind, Step};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, leaves, listed, one, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::flow::{Stage, each_by};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::split_string_parts;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{
    self, DEPTH, ELEMENTS, Layout, args_of, argument, bound, is_filter, list_column,
    passes_condition, room, step_holds, unsaid_value,
};
#[cfg(verus_keep_ghost)]
use super::named::{on_named, query_name};
#[cfg(verus_keep_ghost)]
use super::parsed::{but_for_array, each_zero_or_one, row_asked};
#[cfg(verus_keep_ghost)]
use super::read::calls::{Kinds, aggregate_means, family, stats_means, then, with_output};
#[cfg(verus_keep_ghost)]
use super::read::columns::{name_in, of_parameters, once_each, rows_asked, spelled, switch};
#[cfg(verus_keep_ghost)]
use super::{Event, Events, nth, rows, there};

verus! {

// ---- Names of arrays
/// The array an argument names in "Array Syntax": `a[]` (functions-array-filter: "A
/// string in the format of a valid array followed by []"), without the backticks that
/// may quote its name.
pub open spec fn array_in(arg: Arg) -> Option<Text> {
    match spelled(arg) {
        Some(s) => if s.len() > 2 && s[s.len() - 2] == '[' && s.last() == ']' {
            Some(meaning::unticked(s.take(s.len() - 2)))
        } else {
            None
        },
        None => None,
    }
}

/// The array a parameter names, or else the array of another.
pub open spec fn array_or(args: Seq<(Text, Arg)>, parameter: Text, left_out: Text) -> Option<Text> {
    match argument(args, parameter) {
        None => Some(left_out),
        Some(arg) => array_in(arg),
    }
}

/// The name an element has in a function, `var`: "input array name" unless told.
pub open spec fn var_or(args: Seq<(Text, Arg)>, left_out: Text) -> Option<Text> {
    match argument(args, "var"@) {
        None => Some(left_out),
        Some(arg) => match name_in(arg) {
            Some(n) => if n.len() > 0 {
                Some(n)
            } else {
                None
            },
            None => None,
        },
    }
}

// ---- split()
/// The array `split([field], [strip])` splits: `field`, which may stand without its
/// name, is `_events` unless told (functions-split). `strip=true` and the empty name
/// (`split(field="")`, which names `[0].exampleField` `exampleField`) are boxes.
pub open spec fn split_args(call: Call) -> Option<Text> {
    let args = args_of(call);
    let field = match argument(args, "field"@) {
        None => Some("_events"@),
        Some(arg) => name_in(arg),
    };
    match (field, switch(args, "strip"@, false)) {
        (Some(field), Some(false)) => if !call.stray && of_parameters(
            args,
            seq!["field"@, "strip"@],
        ) && once_each(args) && field.len() > 0 {
            Some(field)
        } else {
            None
        },
        _ => None,
    }
}

/// Some events in another order.
pub open spec fn reordered(of: Events, order: Seq<int>) -> Events {
    order.map_values(|i: int| of[i])
}

/// A stage that goes by no order: it may take the events in any, and gives what it
/// makes in any.
pub open spec fn in_any_order(stage: Stage) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|taken: Seq<int>, made: Events, given: Seq<int>|
            {
                &&& #[trigger] is_order(taken, before.len())
                &&& stage(g, reordered(before, taken), made)
                &&& #[trigger] is_order(given, made.len())
                &&& after == reordered(made, given)
            }
}

/// `split()`: "Split an event structure that includes an array into multiple distinct
/// events with each array element" ([`rows::split`]). Two things are not said:
///
/// - the order of the events it gives, as functions-split says none ([`in_any_order`]);
/// - a field that the query does not name ([`on_named`]): so a field inside an element
///   (`a[0].b`) or behind the array's first gap is not said to be in an event or not. A
///   query that names one inside an element is a box.
///
/// An array that a function made is one column, and its elements are values. Where the
/// event has a field inside an element past those (`a[2].b` beside `[x, y]`), no page says
/// whether that function left an element there, so the array may end at either
/// ([`listed_run`]).
pub open spec fn split_means(query: Text, before: Layout, call: Call, stage: Stage) -> bool {
    split_args(call) matches Some(array) && stage == on_named(
        in_any_order(
            if before.lists.contains(list_column(array)) {
                split_lists(array)
            } else {
                split_fields_of(query, before, array)
            },
        ),
        |name: Text| query_name(query, name),
    )
}

/// Whether an array that is a field for each element has, in an event, more elements
/// than a module reads.
pub open spec fn split_longer(x: Event, array: Text) -> bool {
    forall|i: nat| i <= ELEMENTS ==> #[trigger] rows::has_element(x, array, i)
}

/// The values of the fields that a row has of an array.
pub open spec fn array_fields(row: Record, array: Text) -> Value {
    Value::List(
        leaves(
            Value::Map(
                opentide_semantics::meaning::visible(row).filter(
                    |c: (Text, Value)|
                        c.0.len() > array.len() && c.0.take(array.len() as int) == array
                            && c.0[array.len() as int] == '[',
                ),
            ),
        ),
    )
}

/// What LogScale is given to split such an array: the values of the array's fields, and
/// what a `parseJson()` kept of the array of its JSON text, which may be longer than the
/// fields that it wrote.
pub open spec fn split_given(row: Record, array: Text) -> Seq<Value> {
    seq![array_fields(row, array), value_at(row, "$objects["@ + array + "]"@)]
}

/// What `split()` gives of such an event: no page has a limit, so the values are
/// LogScale's answer for [`split_given`]. There is one piece for each value of the answer,
/// in its order. Each piece is the event's ([`rows::piece`]) with the value in the array's
/// name. An answer of nothing gives no piece, and one of an empty list gives none or the
/// one of an event that stays.
pub open spec fn asked_run(q: meaning::Asked, array: Text, x: Event, run: Events) -> bool {
    let answer = one(crate::told::answer(q.env, "split"@, split_given(q.row, array)));
    let values = listed(answer);
    &&& if answer is Missing {
        run.len() == 0
    } else if values.len() == 0 {
        run.len() <= 1
    } else {
        run.len() == values.len()
    }
    &&& forall|k: int|
        0 <= k < run.len() ==> #[trigger] run[k] == asked_piece(
            x,
            array,
            k as nat,
            if k < values.len() {
                one(values[k])
            } else {
                Value::Missing
            },
        )
}

/// A piece with a value that LogScale says.
pub open spec fn asked_piece(x: Event, array: Text, k: nat, value: Value) -> Event {
    |name: Text|
        if name == array && there(value) {
            value
        } else {
            rows::piece(x, array, k)(name)
        }
}

/// `split()` of an array that is a field for each element: [`rows::split`] where no event
/// has more elements than are read. An event that has is LogScale's ([`asked_run`]), and
/// every other splits as the page says.
pub open spec fn split_fields_of(query: Text, cols: Layout, array: Text) -> Stage {
    |g: Ground, before: Events, after: Events|
        if exists|i: int| 0 <= i < before.len() && split_longer(#[trigger] before[i], array) {
            exists|runs: Seq<Events>|
                {
                    &&& #[trigger] runs.len() == before.len()
                    &&& forall|i: int|
                        0 <= i < before.len() ==> if split_longer(before[i], array) {
                            exists|q: meaning::Asked| #[trigger]
                                row_asked(g, query, cols, before[i], q) && asked_run(
                                    q,
                                    array,
                                    before[i],
                                    runs[i],
                                )
                        } else {
                            rows::split(rows_asked(g), seq![before[i]], array, #[trigger] runs[i])
                        }
                    &&& after == runs.flatten()
                }
        } else {
            rows::split(rows_asked(g), before, array, after)
        }
}

/// Whether the values of an array end at a place: `a[0]`, `a[1]` ... are there up to it.
pub open spec fn values_end(x: Event, array: Text, n: nat) -> bool {
    &&& forall|i: nat| i < n ==> there(x(#[trigger] nth(array, i)))
    &&& !there(x(nth(array, n)))
}

/// What `split()` of an array that a function made may give of one event: a piece for each
/// element, or for an array without one, nothing or the event.
pub open spec fn listed_run(array: Text, x: Event, run: Events) -> bool {
    ||| unnumbered(x, array)
    ||| exists|n: nat|
        {
            &&& #[trigger] values_end(x, array, n) || rows::ends_at(x, array, n)
            &&& if n > 0 {
                run == Seq::new(n, |k: int| rows::piece(x, array, k as nat))
            } else {
                run == Seq::<Event>::empty() || run == seq![x]
            }
        }
}

/// Whether an array has more elements than a number names (`index_of`): nothing is said
/// of what `split()` gives for one.
pub open spec fn unnumbered(x: Event, array: Text) -> bool {
    there(x(nth(array, i64::MAX as nat)))
}

/// Every event becomes such a run.
pub open spec fn split_lists(array: Text) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|runs: Seq<Events>|
            {
                &&& #[trigger] runs.len() == before.len()
                &&& forall|i: int|
                    0 <= i < before.len() ==> listed_run(array, before[i], #[trigger] runs[i])
                &&& after == runs.flatten()
            }
}

// ---- splitString()
/// The array `splitString([as], by, [field])` writes: `as`, `_splitstring` unless told
/// (functions-splitstring).
pub open spec fn split_string_args(call: Call) -> Option<Text> {
    let args = args_of(call);
    let to = match argument(args, "as"@) {
        None => Some("_splitstring"@),
        Some(arg) => name_in(arg),
    };
    match to {
        Some(to) => if !call.stray && of_parameters(args, seq!["as"@, "by"@, "field"@])
            && once_each(args) && argument(args, "index"@) is None && to.len() > 0 {
            Some(to)
        } else {
            None
        },
        None => None,
    }
}

/// Whether an event is another with parts written to an array from its start. Two things
/// are not said: whether the elements past the parts stay, and what a field named `a[]`
/// holds, as "Array Syntax" has that name for the array as a whole (syntax-array).
pub open spec fn parts_written(x: Event, y: Event, to: Text, parts: Seq<Value>) -> bool {
    exists|stays: bool|
        forall|name: Text|
            name != to + seq!['[', ']'] ==> #[trigger] y(name) == (#[trigger] rows::written(
                x,
                to,
                0,
                parts,
                stays,
            ))(name)
}

/// Whether an event is another but for the elements of an array and a field named `a[]`, as
/// [`parts_written`] says of it.
pub open spec fn but_for_the_array(x: Event, y: Event, array: Text) -> bool {
    forall|name: Text|
        name.len() > 0 && name != array + seq!['[', ']'] && !(exists|i: nat|
            name == #[trigger] nth(array, i)) ==> #[trigger] y(name) == x(name)
}

/// What `splitString()` makes of one event: "Splits a string using a regular expression
/// into an array of values" ([`split_string_parts`]), "part[0], part[1], and part[2]"
/// (functions-splitstring). No page says whether the elements past the parts that an
/// array of that name had stay, so either may. The field the array is named after is
/// another field, and stays. An event without the field writes no parts, and no page says
/// whether the elements that an array of that name had stay, so either may. Where the parts
/// are the vendor's (an empty part at an end, a match of nothing), so are the elements.
pub open spec fn split_string_gives(query: Text, cols: Layout, call: Call, to: Text) -> spec_fn(
    Ground,
    Event,
    Option<Event>,
) -> bool {
    |g: Ground, x: Event, y: Option<Event>|
        exists|q: meaning::Asked| #[trigger]
            row_asked(g, query, cols, x, q) && match split_string_parts(q, args_of(call)) {
                // No page speaks of more elements than an index reaches.
                Some(Value::List(items)) => y matches Some(e) && if items.len() <= i64::MAX {
                    parts_written(x, e, to, items)
                } else {
                    but_for_the_array(x, e, to)
                },
                Some(Value::Missing) => y matches Some(e) && parts_written(x, e, to, Seq::empty()),
                _ => y matches Some(e) && but_for_the_array(x, e, to),
            }
}

/// `splitString()` without an `index`, as a stage.
pub open spec fn split_string_means(query: Text, before: Layout, call: Call, stage: Stage) -> bool {
    split_string_args(call) matches Some(to) && stage == each_zero_or_one(
        split_string_gives(query, before, call, to),
    )
}

// ---- The function of array:filter() and array:eval()
/// Whether a filter has no regular expression, so that no named group of it adds a field
/// that a later stage of the function reads.
pub open spec fn capture_free(f: Filter, depth: nat) -> bool
    decreases room(depth),
{
    if depth >= DEPTH {
        false
    } else {
        match f.is {
            Asks::And(of) => forall|i: int|
                0 <= i < of@.len() ==> capture_free(#[trigger] of@[i], depth + 1),
            Asks::Or(of) => forall|i: int|
                0 <= i < of@.len() ==> capture_free(#[trigger] of@[i], depth + 1),
            Asks::Not(of) => capture_free(*of, depth + 1),
            Asks::Field(c) => !(c.value is Regex),
            Asks::Free(o) => !(o is Regex),
            Asks::Bool(_) => true,
            _ => false,
        }
    }
}

/// Whether a stage of a function is a test that writes no field: a filter without a
/// regular expression, or a function that is one of the filters said
/// ([`meaning::said`]) but `regex()`, whose named groups add fields.
pub open spec fn plain_test(step: Step) -> bool {
    match step.is {
        Written::Filter(f) => capture_free(f, 0),
        Written::Call(c) => is_filter(c.name@) && c.name@ != "regex"@,
        Written::Not(c) => is_filter(c.name@) && c.name@ != "regex"@,
        Written::Into(_, Called::Plain(c)) => is_filter(c.name@) && c.name@ != "regex"@,
        Written::Into(_, Called::Not(_, c)) => is_filter(c.name@) && c.name@ != "regex"@,
        _ => false,
    }
}

/// Whether a stage of a function is a test, of any kind.
pub open spec fn a_test(step: Step) -> bool {
    step.is is Filter || step.is is Call || step.is is Not || (step.is matches Written::Into(_, c)
        && !(c is Broken))
}

/// Whether a function of `array:filter()` is one read here as a condition on the
/// element: an expression, or a pipeline of tests ([`passes_condition`]) of which none
/// but the last writes a field.
pub open spec fn read_test(function: Arg) -> bool {
    match function.is {
        Given::Expr(x) => match x.is {
            Kind::Subquery(Some(p)) => p.steps@.len() > 0 && a_test(p.steps@.last()) && forall|
                i: int,
            |
                0 <= i < p.steps@.len() - 1 ==> plain_test(#[trigger] p.steps@[i]),
            Kind::Subquery(None) => false,
            _ => true,
        },
        _ => false,
    }
}

// ---- array:filter()
/// The array, `var`, the output array and the function of `array:filter(array,
/// [asArray], function, [var])`: `array` may stand without its name; "asArray ... The
/// output array. Defaults to the value passed to the array parameter"; "var ... input
/// array name" (functions-array-filter).
pub open spec fn filter_args(call: Call) -> Option<(Text, Text, Text, Arg)> {
    let args = args_of(call);
    let array = match argument(args, "array"@) {
        Some(arg) => array_in(arg),
        None => None,
    };
    match (array, argument(args, "function"@)) {
        (Some(array), Some(function)) => match (
            var_or(args, array),
            array_or(args, "asArray"@, array),
        ) {
            (Some(var), Some(to)) => if !call.stray && of_parameters(
                args,
                seq!["array"@, "asArray"@, "function"@, "var"@],
            ) && once_each(args) && read_test(function) {
                Some((array, var, to, function))
            } else {
                None
            },
            _ => None,
        },
        _ => None,
    }
}

/// Whether two events are the same but for a field named `a[]`, which "Array Syntax"
/// has as the name of the array as a whole (syntax-array), as [`parts_written`] says of it.
pub open spec fn but_for_the_name(x: Event, y: Event, array: Text) -> bool {
    forall|name: Text| name != array + seq!['[', ']'] ==> #[trigger] y(name) == x(name)
}

/// What `array:filter()` makes of one event: "Filters entries from the input array
/// using the function provided. The order is maintained in the output array"; the new
/// array "does not change the original array" (functions-array-filter). The function sees
/// the element by the name `var` ([`bound`]), as `array:exists()` does. No page says
/// whether elements past those written that the output array had stay, nor what a field
/// named as the output array holds behind it ([`but_for_the_name`]). An array held as
/// fields with more elements than are read is LogScale's ([`filtered_as_a_whole`]). The
/// page is also silent on how many elements an array may have, and only an array that is
/// one column can have more than a number names ([`unnumbered`]): of that one, and of such
/// an output whose rest stays, nothing is
/// said.
pub open spec fn filter_does(
    query: Text,
    cols: Layout,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    function: Arg,
    at: ByteSpan,
) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event|
        {
            ||| cols.lists.contains(list_column(array)) && unnumbered(x, array)
            ||| rows::stays(rows_asked(g), array, to) && cols.lists.contains(list_column(to))
                && unnumbered(x, to)
            ||| exists|q: meaning::Asked| #[trigger]
                row_asked(g, query, cols, x, q) && if longer_than_read(cols, x, array, array) || (
                rows::stays(rows_asked(g), array, to) && (longer_than_read(cols, x, to, to)
                    || behind_gap(cols, x, to))) {
                    filtered_as_a_whole(x, y, to, unsaid_value(q, "array:filter"@, at))
                } else {
                    exists|made: Event| #[trigger]
                        but_for_the_name(made, y, to) && rows::array_filter(
                            rows_asked(g),
                            x,
                            array,
                            var,
                            |e: Event| passes_condition(bound(q, var, e(var)), function, depth + 1),
                            to,
                            made,
                        )
                }
        }
}

/// [`as_a_whole`] of `array:filter()`, which says nothing of a field named `to[]` in either
/// case ([`but_for_the_array`]): element `k`, for each place that is read, is item `k` of
/// LogScale's answer, and every other field that is no element stays.
pub open spec fn filtered_as_a_whole(x: Event, y: Event, to: Text, answer: Value) -> bool {
    &&& but_for_the_array(x, y, to)
    &&& forall|k: nat|
        k < ELEMENTS ==> y(#[trigger] nth(to, k)) == one(get(answer, Value::Int(k as int)))
}

/// `array:filter()` as a stage.
pub open spec fn array_filter_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
) -> bool {
    filter_args(call) matches Some((array, var, to, function)) && stage == each_by(
        filter_does(query, before, depth, array, var, to, function, call.at),
    )
}

// ---- array:eval()
/// The tests and the assignment of a function of `array:eval()`: "Must write a value to a
/// field named the same as the output array"; "The function argument writes to the
/// output array only for entries that pass a filter" (functions-array-eval). A function of
/// another form, or whose tests write fields, is a box.
pub open spec fn eval_body(function: Arg, to: Text) -> Option<
    (Seq<Step>, opentide_cql::reading::Assignment),
> {
    match function.is {
        Given::Expr(x) => match x.is {
            Kind::Subquery(Some(p)) => {
                let steps = p.steps@;
                if steps.len() > 0 && (forall|i: int|
                    0 <= i < steps.len() - 1 ==> plain_test(#[trigger] steps[i])) {
                    match steps.last().is {
                        Written::Assign(a) => if name_in(*a.field) == Some(to) {
                            Some((steps.drop_last(), a))
                        } else {
                            None
                        },
                        _ => None,
                    }
                } else {
                    None
                }
            },
            _ => None,
        },
        _ => None,
    }
}

/// The array, `var`, the output array and the function of `array:eval(array, [asArray],
/// function, [var])`: "asArray ... value passed to the array parameter"; "var ... input
/// array name" (functions-array-eval).
pub open spec fn eval_args(call: Call) -> Option<
    (Text, Text, Text, Seq<Step>, opentide_cql::reading::Assignment),
> {
    let args = args_of(call);
    let array = match argument(args, "array"@) {
        Some(arg) => array_in(arg),
        None => None,
    };
    match (array, argument(args, "function"@)) {
        (Some(array), Some(function)) => match (
            var_or(args, array),
            array_or(args, "asArray"@, array),
        ) {
            (Some(var), Some(to)) => match eval_body(function, to) {
                Some((tests, assignment)) => if !call.stray && of_parameters(
                    args,
                    seq!["array"@, "asArray"@, "function"@, "var"@],
                ) && once_each(args) {
                    Some((array, var, to, tests, assignment))
                } else {
                    None
                },
                None => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// What the function makes of one element, the element in `var` ([`rows::evaluated`]):
/// where its tests pass, the event with the value of its assignment, which "only results
/// in an assignment to f when expr yields a result" (functions-eval); else nothing.
pub open spec fn eval_element(
    q: meaning::Asked,
    depth: nat,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    assignment: opentide_cql::reading::Assignment,
) -> spec_fn(Event) -> Option<Event> {
    |e: Event|
        {
            let at = bound(q, var, e(var));
            if forall|i: int|
                0 <= i < tests.len() ==> step_holds(at, #[trigger] tests[i], depth + 1) {
                Some(rows::assigned(e, to, meaning::value(at, *assignment.value, depth + 1)))
            } else {
                None
            }
        }
}

/// What `array:eval()` makes of one event: "Evaluates the function argument on all values
/// in the array" and, without `asArray`, "overwriting the input array"; "The output array is
/// always compacted"
/// (functions-array-eval). The page is silent on a field named as the output array
/// ([`but_for_the_name`]). An array held as fields with more elements than are read is
/// LogScale's ([`filtered_as_a_whole`]). The page is also silent on how many elements an
/// array may have, and only an array that is one column can have more than a number names
/// ([`unnumbered`]): of that one nothing is said.
pub open spec fn eval_does(
    query: Text,
    cols: Layout,
    depth: nat,
    array: Text,
    var: Text,
    to: Text,
    tests: Seq<Step>,
    assignment: opentide_cql::reading::Assignment,
    at: ByteSpan,
) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event|
        {
            ||| cols.lists.contains(list_column(array)) && unnumbered(x, array)
            ||| rows::stays(rows_asked(g), array, to) && cols.lists.contains(list_column(to))
                && unnumbered(x, to)
            ||| exists|q: meaning::Asked| #[trigger]
                row_asked(g, query, cols, x, q) && if longer_than_read(cols, x, array, array) || (
                rows::stays(rows_asked(g), array, to) && (longer_than_read(cols, x, to, to)
                    || behind_gap(cols, x, to))) {
                    filtered_as_a_whole(x, y, to, unsaid_value(q, "array:eval"@, at))
                } else {
                    exists|made: Event| #[trigger]
                        but_for_the_name(made, y, to) && rows::array_eval(
                            rows_asked(g),
                            x,
                            array,
                            var,
                            eval_element(q, depth, var, to, tests, assignment),
                            to,
                            made,
                        )
                }
        }
}

/// `array:eval()` as a stage.
pub open spec fn array_eval_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
) -> bool {
    eval_args(call) matches Some((array, var, to, tests, assignment)) && stage == each_by(
        eval_does(query, before, depth, array, var, to, tests, assignment, call.at),
    )
}

// ---- array:append()
/// The array and the expressions of `array:append(array, values)`: "Name of the array to
/// append values to. Must follow valid Array Syntax"; "The list of expressions to be
/// appended" (functions-array-append).
pub open spec fn append_args(call: Call) -> Option<(Text, Seq<Arg>)> {
    let args = args_of(call);
    match (argument(args, "array"@), argument(args, "values"@)) {
        (Some(array), Some(values)) => match array_in(array) {
            Some(array) => if !call.stray && of_parameters(args, seq!["array"@, "values"@])
                && once_each(args) {
                Some((array, meaning::items_of(values)))
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

/// Whether an array that is held as fields has more elements than a module reads: no
/// page has a limit, so what the function makes of it is LogScale's. An array that is
/// one column is read whole.
pub open spec fn longer_than_read(cols: Layout, x: Event, array: Text, to: Text) -> bool {
    &&& !cols.lists.contains(list_column(array))
    &&& !cols.lists.contains(list_column(to))
    &&& forall|i: nat| i <= ELEMENTS ==> there(x(#[trigger] nth(array, i)))
}

/// Whether an array that is held as fields has, in an event, a field of its own that is
/// not one of the values from its start: one behind a missing element, past those read or
/// inside an element. A list holds none of them, so where the old elements of an array
/// written to stay, what the function makes of it is LogScale's too.
pub open spec fn behind_gap(cols: Layout, x: Event, array: Text) -> bool {
    &&& !cols.lists.contains(list_column(array))
    &&& exists|name: Text|
        {
            &&& there(#[trigger] x(name))
            &&& name.len() > array.len() && name.take(array.len() as int) == array
                && name[array.len() as int] == '['
            &&& !exists|k: nat|
                name == #[trigger] nth(array, k) && forall|j: nat|
                    j <= k ==> there(x(#[trigger] nth(array, j)))
        }
}

/// What is said of such an event: element `k` of the array written, for each place that
/// is read, is item `k` of LogScale's answer, and every field that is no element of that
/// array stays. Nothing is said of the elements further on.
pub open spec fn as_a_whole(x: Event, y: Event, to: Text, answer: Value) -> bool {
    &&& but_for_array(x, y, to)
    &&& forall|k: nat|
        k < ELEMENTS ==> y(#[trigger] nth(to, k)) == one(get(answer, Value::Int(k as int)))
}

/// Whether an array that is one column has, with `more` values behind it, more elements
/// than a number names ([`unnumbered`]).
pub open spec fn full_with(cols: Layout, x: Event, array: Text, more: nat) -> bool {
    &&& cols.lists.contains(list_column(array))
    &&& there(x(nth(array, (i64::MAX - more) as nat)))
}

/// What `array:append()` makes of one event ([`rows::array_append`]): each expression
/// read of the event as it was. Nothing is said of an array that is full of them
/// ([`full_with`]).
pub open spec fn append_does(
    query: Text,
    cols: Layout,
    depth: nat,
    array: Text,
    values: Seq<Arg>,
    at: ByteSpan,
) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event|
        {
            ||| full_with(cols, x, array, values.len())
            ||| exists|q: meaning::Asked| #[trigger]
                row_asked(g, query, cols, x, q) && if longer_than_read(cols, x, array, array) {
                    as_a_whole(x, y, array, unsaid_value(q, "array:append"@, at))
                } else {
                    rows::array_append(
                        rows_asked(g),
                        x,
                        array,
                        values.map_values(|v: Arg| |e: Event| meaning::arg_value(q, v, depth)),
                        y,
                    )
                }
        }
}

/// `array:append()` as a stage.
pub open spec fn array_append_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
) -> bool {
    append_args(call) matches Some((array, values)) && stage == each_by(
        append_does(query, before, depth, array, values, call.at),
    )
}

// ---- array:sort()
/// The array, whether it sorts numbers, whether it goes down, and the output array of
/// `array:sort(array, [asArray], [order], [type])`: `order` is `asc` unless told, "The short
/// variants asc and desc can also be used"; `type` is `string` (functions-array-sort).
pub open spec fn sort_args(call: Call) -> Option<(Text, bool, bool, Text)> {
    let args = args_of(call);
    let array = match argument(args, "array"@) {
        Some(arg) => array_in(arg),
        None => None,
    };
    let down = match argument(args, "order"@) {
        None => Some(false),
        Some(arg) => if spelled(arg) == Some("ascending"@) || spelled(arg) == Some("asc"@) {
            Some(false)
        } else if spelled(arg) == Some("descending"@) || spelled(arg) == Some("desc"@) {
            Some(true)
        } else {
            None
        },
    };
    let number = match argument(args, "type"@) {
        None => Some(false),
        Some(arg) => if spelled(arg) == Some("string"@) {
            Some(false)
        } else if spelled(arg) == Some("number"@) {
            Some(true)
        } else {
            None
        },
    };
    match (array, down, number) {
        (Some(array), Some(down), Some(number)) => match array_or(args, "asArray"@, array) {
            Some(to) => if !call.stray && of_parameters(
                args,
                seq!["array"@, "asArray"@, "order"@, "type"@],
            ) && once_each(args) {
                Some((array, number, down, to))
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

/// `array:sort()`: "sorts the elements of an array of values using the given sorting data
/// type and order"; "if the target array has more entries than the source array, the
/// array:sort() does not remove additional entries" ([`rows::array_sort`]).
pub open spec fn array_sort_means(query: Text, before: Layout, call: Call, stage: Stage) -> bool {
    sort_args(call) matches Some((array, number, down, to)) && stage == each_by(
        sort_does(query, before, array, number, down, to, call.at),
    )
}

/// What `array:sort()` makes of one event.
pub open spec fn sort_does(
    query: Text,
    cols: Layout,
    array: Text,
    number: bool,
    down: bool,
    to: Text,
    at: ByteSpan,
) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event|
        {
            // Of an array with more elements than a number names nothing is said.
            ||| cols.lists.contains(list_column(array)) && unnumbered(x, array)
            ||| cols.lists.contains(list_column(to)) && unnumbered(
                x,
                to,
            )
            // Into another array that is fields, from one column, the old elements are
            // lost.
            ||| if longer_than_read(cols, x, array, to) || to != array && cols.lists.contains(
                list_column(array),
            ) && (longer_than_read(cols, x, to, to) || behind_gap(cols, x, to)) {
                exists|q: meaning::Asked| #[trigger]
                    row_asked(g, query, cols, x, q) && as_a_whole(
                        x,
                        y,
                        to,
                        unsaid_value(q, "array:sort"@, at),
                    )
            } else {
                rows::array_sort(rows_asked(g), x, array, number, down, to, y)
            }
        }
}

// ---- array:reduceAll() and array:reduceColumn()
/// The aggregate of a function of `array:reduceAll()` and `array:reduceColumn()`, read with
/// the columns between: "Aggregate function to use (for example, max()). If several
/// aggregators are listed for the function parameter, then their outputs are combined
/// using the rules described for stats()" (functions-array-reducecolumn), or one
/// assignment of an aggregate, as `{time := max(x)}`.
pub open spec fn reduced_by(
    query: Text,
    between: Layout,
    function: Arg,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    match function.is {
        Given::Expr(x) => match x.is {
            Kind::Call(c) => family(c.name@, false) is Aggregate && aggregate_means(
                query,
                between,
                c,
                depth,
                stage,
                after,
            ),
            Kind::Array(of) => stats_means(query, between, of@, depth, stage, after),
            Kind::Subquery(Some(p)) => p.steps@.len() == 1 && match p.steps@[0].is {
                Written::Call(c) => family(c.name@, false) is Aggregate && aggregate_means(
                    query,
                    between,
                    c,
                    depth,
                    stage,
                    after,
                ),
                Written::Stats(of) => stats_means(query, between, of@, depth, stage, after),
                Written::Assign(a) => a.value.is matches Kind::Call(c) && family(
                    c.name@,
                    false,
                ) is Aggregate && exists|bound: Call| #[trigger]
                    with_output(c, *a.field, bound) && aggregate_means(
                        query,
                        between,
                        bound,
                        depth,
                        stage,
                        after,
                    ),
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// The array, `var` and the function of `array:reduceAll(array, function, var)` and
/// `array:reduceColumn(array, [as], function, var)`, with the output array of the second
/// (`_reduceColumn` unless told). `var` is required; reduceColumn's array is "The prefix of
/// the array", with or without `[]`.
pub open spec fn reduce_args(call: Call) -> Option<(Text, Text, Arg, Text)> {
    let args = args_of(call);
    let column = call.name@ == "array:reduceColumn"@;
    let array = match argument(args, "array"@) {
        Some(arg) => if column && array_in(arg) is None {
            match name_in(arg) {
                Some(n) => if n.len() > 0 {
                    Some(n)
                } else {
                    None
                },
                None => None,
            }
        } else {
            array_in(arg)
        },
        None => None,
    };
    let to = match argument(args, "as"@) {
        None => Some("_reduceColumn"@),
        Some(arg) => if column {
            name_in(arg)
        } else {
            None
        },
    };
    let var = match argument(args, "var"@) {
        Some(arg) => name_in(arg),
        None => None,
    };
    match (array, var, argument(args, "function"@), to) {
        (Some(array), Some(var), Some(function), Some(to)) => if !call.stray && of_parameters(
            args,
            seq!["array"@, "as"@, "function"@, "var"@],
        ) && once_each(args) && var.len() > 0 && to.len() > 0 {
            Some((array, var, function, to))
        } else {
            None
        },
        _ => None,
    }
}

/// An event for each element of the arrays of the events, the element in `var`: the
/// function "is similar to: split(array) | function(array)", and "x would take the values
/// of {1, 4, 2, 3, 5, 2, 5, 2, 3}" (functions-array-reduceall). What else those events hold
/// no page says.
pub open spec fn elements_as_events(array: Text, var: Text) -> Stage {
    |g: Ground, before: Events, after: Events|
        exists|items: Seq<Seq<Value>>, made: Seq<Events>|
            #![trigger items.len(), made.flatten()]
            {
                &&& items.len() == before.len() && made.len() == before.len()
                &&& forall|i: int|
                    0 <= i < before.len() ==> rows::reads(before[i], array, #[trigger] items[i])
                &&& forall|i: int|
                    0 <= i < before.len() ==> (#[trigger] made[i]).len() == items[i].len()
                &&& forall|i: int, j: int|
                    0 <= i < before.len() && 0 <= j < items[i].len() ==> (#[trigger] made[i][j])(
                        var,
                    ) == items[i][j]
                &&& after == made.flatten()
            }
}

/// `array:reduceAll()`: "Computes a value from all events and array elements of the
/// specified array" (functions-array-reduceall).
pub open spec fn reduce_all_means(
    query: Text,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    &&& call.name@ == "array:reduceAll"@
    &&& reduce_args(call) matches Some((array, var, function, _))
    &&& exists|between: Layout, by: Stage| #[trigger]
        reduced_by(query, between, function, depth, by, after) && stage == then(
            elements_as_events(array, var),
            by,
        )
}

/// The one value an event of an aggregate holds, where it holds one in one field.
pub open spec fn only_value(e: Event) -> Option<Value> {
    if exists|name: Text|
        name.len() > 0 && there(#[trigger] e(name)) && forall|other: Text|
            other.len() > 0 && there(#[trigger] e(other)) ==> other == name {
        let name = choose|name: Text|
            name.len() > 0 && there(#[trigger] e(name)) && forall|other: Text|
                other.len() > 0 && there(#[trigger] e(other)) ==> other == name;
        Some(e(name))
    } else {
        None
    }
}

/// `array:reduceColumn()`: "Computes an aggregate value for each array element with the
/// same index" (functions-array-reducecolumn). Each place of the arrays is a column of
/// the elements there, one event for each that the events have, the element in `var`;
/// where the function gives each column one event of one value, the one event that comes
/// of it has those values in the array `as`, place by place. "If function is an
/// aggregator that produces more than one event ... This can lead to unreliable ordering"
/// and the rest is the vendor's.
pub open spec fn reduce_column_means(
    query: Text,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    &&& call.name@ == "array:reduceColumn"@
    &&& reduce_args(call) matches Some((array, var, function, to))
    &&& exists|between: Layout, by: Stage| #[trigger]
        reduced_by(query, between, function, depth, by, after) && stage == (|
            g: Ground,
            before: Events,
            out: Events,
        |
            exists|items: Seq<Seq<Value>>, width: nat, columns: Seq<Events>, results: Seq<Events>|
             #[trigger]
                columns_reduced(g, by, array, var, to, before, out, items, width, columns, results))
}

/// What [`reduce_column_means`] says of some events: `items` the elements of each,
/// `width` the longest array, `columns` the events of each place, `results` what the
/// function gives for each.
pub open spec fn columns_reduced(
    g: Ground,
    by: Stage,
    array: Text,
    var: Text,
    to: Text,
    before: Events,
    out: Events,
    items: Seq<Seq<Value>>,
    width: nat,
    columns: Seq<Events>,
    results: Seq<Events>,
) -> bool {
    &&& items.len() == before.len()
    &&& forall|i: int| 0 <= i < before.len() ==> rows::reads(before[i], array, #[trigger] items[i])
    &&& forall|i: int| 0 <= i < before.len() ==> (#[trigger] items[i]).len() <= width
    &&& (width > 0 ==> exists|i: int| 0 <= i < before.len() && (#[trigger] items[i]).len() == width)
    &&& columns.len() == width && results.len() == width
    &&& forall|k: int|
        0 <= k < width ==> by(g, #[trigger] columns[k], results[k]) && column_at(
            items,
            k,
            var,
            columns[k],
        )
    &&& (width > 0 && forall|k: int|
        0 <= k < width ==> (#[trigger] results[k]).len() == 1 && only_value(results[k][0]) is Some)
        ==> out.len() == 1 && forall|name: Text|
        name.len() > 0 ==> #[trigger] out[0](name) == placed(results, width, to, name)
}

/// What the field of a name holds in the event of `array:reduceColumn()`: the value of
/// the column of its place in the array `to`, and nothing else.
pub open spec fn placed(results: Seq<Events>, width: nat, to: Text, name: Text) -> Value {
    if exists|k: nat| k < width && name == #[trigger] nth(to, k) {
        let k = choose|k: nat| k < width && name == #[trigger] nth(to, k);
        only_value(results[k as int][0])->0
    } else {
        Value::Missing
    }
}

/// The events of one place of the arrays: one for each event whose array reaches it, in
/// their order, the element in `var`.
pub open spec fn column_at(items: Seq<Seq<Value>>, k: int, var: Text, column: Events) -> bool {
    let reaching = items.filter(|of: Seq<Value>| k < of.len());
    &&& column.len() == reaching.len()
    &&& forall|j: int| 0 <= j < column.len() ==> (#[trigger] column[j])(var) == reaching[j][k]
}

// ---- The stages of arrays
/// `split()`, `splitString()` without an index, and the functions of arrays.
pub open spec fn array_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    let name = call.name@;
    if name == "split"@ {
        split_means(query, before, call, stage)
    } else if name == "splitString"@ {
        split_string_means(query, before, call, stage)
    } else if name == "array:filter"@ {
        array_filter_means(query, before, call, depth, stage)
    } else if name == "array:eval"@ {
        array_eval_means(query, before, call, depth, stage)
    } else if name == "array:append"@ {
        array_append_means(query, before, call, depth, stage)
    } else if name == "array:sort"@ {
        array_sort_means(query, before, call, stage)
    } else if name == "array:reduceAll"@ {
        reduce_all_means(query, call, depth, stage, after)
    } else if name == "array:reduceColumn"@ {
        reduce_column_means(query, call, depth, stage, after)
    } else {
        false
    }
}

} // verus!
