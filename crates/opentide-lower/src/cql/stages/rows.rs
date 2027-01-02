//! What the stages that read an event at a time, or put events in order, mean.
//!
//! A stage that changes one event at a time gives the new event, or says which new
//! events it may give; [`each`] runs such a relation over all events. They keep
//! their order: "events are processed in order from the event stream", "each event
//! ... is processed individually by each query fragment" (query-operation-pipeline).
//! The other stages relate the events before them to those after. An array is named
//! without its `[]`. What a text parses into is given to a stage.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::cql::seen::parameter_said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{digits_value, fold, joined, leading, unsigned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_lower;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Text, Value, key, keys, then, turned, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

// ----- words -----
/// A relation between an event and what a stage makes of it, over all events.
pub open spec fn each(before: Events, does: spec_fn(Event, Event) -> bool, after: Events) -> bool {
    &&& after.len() == before.len()
    &&& forall|i: int| 0 <= i < before.len() ==> does(before[i], #[trigger] after[i])
}

/// Fields set one after another; a value that is `Missing` sets nothing.
pub open spec fn assign_all(e: Event, to: Seq<(Text, Value)>) -> Event
    decreases to.len(),
{
    if to.len() == 0 {
        e
    } else {
        let (field, v) = to.last();
        assigned(assign_all(e, to.drop_last()), field, v)
    }
}

/// An event with a value assigned: "if f already existed as a field on the event
/// and expr did not yield any result, then f is unchanged" (functions-eval).
pub open spec fn assigned(e: Event, field: Text, v: Value) -> Event {
    if there(v) {
        set(e, field, v)
    } else {
        e
    }
}

/// The smaller of two counts.
pub open spec fn fewer(a: nat, b: nat) -> nat {
    if a < b {
        a
    } else {
        b
    }
}

/// The first `limit` events of an arrangement in which no event comes after one
/// that it has to precede. Events that neither has to, stand as the engine picks.
pub open spec fn first_of(
    before: Events,
    not_after: spec_fn(Event, Event) -> bool,
    limit: nat,
    after: Events,
) -> bool {
    exists|order: Seq<int>|
        #![trigger is_order(order, before.len())]
        {
            &&& is_order(order, before.len())
            &&& forall|i: int, j: int|
                0 <= i < j < order.len() ==> not_after(
                    before[#[trigger] order[i]],
                    before[#[trigger] order[j]],
                )
            &&& after =~= Seq::new(fewer(limit, before.len()), |i: int| before[order[i]])
        }
}

// ----- one event at a time -----
/// A filter as a stage: the events that it holds for, as they are and in their
/// order, "as the events proceed through the pipeline, the events may be changed,
/// filtered, or modified" (query-operation-pipeline).
pub open spec fn filter(
    q: Asked,
    before: Events,
    holds: spec_fn(Event) -> bool,
    after: Events,
) -> bool {
    after == before.filter(holds)
}

/// `field := expression`, and the `as=` of a function used as a stage: "eval(f=expr)
/// only results in an assignment to f when expr yields a result" (functions-eval),
/// "the assignment is rewritten to specify the as= argument" (syntax-fields).
pub open spec fn assign(q: Asked, e: Event, field: Text, v: Value) -> Event {
    assigned(e, field, v)
}

/// "eval() accepts multiple expressions"; "the order of evaluation of arguments is
/// left to right" (functions-eval): each reads what those before it wrote.
pub open spec fn eval(q: Asked, e: Event, to: Seq<(Text, spec_fn(Event) -> Value)>) -> Event
    decreases to.len(),
{
    if to.len() == 0 {
        e
    } else {
        let so_far = eval(q, e, to.drop_last());
        assign(q, so_far, to.last().0, (to.last().1)(so_far))
    }
}

/// "If the field already exists on an event the field keeps its existing value",
/// and `replaceEmpty`: "if the field's value is the empty string, override the value
/// with the default" (functions-default).
pub open spec fn default_value(
    q: Asked,
    e: Event,
    fields: Seq<Text>,
    value: Value,
    replace_empty: bool,
) -> Event {
    |name: Text|
        if fields.contains(name) && (!there(e(name)) || (replace_empty && e(name) == Value::Str(
            Seq::empty(),
        ))) {
            value
        } else {
            e(name)
        }
}

/// "When a field is renamed to a field that already exists, the existing field and
/// its content is overwritten"; "old fields are removed" (functions-rename). A field
/// that the event lacks changes nothing.
pub open spec fn rename(q: Asked, e: Event, from: Text, to: Text) -> Event {
    if there(e(from)) && from != to {
        set(set(e, to, e(from)), from, Value::Missing)
    } else {
        e
    }
}

/// Whether no name stands twice in the pairs of a `rename`.
pub open spec fn apart(pairs: Seq<(Text, Text)>) -> bool {
    forall|i: int, j: int|
        #![trigger pairs[i], pairs[j]]
        0 <= i < pairs.len() && 0 <= j < pairs.len() && i != j ==> pairs[i].0 != pairs[j].0
            && pairs[i].0 != pairs[j].1 && pairs[i].1 != pairs[j].1
}

/// `rename` of several pairs. No page says what pairs that share a name do, so
/// of those only the fields that no pair names are said.
pub open spec fn renames(q: Asked, e: Event, pairs: Seq<(Text, Text)>, after: Event) -> bool {
    &&& forall|name: Text|
        (forall|i: int|
            0 <= i < pairs.len() ==> name != (#[trigger] pairs[i]).0 && name != pairs[i].1)
            ==> #[trigger] after(name) == e(name)
    &&& apart(pairs) ==> forall|i: int|
        0 <= i < pairs.len() ==> {
            let (from, to) = #[trigger] pairs[i];
            let moved = rename(q, e, from, to);
            after(from) == moved(from) && after(to) == moved(to)
        }
}

/// "Removes specified fields from each event" (functions-drop). `gone` says which:
/// the names given, or in mode glob those that [`glob_name`] matches.
pub open spec fn drop_fields(q: Asked, e: Event, gone: spec_fn(Text) -> bool) -> Event {
    |name: Text|
        if gone(name) {
            Value::Missing
        } else {
            e(name)
        }
}

/// `mode=glob`: "the * character matches characters up to the first occurrence of
/// the character that follows it in the pattern. The match is non-greedy and does
/// not backtrack" (functions-drop). A `*` that ends the pattern takes the rest.
pub open spec fn glob_name(pattern: Text, name: Text) -> bool
    decreases pattern.len(),
{
    if pattern.len() == 0 {
        name.len() == 0
    } else if pattern[0] != '*' {
        name.len() > 0 && name[0] == pattern[0] && glob_name(pattern.skip(1), name.skip(1))
    } else if pattern.len() == 1 {
        true
    } else if pattern[1] == '*' {
        glob_name(pattern.skip(1), name)
    } else {
        exists|at: int|
            {
                &&& 0 <= at < name.len()
                &&& #[trigger] name[at] == pattern[1]
                &&& forall|i: int| 0 <= i < at ==> #[trigger] name[i] != pattern[1]
                &&& glob_name(pattern.skip(1), name.skip(at))
            }
    }
}

/// "Specify a set of fields to select from each event" (functions-select).
pub open spec fn select(q: Asked, e: Event, fields: Seq<Text>) -> Event {
    |name: Text|
        if fields.contains(name) {
            e(name)
        } else {
            Value::Missing
        }
}

/// "Lower-cases the contents ... of a string field" (functions-lowercase), in place,
/// as it does unless told otherwise (`include=values`). `lower` is `lower()`.
pub open spec fn lowercase(
    q: Asked,
    e: Event,
    fields: Seq<Text>,
    lower: spec_fn(Value) -> Value,
) -> Event {
    |name: Text|
        if fields.contains(name) && there(e(name)) {
            lower(e(name))
        } else {
            e(name)
        }
}

/// "If used within normal searching, the dropEvent() function is simply an alias for false"
/// (functions-dropevent).
pub open spec fn drop_event(q: Asked, before: Events, after: Events) -> bool {
    after == Seq::<Event>::empty()
}

/// An event that `createEvents` makes: its `@rawstring`, "with no extracted
/// fields". The page's sample shows a `@timestamp` beside it and says not which: nothing
/// is said of the time that the vendor gives a created event, so `@timestamp` and
/// `@timestamp.nanos` are free here.
pub open spec fn created(e: Event, raw: Text) -> bool {
    &&& e("@rawstring"@) == Value::Str(raw)
    &&& forall|name: Text|
        name != "@rawstring"@ && name != "@timestamp"@ && name != "@timestamp.nanos"@ ==> !there(
            #[trigger] e(name),
        )
}

/// It "discards all incoming events and outputs the generated ones"
/// (functions-createevents), in an order that no page says.
pub open spec fn create_events(q: Asked, before: Events, raws: Seq<Text>, after: Events) -> bool {
    exists|order: Seq<int>|
        #![trigger is_order(order, raws.len())]
        {
            &&& is_order(order, raws.len())
            &&& after.len() == raws.len()
            &&& forall|i: int| 0 <= i < raws.len() ==> created(#[trigger] after[i], raws[order[i]])
        }
}

/// "Reads the given parameter and assigns value to a field" (functions-beta-param).
/// The value is what the run has for the parameter of that name.
pub open spec fn beta_param(q: Asked, e: Event, to: Text, parameter: Text) -> Event {
    assign(q, e, to, parameter_said(q.env, parameter))
}

/// It "marks the live query ... as repeating" and "has no effect if used in a
/// historical query" (functions-beta-repeating): the events stay. Its `as` is a box.
pub open spec fn beta_repeating(q: Asked, before: Events, after: Events) -> bool {
    after == before
}

// ----- order and limits -----
/// "Optional ... Default Value 200" (functions-head, -tail, -sort, -table), and
/// "limited to returning only 200 rows" (query-operation-limits-implied).
pub open spec fn row_limit() -> nat {
    200
}

/// The time `head` and `tail` go by: "the @timestamp field ... If not available,
/// the @ingesttimestamp field is used instead" (functions-tail).
pub open spec fn time_of(e: Event) -> Value {
    number_of(
        if there(e("@timestamp"@)) {
            e("@timestamp"@)
        } else {
            e("@ingesttimestamp"@)
        },
    )
}

/// "If neither ... are available, the search will report the error" (functions-tail).
pub open spec fn all_timed(events: Events) -> bool {
    forall|i: int| 0 <= i < events.len() ==> there(time_of(#[trigger] events[i]))
}

/// Whether the first event is not newer than the second.
pub open spec fn not_newer(a: Event, b: Event) -> bool {
    !(keys(key(time_of(a)), key(time_of(b))) is After)
}

/// "Retrieves the oldest events first and returns a specified maximum number of
/// events" (functions-head). Of events without a time the page says nothing.
pub open spec fn head(q: Asked, before: Events, limit: nat, after: Events) -> bool {
    all_timed(before) ==> first_of(before, |a: Event, b: Event| not_newer(a, b), limit, after)
}

/// "Retrieves the most recent events and returns a specified maximum number"
/// (functions-tail). It "sorts events by" time, and says not which way they come out.
pub open spec fn tail(q: Asked, before: Events, limit: nat, after: Events) -> bool {
    all_timed(before) ==> exists|newest: Events|
        {
            &&& #[trigger] newest_of(before, limit, newest)
            &&& after == newest || after == newest.reverse()
        }
}

/// The newest `limit` events, the newest first.
pub open spec fn newest_of(before: Events, limit: nat, newest: Events) -> bool {
    first_of(before, |a: Event, b: Event| not_newer(b, a), limit, newest)
}

/// The end of a search without an aggregate: "achieved by automatically adding the
/// query function tail()" with 200 (query-operation-limits-implied). Such a search
/// runs also where `select` left no time (functions-select); then any 200 show.
pub open spec fn implied_tail(q: Asked, before: Events, after: Events) -> bool {
    if all_timed(before) {
        tail(q, before, row_limit(), after)
    } else {
        first_of(before, |a: Event, b: Event| true, row_limit(), after)
    }
}

/// `type`: "number", "string" or "hex" (functions-sort).
pub ghost enum ReadAs {
    /// "Treat the field as numerical" (the default).
    Number,
    /// "Treat the field as string values and sort alphabetical".
    Text,
    /// "Treat the field as a hexadecimal value".
    Hex,
}

/// One field to sort by, with its `order` (`desc` unless told) and `type`.
pub ghost struct By {
    /// The field.
    pub field: Text,
    /// Whether `order=asc`.
    pub ascending: bool,
    /// Its `type`.
    pub read: ReadAs,
}

/// Whether `order` and the deprecated `reverse` allow this direction: "order ...
/// default desc"; reverse "false Sort ascending, true Sort descending"
/// (functions-sort). No page says which wins where both are given.
pub open spec fn directed_by(order: Option<bool>, reverse: Option<bool>, ascending: bool) -> bool {
    match (order, reverse) {
        (None, None) => !ascending,
        (Some(asc), None) => ascending == asc,
        (None, Some(down)) => ascending == !down,
        (Some(asc), Some(down)) => ascending == asc || ascending == !down,
    }
}

/// The value of a hexadecimal digit.
pub open spec fn hex_digit(c: char) -> Option<nat> {
    if '0' <= c <= '9' {
        Some((c as nat - '0' as nat) as nat)
    } else if 'a' <= c <= 'f' {
        Some((c as nat - 'a' as nat + 10) as nat)
    } else if 'A' <= c <= 'F' {
        Some((c as nat - 'A' as nat + 10) as nat)
    } else {
        None
    }
}

/// The number that hexadecimal digits write.
pub open spec fn hex_digits(t: Text) -> Option<nat>
    decreases t.len(),
{
    if t.len() == 0 {
        Some(0)
    } else {
        match (hex_digits(t.drop_last()), hex_digit(t.last())) {
            (Some(high), Some(low)) => Some(high * 16 + low),
            _ => None,
        }
    }
}

/// "Numbers as strings starting with either 0x, 0X, or no prefix" (functions-sort).
pub open spec fn hex_number(t: Text) -> Value {
    let body = if t.len() >= 2 && t[0] == '0' && (t[1] == 'x' || t[1] == 'X') {
        t.skip(2)
    } else {
        t
    };
    match hex_digits(body) {
        Some(n) if body.len() > 0 => Value::Int(n as int),
        _ => Value::Missing,
    }
}

/// The number a sort reads in a value; `Missing` where it reads none.
pub open spec fn read_as(read: ReadAs, v: Value) -> Value {
    match read {
        ReadAs::Number => number_of(v),
        ReadAs::Text => Value::Missing,
        ReadAs::Hex => hex_number(text_of(v)),
    }
}

/// A text as a sort sees it: "sorting as strings is case insensitive"
/// (functions-array-sort). Which letters fold is the open `sort_case`: all of them,
/// as `lower` writes them small, or, second, only A to Z.
pub open spec fn folded(q: Asked, v: Value) -> Text {
    if crate::told::second(q.env, "cql:sort_case"@) {
        fold(Case::Ascii, text_of(v))
    } else {
        unicode_lower(text_of(v), false)
    }
}

/// The group a value falls in: without a value at one end, and numbers and the
/// rest apart.
pub open spec fn group(read: ReadAs, missing_first: bool, texts_first: bool, v: Value) -> int {
    if !there(v) {
        if missing_first {
            0
        } else {
            3
        }
    } else if read is Text {
        1
    } else if there(read_as(read, v)) {
        if texts_first {
            2
        } else {
            1
        }
    } else {
        if texts_first {
            1
        } else {
            2
        }
    }
}

/// How two values stand in a sort: by group, then numbers by size and texts
/// "lexicographical" (functions-sort), turned round for `desc`.
pub open spec fn stand(
    q: Asked,
    read: ReadAs,
    ascending: bool,
    missing_first: bool,
    texts_first: bool,
    x: Value,
    y: Value,
) -> Order {
    let (a, b) = (read_as(read, x), read_as(read, y));
    let by_value = if there(a) && there(b) {
        keys(key(a), key(b))
    } else {
        keys(key(Value::Str(folded(q, x))), key(Value::Str(folded(q, y))))
    };
    then(
        opentide_semantics::value::numbers(
            group(read, missing_first, texts_first, x),
            group(read, missing_first, texts_first, y),
        ),
        if !there(x) {
            Order::Tied
        } else if ascending {
            by_value
        } else {
            turned(by_value)
        },
    )
}

/// Where the values that no page places go, for each field: rows without the field
/// (`sort_missing`) at either end; values that are no numbers before or after the
/// numbers, ascending as `sort_text` says, and descending either way.
pub open spec fn placed(
    q: Asked,
    by: Seq<By>,
    missing_first: Seq<bool>,
    texts_first: Seq<bool>,
) -> bool {
    &&& missing_first.len() == by.len()
    &&& texts_first.len() == by.len()
    &&& forall|k: int|
        0 <= k < by.len() && (#[trigger] by[k]).ascending ==> texts_first[k]
            == !crate::told::second(q.env, "cql:sort_text"@)
}

/// How two events stand by the field with this number.
pub open spec fn by_field(
    q: Asked,
    by: Seq<By>,
    missing_first: Seq<bool>,
    texts_first: Seq<bool>,
    a: Event,
    b: Event,
    k: int,
) -> Order {
    stand(
        q,
        by[k].read,
        by[k].ascending,
        missing_first[k],
        texts_first[k],
        a(by[k].field),
        b(by[k].field),
    )
}

/// How two events stand by the fields from number `k` on: the first field that
/// tells them apart decides ("Events can be sorted by multiple fields").
pub open spec fn by_fields(
    q: Asked,
    by: Seq<By>,
    missing_first: Seq<bool>,
    texts_first: Seq<bool>,
    a: Event,
    b: Event,
    k: nat,
) -> Order
    decreases by.len() - k,
{
    if k >= by.len() {
        Order::Tied
    } else {
        then(
            by_field(q, by, missing_first, texts_first, a, b, k as int),
            by_fields(q, by, missing_first, texts_first, a, b, k + 1),
        )
    }
}

/// Whether the first event may stand before the second.
pub open spec fn sorted_before(
    q: Asked,
    by: Seq<By>,
    missing_first: Seq<bool>,
    texts_first: Seq<bool>,
    a: Event,
    b: Event,
) -> bool {
    !(by_fields(q, by, missing_first, texts_first, a, b, 0) is After)
}

/// It is "used to sort events based on a given field — or fields"; "the limit parameter ... limits
/// the number of rows returned by the function after the sort" (functions-sort).
/// Unless told: `field` is `_count`, `order` desc, `type` number, `limit` 200.
pub open spec fn sort(q: Asked, before: Events, by: Seq<By>, limit: nat, after: Events) -> bool {
    exists|missing_first: Seq<bool>, texts_first: Seq<bool>|
        {
            &&& #[trigger] placed(q, by, missing_first, texts_first)
            &&& first_of(
                before,
                |a: Event, b: Event| sorted_before(q, by, missing_first, texts_first, a, b),
                limit,
                after,
            )
        }
}

/// `sortby` unless told: "@timestamp", `order` desc, `type` number (functions-table).
pub open spec fn newest_first() -> Seq<By> {
    seq![By { field: "@timestamp"@, ascending: false, read: ReadAs::Number }]
}

/// "Sorts results according to the sortby parameter", keeps `limit` rows, and shows
/// the columns named (functions-table).
pub open spec fn table(
    q: Asked,
    before: Events,
    fields: Seq<Text>,
    by: Seq<By>,
    limit: nat,
    after: Events,
) -> bool {
    exists|sorted: Events|
        {
            &&& #[trigger] sort(q, before, by, limit, sorted)
            &&& after == sorted.map_values(|e: Event| select(q, e, fields))
        }
}

// ----- stages that multiply an event, or parse it -----
/// Texts as the values of fields.
pub open spec fn texts_as_values(texts: Seq<Text>) -> Seq<Value> {
    texts.map_values(|t: Text| Value::Str(t))
}

/// A stage that gives some events for each, or nothing to go by (`None`). Such an
/// event is kept as it is or left out: "Zero or One Event per Input Event", and no
/// page says which events give none.
pub open spec fn each_or_none(
    before: Events,
    of: spec_fn(Event) -> Option<Events>,
    after: Events,
) -> bool {
    exists|kept: Seq<bool>|
        {
            &&& #[trigger] kept.len() == before.len()
            &&& after == Seq::new(
                before.len(),
                |i: int|
                    match of(before[i]) {
                        Some(made) => made,
                        None => if kept[i] {
                            seq![before[i]]
                        } else {
                            Seq::empty()
                        },
                    },
            ).flatten()
        }
}

/// What may follow an array's name in the name of one of its fields.
pub open spec fn goes_on(rest: Text) -> bool {
    rest.len() == 0 || rest[0] == '.' || rest[0] == '['
}

/// The name of a field of an element.
pub open spec fn within(array: Text, i: nat, rest: Text) -> Text {
    nth(array, i) + rest
}

/// Whether an event has an element of an array, a value or an object.
pub open spec fn has_element(e: Event, array: Text, i: nat) -> bool {
    exists|rest: Text| goes_on(rest) && there(e(#[trigger] within(array, i, rest)))
}

/// Whether an array has this many elements: it ends at its first gap.
pub open spec fn ends_at(e: Event, array: Text, n: nat) -> bool {
    &&& forall|i: nat| i < n ==> #[trigger] has_element(e, array, i)
    &&& !has_element(e, array, n)
}

/// The event that `split` makes of one element: "each split event generated is
/// given a unique index ID in the _index field"; "the @id field is split ... with
/// the string __ and the index number appended"; "it copies ALL fields, except the
/// array that is split". `a[1].b` becomes `a.b` (functions-split).
pub open spec fn piece(e: Event, array: Text, i: nat) -> Event {
    |name: Text|
        {
            let rest = name.skip(array.len() as int);
            let under = array.len() <= name.len() && name.take(array.len() as int) == array
                && goes_on(rest);
            if name == "_index"@ {
                Value::Int(i as int)
            } else if name == "@id"@ && there(e(name)) {
                Value::Str(text_of(e(name)) + "__"@ + digits(i))
            } else if under && there(e(within(array, i, rest))) {
                e(within(array, i, rest))
            } else if under && rest.len() > 0 && rest[0] == '[' {
                Value::Missing
            } else {
                e(name)
            }
        }
}

/// What `split` makes of one event, its array having `count` elements.
pub open spec fn pieces_of(array: Text, count: spec_fn(Event) -> nat) -> spec_fn(Event) -> Option<
    Events,
> {
    |e: Event|
        if count(e) == 0 {
            None
        } else {
            Some(Seq::new(count(e), |k: int| piece(e, array, k as nat)))
        }
}

/// "Split an event structure that includes an array into multiple distinct events
/// with each array element" (functions-split). Whether an event without the array
/// stays is the open `split_empty`. `strip` and an empty `field` are boxes.
pub open spec fn split(q: Asked, before: Events, array: Text, after: Events) -> bool {
    exists|count: spec_fn(Event) -> nat|
        {
            &&& forall|i: int|
                0 <= i < before.len() ==> ends_at(before[i], array, #[trigger] count(before[i]))
            &&& #[trigger] each_or_none(before, pieces_of(array, count), after)
        }
}

/// The values of a flat array: the fields `a[0]`, `a[1]` ... up to the first that
/// the event lacks (syntax-array: "indices must be continuously increasing from 0").
pub open spec fn reads(e: Event, array: Text, items: Seq<Value>) -> bool {
    &&& forall|i: int|
        0 <= i < items.len() ==> there(#[trigger] items[i]) && items[i] == e(nth(array, i as nat))
    &&& !there(e(nth(array, items.len())))
}

/// An event with values written to an array from place `from` on. `rest_stays`:
/// whether the elements past those written stay.
pub open spec fn written(
    e: Event,
    array: Text,
    from: nat,
    items: Seq<Value>,
    rest_stays: bool,
) -> Event {
    |name: Text|
        if exists|i: nat| i < items.len() && name == #[trigger] nth(array, from + i) {
            let i = choose|i: nat| i < items.len() && name == #[trigger] nth(array, from + i);
            items[i as int]
        } else if !rest_stays && exists|i: nat|
            i >= from + items.len() && name == #[trigger] nth(array, i) {
            Value::Missing
        } else {
            e(name)
        }
}

/// "Splits a string ... into an array of values"; `index`: "emit only this index
/// after splitting ... -1 designates the last element" (functions-splitstring).
/// `parts` is `None` where the event lacks the field. No page says whether elements
/// an array had past the parts stay. `as` is `_splitstring` unless told.
pub open spec fn split_string(
    q: Asked,
    e: Event,
    parts: Option<Seq<Text>>,
    to: Text,
    index: Option<int>,
    after: Event,
) -> bool {
    match (parts, index) {
        (None, _) => after == e,
        (Some(parts), Some(index)) => {
            let at = if index < 0 {
                parts.len() + index
            } else {
                index
            };
            after == assign(
                q,
                e,
                to,
                if 0 <= at < parts.len() {
                    Value::Str(parts[at])
                } else {
                    Value::Missing
                },
            )
        },
        (Some(parts), None) => {
            let items = texts_as_values(parts);
            after == written(e, to, 0, items, true) || after == written(e, to, 0, items, false)
        },
    }
}

/// Columns set from the parts of a text, one after another: a column without a part
/// is not set ("there were too few columns in the input"), parts past the last
/// column are dropped, and with `excludeEmpty` "if the value of a column is empty,
/// exclude the field" (functions-parsecsv).
pub open spec fn columns_set(
    e: Event,
    columns: Seq<Text>,
    parts: Seq<Text>,
    exclude_empty: bool,
) -> Event {
    assign_all(
        e,
        Seq::new(
            fewer(columns.len(), parts.len()),
            |i: int|
                (
                    columns[i],
                    if exclude_empty && parts[i].len() == 0 {
                        Value::Missing
                    } else {
                        Value::Str(parts[i])
                    },
                ),
        ),
    )
}

/// "Parse a CSV-encoded field into known columns" (functions-parsecsv). `read` gives
/// the values of an event's field, trimmed and unquoted as `trim` and quotes ask.
pub open spec fn parse_csv(
    q: Asked,
    before: Events,
    read: spec_fn(Event) -> Option<Seq<Text>>,
    columns: Seq<Text>,
    exclude_empty: bool,
    after: Events,
) -> bool {
    each_or_none(
        before,
        |e: Event|
            match read(e) {
                Some(parts) => Some(seq![columns_set(e, columns, parts, exclude_empty)]),
                None => None,
            },
        after,
    )
}

/// "Parse a fixed width-encoded field into known columns"; "sourcetask will not get
/// set as the input is too short" (functions-parsefixedwidth). `parts` are the
/// columns that the text reaches, trimmed unless `trim=false`; none without the field.
pub open spec fn parse_fixed_width(
    q: Asked,
    e: Event,
    columns: Seq<Text>,
    parts: Seq<Text>,
) -> Event {
    columns_set(e, columns, parts, false)
}

/// `handleNull` (functions-parsejson).
pub ghost enum Nulls {
    /// "Converts the value to the "null" string" (the default).
    Keep,
    /// "Then the entire key/value pair is discarded".
    Discard,
    /// "Replaces a null value with an empty string".
    Empty,
}

/// What `parseJson` writes for a member of the object; a `Missing` value of the
/// parsed text is a null. "When excludeEmpty=true is used, the key/value pairs will
/// be discarded completely whenever the original json contains foo: """.
pub open spec fn json_value(v: Value, nulls: Nulls, exclude_empty: bool) -> Value {
    if !there(v) {
        match nulls {
            Nulls::Keep => Value::Str("null"@),
            Nulls::Discard => Value::Missing,
            Nulls::Empty => Value::Str(Seq::empty()),
        }
    } else if exclude_empty && text_of(v).len() == 0 {
        Value::Missing
    } else {
        v
    }
}

/// A parsed object's members written to its event. `replaces`: whether a name
/// that starts with `@` replaces the event's own field.
pub open spec fn json_set(
    e: Event,
    members: Seq<(Text, Value)>,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
) -> Event {
    assign_all(
        e,
        members.map_values(
            |m: (Text, Value)|
                {
                    let name = prefix + m.0;
                    let own = name.len() > 0 && name[0] == '@' && there(e(name));
                    (
                        name,
                        if own && !replaces {
                            Value::Missing
                        } else {
                            json_value(m.1, nulls, exclude_empty)
                        },
                    )
                },
        ),
    )
}

/// What `parseJson` makes of one event.
pub open spec fn json_of(
    read: spec_fn(Event) -> Option<Seq<(Text, Value)>>,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    replaces: bool,
) -> spec_fn(Event) -> Option<Events> {
    |e: Event|
        match read(e) {
            Some(members) => Some(
                seq![json_set(e, members, prefix, nulls, exclude_empty, replaces)],
            ),
            None => None,
        }
}

/// "Converting the data into named fields and arrays within the event", with
/// "prefix the names of the extracted fields" (functions-parsejson). `read` gives the
/// paths of an event's object (`a.b`, `a[0]`) with their values. Whether a key that
/// starts with `@` replaces the event's own is the open `json_at`. `exclude`,
/// `include` and `removePrefixes` are boxes.
pub open spec fn parse_json(
    q: Asked,
    before: Events,
    read: spec_fn(Event) -> Option<Seq<(Text, Value)>>,
    prefix: Text,
    nulls: Nulls,
    exclude_empty: bool,
    after: Events,
) -> bool {
    exists|replaces: bool|
        each_or_none(
            before,
            #[trigger] json_of(read, prefix, nulls, exclude_empty, replaces),
            after,
        )
}

/// The name of a parsed key: with a prefix, "user.id" (functions-kvparse).
pub open spec fn kv_name(prefix: Text, name: Text) -> Text {
    if prefix.len() == 0 {
        name
    } else {
        prefix + seq!['.'] + name
    }
}

/// One event's pairs set. "keepFirst Keep the first duplicate value, keepLast Keep
/// the last"; "override existing values for keys that already exist in the event";
/// "excludeEmpty ... Exclude the field if the value is empty" (functions-kvparse).
pub open spec fn kv_set(
    e: Event,
    pairs: Seq<(Text, Text)>,
    prefix: Text,
    replace: bool,
    keep_first: bool,
    exclude_empty: bool,
) -> Event {
    let kept = pairs.filter(|p: (Text, Text)| !(exclude_empty && p.1.len() == 0)).map_values(
        |p: (Text, Text)| (kv_name(prefix, p.0), Value::Str(p.1)),
    );
    let parsed = assign_all(
        e,
        if keep_first {
            kept.reverse()
        } else {
            kept
        },
    );
    |name: Text|
        if there(e(name)) && !replace {
            e(name)
        } else {
            parsed(name)
        }
}

/// "Parse events encoded with key/value pairs into individual fields and values"
/// (functions-kvparse). `read` gives an event's pairs as they stand in its text.
pub open spec fn kv_parse(
    q: Asked,
    before: Events,
    read: spec_fn(Event) -> Seq<(Text, Text)>,
    prefix: Text,
    replace: bool,
    keep_first: bool,
    exclude_empty: bool,
    after: Events,
) -> bool {
    each_or_none(
        before,
        |e: Event|
            if read(e).len() == 0 {
                None
            } else {
                Some(seq![kv_set(e, read(e), prefix, replace, keep_first, exclude_empty)])
            },
        after,
    )
}

// ----- array stages -----
/// "Appends single or multiple values to an array, or creates a new array"; "if one
/// of the expressions does not evaluate to a value, then that expression is
/// skipped"; "the function will start inserting new values at the first missing
/// index, potentially overwriting existing elements" (functions-array-append).
pub open spec fn array_append(
    q: Asked,
    e: Event,
    array: Text,
    values: Seq<spec_fn(Event) -> Value>,
    after: Event,
) -> bool {
    let new = values.map_values(|v: spec_fn(Event) -> Value| v(e)).filter(|v: Value| there(v));
    exists|old: Seq<Value>|
        {
            &&& #[trigger] reads(e, array, old)
            &&& after == written(e, array, old.len(), new, true)
        }
}

/// The elements for which a function holds, each in the field `var`, in their order.
pub open spec fn passing(
    e: Event,
    items: Seq<Value>,
    var: Text,
    passes: spec_fn(Event) -> bool,
) -> Seq<Value> {
    items.filter(|x: Value| passes(set(e, var, x)))
}

/// "Filters entries from the input array using the function provided. The order is
/// maintained" (functions-array-filter). The function sees the element in the field
/// `var`, which is the array's name unless told; `to` is `asArray`, the array itself
/// unless told. In place no old element stays; whether elements that another array
/// had past those written stay is the open `eval_target`, as of [`array_eval`].
pub open spec fn array_filter(
    q: Asked,
    e: Event,
    array: Text,
    var: Text,
    passes: spec_fn(Event) -> bool,
    to: Text,
    after: Event,
) -> bool {
    exists|items: Seq<Value>|
        {
            let kept = passing(e, items, var, passes);
            &&& #[trigger] reads(e, array, items)
            &&& after == written(e, to, 0, kept, stays(q, array, to))
        }
}

/// What the function of `array:eval` writes for one element: it "must write a value
/// to a field named the same as the output array"; "entries that fail the filter
/// produce no output entry". In place, a value it cannot compute stays.
pub open spec fn evaluated(
    e: Event,
    var: Text,
    body: spec_fn(Event) -> Option<Event>,
    to: Text,
    x: Value,
) -> Value {
    match body(set(set(e, to, Value::Missing), var, x)) {
        Some(made) => made(to),
        None => Value::Missing,
    }
}

/// Whether elements that `to` had past those written stay. In place they do not: the
/// page of `array:eval` says that it overwrites "the input array". Of another array no
/// page of `array:eval` or `array:filter` says it, and that of `array:sort` says that
/// "other array functions" do not remove them: the open `eval_target`.
pub open spec fn stays(q: Asked, array: Text, to: Text) -> bool {
    to != array && !crate::told::second(q.env, "cql:eval_target"@)
}

/// "Evaluates the function argument on all values in the array"; "the output array
/// is always compacted" (functions-array-eval). What stays past it is [`stays`].
pub open spec fn array_eval(
    q: Asked,
    e: Event,
    array: Text,
    var: Text,
    body: spec_fn(Event) -> Option<Event>,
    to: Text,
    after: Event,
) -> bool {
    exists|items: Seq<Value>|
        {
            &&& #[trigger] reads(e, array, items)
            &&& after == written(
                e,
                to,
                0,
                items.map_values(|x: Value| evaluated(e, var, body, to, x)).filter(
                    |v: Value| there(v),
                ),
                stays(q, array, to),
            )
        }
}

/// Elements in the order of `array:sort`: "when sorting as numbers, elements that
/// are not numbers, are sorted separately as strings, and appear after the numbers
/// ... (regardless of sort order)".
pub open spec fn arranged(q: Asked, items: Seq<Value>, number: bool, descending: bool) -> bool {
    forall|i: int, j: int|
        0 <= i < j < items.len() ==> !(stand(
            q,
            if number {
                ReadAs::Number
            } else {
                ReadAs::Text
            },
            !descending,
            false,
            false,
            #[trigger] items[i],
            #[trigger] items[j],
        ) is After)
}

/// "Sorts the elements of an array"; "if the target array has more entries than the
/// source array, the array:sort() does not remove additional entries"
/// (functions-array-sort). `type` is string and `order` ascending unless told.
pub open spec fn array_sort(
    q: Asked,
    e: Event,
    array: Text,
    number: bool,
    descending: bool,
    to: Text,
    after: Event,
) -> bool {
    exists|items: Seq<Value>, order: Seq<int>|
        {
            let sorted = Seq::new(items.len(), |i: int| items[order[i]]);
            &&& #[trigger] reads(e, array, items)
            &&& #[trigger] is_order(order, items.len())
            &&& arranged(q, sorted, number, descending)
            &&& after == written(e, to, 0, sorted, true)
        }
}

// ----- bit fields -----
/// The whole number that a text writes: a sign and digits.
pub open spec fn whole(t: Text) -> Option<int> {
    let body = unsigned(t);
    if body.len() > 0 && leading(body) == body.len() {
        Some(
            if t[0] == '-' {
                -(digits_value(body) as int)
            } else {
                digits_value(body) as int
            },
        )
    } else {
        None
    }
}

/// "The bits are indexed from 0 and can accept up to 64 bits. If the value in the
/// input field is larger, the lowest 64 bits will be used" (functions-bitfield-
/// extractflags). A negative number has the bits of two's complement.
pub open spec fn bit(n: int, i: nat) -> bool {
    i < 64 && (n / two_to(i) as int) % 2 == 1
}

/// "Extracts the bits at specified indices to specified field names as a boolean";
/// with `onlyTrue` "any flags that are false will not be added". "If the specified
/// field does not exist, nothing happens" (functions-bitfield-extractflagsasarray).
/// A value that is no whole number is a box: any event may come of it.
pub open spec fn extract_flags(
    q: Asked,
    e: Event,
    field: Text,
    output: Seq<(nat, Text)>,
    only_true: bool,
    after: Event,
) -> bool {
    if !there(e(field)) {
        after == e
    } else {
        match whole(text_of(e(field))) {
            Some(n) => after == assign_all(
                e,
                output.map_values(
                    |o: (nat, Text)|
                        (
                            o.1,
                            if bit(n, o.0) {
                                Value::Str("true"@)
                            } else if only_true {
                                Value::Missing
                            } else {
                                Value::Str("false"@)
                            },
                        ),
                ),
            ),
            None => true,
        }
    }
}

/// Whether a flag is named for a bit.
pub open spec fn named(names: Seq<(nat, Text)>, i: int) -> bool {
    exists|k: int| 0 <= k < names.len() && (#[trigger] names[k]).0 == i
}

/// "The names of the set bits, in order from lowest bit to highest bit".
pub open spec fn set_flags(n: int, names: Seq<(nat, Text)>) -> Seq<Text> {
    Seq::new(64, |i: int| i).filter(|i: int| bit(n, i as nat) && named(names, i)).map_values(
        |i: int| names[choose|k: int| 0 <= k < names.len() && (#[trigger] names[k]).0 == i].1,
    )
}

/// The set flags' names as an array (`_flags` unless told): "if an array with the
/// name given as the output array already exists, it is overwritten"
/// (functions-bitfield-extractflagsasarray).
pub open spec fn extract_flags_as_array(
    q: Asked,
    e: Event,
    field: Text,
    names: Seq<(nat, Text)>,
    to: Text,
    after: Event,
) -> bool {
    if !there(e(field)) {
        after == e
    } else {
        match whole(text_of(e(field))) {
            Some(n) => after == written(e, to, 0, texts_as_values(set_flags(n, names)), false),
            None => true,
        }
    }
}

/// The set flags' names in one text, `separator` (a space unless told) between
/// them: "if no flags are true, the output field will contain an empty string"
/// (functions-bitfield-extractflagsasstring). `as` is `_flags` unless told.
pub open spec fn extract_flags_as_string(
    q: Asked,
    e: Event,
    field: Text,
    names: Seq<(nat, Text)>,
    separator: Text,
    to: Text,
    after: Event,
) -> bool {
    if !there(e(field)) {
        after == e
    } else {
        match whole(text_of(e(field))) {
            Some(n) => after == set(e, to, Value::Str(joined(set_flags(n, names), separator))),
            None => true,
        }
    }
}

#[cfg(verus_keep_ghost)]
mod sane {
    //! Each meaning on a small example of a page or a case: what it allows, and an
    //! answer that it refuses. Readings that are left open here (`number_of`,
    //! `text_of`) are asked for by each proof.
    use super::*;
    use opentide_semantics::value::scaled;
    use vstd::prelude::*;

    spec fn none() -> Event {
        |name: Text| Value::Missing
    }

    spec fn txt(c: char) -> Value {
        Value::Str(seq![c])
    }

    spec fn x() -> Text {
        seq!['x']
    }

    spec fn y() -> Text {
        seq!['y']
    }

    spec fn one_field(name: Text, v: Value) -> Event {
        set(none(), name, v)
    }

    proof fn lemma_two_to(n: nat)
        ensures
            two_to(n) > 0,
        decreases n,
    {
        if n > 0 {
            lemma_two_to((n - 1) as nat);
        }
    }

    proof fn lemma_ints(a: int, b: int)
        ensures
            keys(key(Value::Int(a)), key(Value::Int(b))) == opentide_semantics::value::numbers(
                a,
                b,
            ),
    {
        let unit = two_to(1074) as int;
        lemma_two_to(1074);
        assert(a < b ==> a * unit < b * unit) by (nonlinear_arith)
            requires
                unit > 0,
        ;
        assert(a > b ==> a * unit > b * unit) by (nonlinear_arith)
            requires
                unit > 0,
        ;
    }

    proof fn order_of(
        before: Events,
        not_after: spec_fn(Event, Event) -> bool,
        limit: nat,
        after: Events,
    ) -> (order: Seq<int>)
        requires
            first_of(before, not_after, limit, after),
        ensures
            is_order(order, before.len()),
            forall|i: int, j: int|
                0 <= i < j < order.len() ==> not_after(
                    before[#[trigger] order[i]],
                    before[#[trigger] order[j]],
                ),
            after =~= Seq::new(fewer(limit, before.len()), |i: int| before[order[i]]),
    {
        choose|order: Seq<int>|
            #![trigger is_order(order, before.len())]
            {
                &&& is_order(order, before.len())
                &&& forall|i: int, j: int|
                    0 <= i < j < order.len() ==> not_after(
                        before[#[trigger] order[i]],
                        before[#[trigger] order[j]],
                    )
                &&& after =~= Seq::new(fewer(limit, before.len()), |i: int| before[order[i]])
            }
    }

    proof fn lemma_one_event(e: Event, of: spec_fn(Event) -> Option<Events>, made: Events)
        requires
            of(e) == Some(made),
        ensures
            each_or_none(seq![e], of, made),
            forall|after: Events| #[trigger] each_or_none(seq![e], of, after) ==> after == made,
    {
        reveal_with_fuel(Seq::flatten, 3);
        let all = |kept: Seq<bool>|
            Seq::new(
                1,
                |i: int|
                    match of(seq![e][i]) {
                        Some(made) => made,
                        None => if kept[i] {
                            seq![seq![e][i]]
                        } else {
                            Seq::empty()
                        },
                    },
            );
        assert forall|kept: Seq<bool>| #[trigger] all(kept).flatten() == made by {
            assert(all(kept) =~= seq![made]);
            assert(seq![made].drop_first() =~= Seq::<Events>::empty());
            assert(made + Seq::<Event>::empty() =~= made);
        }
        let kept = seq![true];
        assert(all(kept).flatten() == made);
        assert(kept.len() == 1);
    }

    proof fn a_filter_keeps_what_it_holds_for(q: Asked) {
        reveal_with_fuel(Seq::filter, 3);
        let (a, b) = (one_field(x(), txt('1')), one_field(x(), txt('2')));
        let holds = |e: Event| e(x()) == txt('1');
        assert(txt('1') != txt('2')) by {
            assert(seq!['1'][0] != seq!['2'][0]);
        }
        assert(seq![a, b].drop_last() =~= seq![a]);
        assert(seq![a].drop_last() =~= Seq::<Event>::empty());
        assert(seq![a, b].filter(holds) =~= seq![a]);
        assert(filter(q, seq![a, b], holds, seq![a]));
        assert(a(x()) != b(x()));
        assert(seq![a][0] != seq![b][0]);
        assert(!filter(q, seq![a, b], holds, seq![b]));
    }

    proof fn an_assignment_reads_those_before_it(q: Asked) {
        reveal_with_fuel(eval, 3);
        let five = |e: Event| txt('5');
        let copy = |e: Event| e(x());
        let made = eval(q, none(), seq![(x(), five), (y(), copy)]);
        assert(seq![(x(), five), (y(), copy)].drop_last() =~= seq![(x(), five)]);
        assert(seq![(x(), five)].drop_last() =~= Seq::<(Text, spec_fn(Event) -> Value)>::empty());
        assert(made(y()) == txt('5'));
        // no value, no assignment
        assert(assign(q, made, y(), Value::Missing)(y()) == txt('5'));
    }

    proof fn default_fills_and_keeps(q: Asked)
        requires
            text_of(Value::Str(Seq::empty())).len() == 0,
    {
        let empty = Value::Str(Seq::<char>::empty());
        let e = one_field(x(), empty);
        assert(seq![x()].contains(x())) by {
            assert(seq![x()][0] == x());
        }
        assert(default_value(q, none(), seq![x()], txt('-'), false)(x()) == txt('-'));
        assert(default_value(q, e, seq![x()], txt('-'), false)(x()) == empty);
        assert(default_value(q, e, seq![x()], txt('-'), true)(x()) == txt('-'));
    }

    proof fn a_renamed_field_is_gone(q: Asked) {
        assert(x() != y()) by {
            assert(x()[0] != y()[0]);
        }
        let e = one_field(x(), txt('1'));
        let after = rename(q, e, x(), y());
        let pairs = seq![(x(), y())];
        assert(pairs[0] == (x(), y()));
        assert(renames(q, e, pairs, after));
        assert(!renames(q, e, pairs, e)) by {
            if renames(q, e, pairs, e) {
                assert(e(pairs[0].0) == rename(q, e, pairs[0].0, pairs[0].1)(pairs[0].0));
            }
        }
        assert(each(seq![e], |b: Event, a: Event| renames(q, b, pairs, a), seq![after]));
        assert(!each(seq![e], |b: Event, a: Event| renames(q, b, pairs, a), seq![e])) by {
            if each(seq![e], |b: Event, a: Event| renames(q, b, pairs, a), seq![e]) {
                assert(seq![e][0] == e);
                assert(renames(q, e, pairs, seq![e][0]));
            }
        }
        // nothing to rename: the field of the new name stays
        assert(rename(q, one_field(y(), txt('1')), x(), y())(y()) == txt('1'));
    }

    proof fn fields_dropped_selected_and_lowered(q: Asked) {
        assert(x() != y()) by {
            assert(x()[0] != y()[0]);
        }
        let e = set(one_field(x(), txt('A')), y(), txt('2'));
        assert(drop_fields(q, e, |n: Text| n == x())(x()) == Value::Missing);
        assert(drop_fields(q, e, |n: Text| n == x())(y()) == txt('2'));
        assert(seq![x()].contains(x())) by {
            assert(seq![x()][0] == x());
        }
        assert(select(q, e, seq![x()])(x()) == txt('A'));
        assert(select(q, e, seq![x()])(y()) == Value::Missing);
        assert(lowercase(q, e, seq![x()], |v: Value| txt('a'))(x()) == txt('a'));
        assert(lowercase(q, none(), seq![x()], |v: Value| txt('a'))(x()) == Value::Missing);
    }

    proof fn a_glob_star_stops_at_the_next_character() {
        reveal_with_fuel(glob_name, 4);
        let (pattern, name) = (seq!['*', 'b'], seq!['a', 'b']);
        assert(pattern.skip(1) =~= seq!['b']);
        assert(name.skip(1) =~= seq!['b']);
        assert(seq!['b'].skip(1) =~= Seq::<char>::empty());
        assert(name[1] == pattern[1]);
        assert(glob_name(pattern, name));
        assert(!glob_name(pattern, seq!['a']));
    }

    proof fn drop_event_keeps_nothing(q: Asked) {
        assert(drop_event(q, seq![none()], Seq::empty()));
        assert(seq![none()].len() != Seq::<Event>::empty().len());
        assert(!drop_event(q, seq![none()], seq![none()]));
    }

    proof fn events_are_made_and_the_old_ones_gone(q: Asked) {
        let raws = seq![seq!['a']];
        let made = one_field("@rawstring"@, txt('a'));
        let order = seq![0int];
        assert(is_order(order, raws.len()));
        assert(created(made, raws[order[0]]));
        assert(create_events(q, seq![none()], raws, seq![made]));
        assert(!create_events(q, seq![none()], raws, Seq::empty()));
        assert(beta_repeating(q, seq![made], seq![made]));
        assert(!beta_repeating(q, seq![made], Seq::empty()));
        assert(beta_param(q, none(), x(), x())(x()) == parameter_said(q.env, x()));
    }

    spec fn at(t: char) -> Event {
        one_field("@timestamp"@, txt(t))
    }

    proof fn head_takes_the_oldest(q: Asked)
        requires
            number_of(txt('1')) == Value::Int(1),
            number_of(txt('2')) == Value::Int(2),
            number_of(txt('3')) == Value::Int(3),
    {
        let (a, b, c) = (at('1'), at('3'), at('2'));
        let before = seq![a, b, c];
        lemma_ints(1, 2);
        lemma_ints(2, 3);
        lemma_ints(1, 3);
        lemma_ints(3, 2);
        lemma_ints(1, 1);
        assert(time_of(a) == Value::Int(1));
        assert(time_of(b) == Value::Int(3));
        assert(time_of(c) == Value::Int(2));
        assert(all_timed(before));
        let oldest = seq![0int, 2, 1];
        assert(is_order(oldest, before.len()));
        assert(seq![a, c] =~= Seq::new(2, |i: int| before[oldest[i]]));
        assert(first_of(before, |a: Event, b: Event| not_newer(a, b), 2, seq![a, c]));
        assert(head(q, before, 2, seq![a, c]));
        assert(!head(q, before, 2, seq![a, b])) by {
            if head(q, before, 2, seq![a, b]) {
                let order = order_of(before, |a: Event, b: Event| not_newer(a, b), 2, seq![a, b]);
                assert(before[order[0]] == seq![a, b][0]);
                assert(before[order[1]] == seq![a, b][1]);
                assert(order[0] == 0);
                assert(order[1] == 1);
                assert(order[2] == 2);
                assert(not_newer(before[order[1]], before[order[2]]));
            }
        }
    }

    proof fn tail_takes_the_newest(q: Asked)
        requires
            number_of(txt('1')) == Value::Int(1),
            number_of(txt('2')) == Value::Int(2),
            number_of(txt('3')) == Value::Int(3),
    {
        let (a, b, c) = (at('1'), at('3'), at('2'));
        let before = seq![a, b, c];
        lemma_ints(1, 2);
        lemma_ints(2, 3);
        lemma_ints(1, 3);
        lemma_ints(3, 2);
        lemma_ints(1, 1);
        assert(time_of(a) == Value::Int(1));
        assert(time_of(b) == Value::Int(3));
        assert(time_of(c) == Value::Int(2));
        assert(all_timed(before));
        let newest = seq![1int, 2, 0];
        assert(is_order(newest, before.len()));
        assert(seq![b, c] =~= Seq::new(2, |i: int| before[newest[i]]));
        assert(newest_of(before, 2, seq![b, c]));
        assert(tail(q, before, 2, seq![b, c]));
        assert(implied_tail(q, before, seq![b, c, a])) by {
            assert(seq![b, c, a] =~= Seq::new(3, |i: int| before[newest[i]]));
            assert(newest_of(before, row_limit(), seq![b, c, a]));
        }
        assert(!tail(q, before, 2, seq![a, c])) by {
            if tail(q, before, 2, seq![a, c]) {
                let got = choose|got: Events|
                    {
                        &&& #[trigger] newest_of(before, 2, got)
                        &&& seq![a, c] == got || seq![a, c] == got.reverse()
                    };
                let order = order_of(before, |a: Event, b: Event| not_newer(b, a), 2, got);
                // the newest, `b`, is left out by no newest two
                assert(got[0] == before[order[0]]);
                assert(got[1] == before[order[1]]);
                assert(got[0] != b && got[1] != b) by {
                    assert(got.reverse()[0] == got[1]);
                    assert(got.reverse()[1] == got[0]);
                    assert(a(("@timestamp"@)) != b(("@timestamp"@)));
                    assert(c(("@timestamp"@)) != b(("@timestamp"@)));
                }
                assert(order[0] != 1 && order[1] != 1);
                assert(order[2] == 1);
                assert(not_newer(before[order[2]], before[order[0]]));
            }
        }
    }

    proof fn a_search_without_times_still_shows(q: Asked)
        requires
            number_of(Value::Missing) == Value::Missing,
    {
        let before = seq![none()];
        assert(!all_timed(before)) by {
            assert(!there(time_of(before[0])));
        }
        let order = seq![0int];
        assert(is_order(order, 1));
        assert(before =~= Seq::new(1, |i: int| before[order[i]]));
        assert(implied_tail(q, before, before));
        assert(!implied_tail(q, before, Seq::empty())) by {
            if implied_tail(q, before, Seq::empty()) {
                let order = order_of(before, |a: Event, b: Event| true, row_limit(), Seq::empty());
            }
        }
    }

    /// Two numbers, greatest first: the larger may stand before, the smaller not.
    proof fn lemma_greatest_first(
        q: Asked,
        m: Seq<bool>,
        t: Seq<bool>,
        a: Event,
        b: Event,
        i: int,
        j: int,
    )
        requires
            there(a(x())),
            there(b(x())),
            number_of(a(x())) == Value::Int(i),
            number_of(b(x())) == Value::Int(j),
            m.len() == 1,
            t.len() == 1,
        ensures
            i > j ==> sorted_before(
                q,
                seq![By { field: x(), ascending: false, read: ReadAs::Number }],
                m,
                t,
                a,
                b,
            ),
            i < j ==> !sorted_before(
                q,
                seq![By { field: x(), ascending: false, read: ReadAs::Number }],
                m,
                t,
                a,
                b,
            ),
    {
        let by = seq![By { field: x(), ascending: false, read: ReadAs::Number }];
        reveal_with_fuel(by_fields, 2);
        lemma_ints(i, j);
        assert(group(ReadAs::Number, m[0], t[0], a(x())) == group(
            ReadAs::Number,
            m[0],
            t[0],
            b(x()),
        ));
        assert(by_field(q, by, m, t, a, b, 0) == turned(opentide_semantics::value::numbers(i, j)));
    }

    #[verifier::spinoff_prover]
    proof fn sort_orders_numbers_greatest_first(q: Asked)
        requires
            number_of(txt('1')) == Value::Int(9),
            number_of(txt('2')) == Value::Int(10),
            number_of(txt('3')) == Value::Int(100),
    {
        let (a, b, c) = (
            one_field(x(), txt('1')),
            one_field(x(), txt('2')),
            one_field(x(), txt('3')),
        );
        let before = seq![a, b, c];
        let by = seq![By { field: x(), ascending: false, read: ReadAs::Number }];
        let no = seq![false];
        assert(directed_by(None, None, by[0].ascending));
        assert(placed(q, by, no, no));
        let order = seq![2int, 1, 0];
        assert(is_order(order, 3));
        lemma_greatest_first(q, no, no, c, b, 100, 10);
        lemma_greatest_first(q, no, no, c, a, 100, 9);
        lemma_greatest_first(q, no, no, b, a, 10, 9);
        assert(seq![c, b] =~= Seq::new(2, |i: int| before[order[i]]));
        let le = |a: Event, b: Event| sorted_before(q, by, no, no, a, b);
        assert forall|i: int, j: int| 0 <= i < j < order.len() implies le(
            before[#[trigger] order[i]],
            before[#[trigger] order[j]],
        ) by {
            assert((i == 0 && j == 1) || (i == 0 && j == 2) || (i == 1 && j == 2));
        }
        assert(seq![c, b] =~= Seq::new(fewer(2, before.len()), |i: int| before[order[i]]));
        assert(first_of(before, le, 2, seq![c, b]));
        assert(sort(q, before, by, 2, seq![c, b]));
    }

    #[verifier::spinoff_prover]
    proof fn a_sort_does_not_give_the_smallest_first(q: Asked)
        requires
            number_of(txt('1')) == Value::Int(9),
            number_of(txt('2')) == Value::Int(10),
            number_of(txt('3')) == Value::Int(100),
    {
        let (a, b, c) = (
            one_field(x(), txt('1')),
            one_field(x(), txt('2')),
            one_field(x(), txt('3')),
        );
        let before = seq![a, b, c];
        let by = seq![By { field: x(), ascending: false, read: ReadAs::Number }];
        assert(!sort(q, before, by, 2, seq![a, b])) by {
            if sort(q, before, by, 2, seq![a, b]) {
                let (m, t) = choose|m: Seq<bool>, t: Seq<bool>|
                    {
                        &&& #[trigger] placed(q, by, m, t)
                        &&& first_of(
                            before,
                            |a: Event, b: Event| sorted_before(q, by, m, t, a, b),
                            2,
                            seq![a, b],
                        )
                    };
                let order = order_of(
                    before,
                    |a: Event, b: Event| sorted_before(q, by, m, t, a, b),
                    2,
                    seq![a, b],
                );
                assert(a(x()) != b(x()) && a(x()) != c(x()) && b(x()) != c(x())) by {
                    assert(seq!['1'][0] != seq!['2'][0]);
                    assert(seq!['1'][0] != seq!['3'][0]);
                    assert(seq!['2'][0] != seq!['3'][0]);
                }
                assert(before[order[0]] == seq![a, b][0]);
                assert(before[order[1]] == seq![a, b][1]);
                assert(order[0] == 0 && order[1] == 1);
                assert(sorted_before(q, by, m, t, before[order[0]], before[order[1]]));
                lemma_greatest_first(q, m, t, a, b, 9, 10);
            }
        }
    }

    proof fn a_table_has_its_columns_and_every_row(q: Asked) {
        let before = seq![none()];
        let by = newest_first();
        let no = seq![false];
        let order = seq![0int];
        assert(is_order(order, 1));
        assert(placed(q, by, no, no));
        let le = |a: Event, b: Event| sorted_before(q, by, no, no, a, b);
        assert(before =~= Seq::new(1, |i: int| before[order[i]]));
        assert(first_of(before, le, row_limit(), before));
        assert(sort(q, before, by, row_limit(), before));
        let rows = before.map_values(|e: Event| select(q, e, seq![x()]));
        assert(table(q, before, seq![x()], by, row_limit(), rows));
        assert(!table(q, before, seq![x()], by, row_limit(), Seq::empty())) by {
            if table(q, before, seq![x()], by, row_limit(), Seq::empty()) {
                let got = choose|got: Events|
                    {
                        &&& #[trigger] sort(q, before, by, row_limit(), got)
                        &&& Seq::<Event>::empty() == got.map_values(
                            |e: Event| select(q, e, seq![x()]),
                        )
                    };
                let (m, t) = choose|m: Seq<bool>, t: Seq<bool>|
                    {
                        &&& #[trigger] placed(q, by, m, t)
                        &&& first_of(
                            before,
                            |a: Event, b: Event| sorted_before(q, by, m, t, a, b),
                            row_limit(),
                            got,
                        )
                    };
                let order = order_of(
                    before,
                    |a: Event, b: Event| sorted_before(q, by, m, t, a, b),
                    row_limit(),
                    got,
                );
                assert(got.len() == 1);
            }
        }
    }

    proof fn hex_is_read_with_and_without_its_mark() {
        reveal_with_fuel(hex_digits, 3);
        assert(seq!['0', 'x', '1', 'f'].skip(2) =~= seq!['1', 'f']);
        assert(seq!['1', 'f'].drop_last() =~= seq!['1']);
        assert(seq!['1'].drop_last() =~= Seq::<char>::empty());
        assert(hex_number(seq!['0', 'x', '1', 'f']) == Value::Int(31));
        assert(hex_number(seq!['1', 'f']) == Value::Int(31));
    }

    proof fn lemma_reads(e: Event, array: Text, items: Seq<Value>, n: nat)
        requires
            reads(e, array, items),
            forall|i: nat| i < n ==> there(e(#[trigger] nth(array, i))),
            !there(e(nth(array, n))),
        ensures
            items.len() == n,
    {
        if items.len() < n {
            assert(there(e(nth(array, items.len()))));
        } else if items.len() > n {
            assert(there(items[n as int]));
        }
    }

    proof fn lemma_places(array: Text)
        ensures
            nth(array, 0) == array + seq!['[', '0', ']'],
            nth(array, 1) == array + seq!['[', '1', ']'],
            nth(array, 2) == array + seq!['[', '2', ']'],
            nth(array, 0) != nth(array, 1),
            nth(array, 0) != nth(array, 2),
            nth(array, 1) != nth(array, 2),
    {
        assert(digits(0) =~= seq!['0']);
        assert(digits(1) =~= seq!['1']);
        assert(digits(2) =~= seq!['2']);
        assert(nth(array, 0) =~= array + seq!['[', '0', ']']);
        assert(nth(array, 1) =~= array + seq!['[', '1', ']']);
        assert(nth(array, 2) =~= array + seq!['[', '2', ']']);
        let k = array.len() as int + 1;
        assert(nth(array, 0)[k] == '0');
        assert(nth(array, 1)[k] == '1');
        assert(nth(array, 2)[k] == '2');
    }

    /// An array `x` of two elements.
    spec fn two(a: Value, b: Value) -> Event {
        set(one_field(nth(x(), 0), a), nth(x(), 1), b)
    }

    proof fn lemma_two(a: Value, b: Value)
        requires
            there(a),
            there(b),
        ensures
            reads(two(a, b), x(), seq![a, b]),
            forall|items: Seq<Value>| #[trigger]
                reads(two(a, b), x(), items) ==> items == seq![a, b],
            two(a, b)(nth(x(), 0)) == a,
            two(a, b)(nth(x(), 1)) == b,
            two(a, b)(nth(x(), 2)) == Value::Missing,
    {
        lemma_places(x());
        let e = two(a, b);
        assert forall|items: Seq<Value>| #[trigger] reads(e, x(), items) implies items == seq![
            a,
            b,
        ] by {
            assert forall|i: nat| i < 2 implies there(e(#[trigger] nth(x(), i))) by {
                assert(i == 0 || i == 1);
            }
            lemma_reads(e, x(), items, 2);
            assert(items[0] == e(nth(x(), 0 as nat)));
            assert(items[1] == e(nth(x(), 1 as nat)));
            assert(items =~= seq![a, b]);
        }
    }

    /// What `written` puts in a place that it writes.
    proof fn lemma_written(e: Event, from: nat, items: Seq<Value>, rest_stays: bool, k: nat)
        requires
            k < items.len(),
            from + items.len() <= 3,
        ensures
            written(e, x(), from, items, rest_stays)(nth(x(), from + k)) == items[k as int],
    {
        lemma_places(x());
        let name = nth(x(), from + k);
        assert(exists|i: nat| i < items.len() && name == #[trigger] nth(x(), from + i));
        let i = choose|i: nat| i < items.len() && name == #[trigger] nth(x(), from + i);
        assert(from + i == 0 || from + i == 1 || from + i == 2);
        assert(from + k == 0 || from + k == 1 || from + k == 2);
    }

    proof fn split_gives_an_event_for_each_element(q: Asked) {
        let e = two(txt('1'), txt('2'));
        lemma_two(txt('1'), txt('2'));
        lemma_places(x());
        assert(within(x(), 0, Seq::empty()) =~= nth(x(), 0));
        assert(within(x(), 1, Seq::empty()) =~= nth(x(), 1));
        assert(has_element(e, x(), 0)) by {
            assert(there(e(within(x(), 0, Seq::empty()))));
        }
        assert(has_element(e, x(), 1)) by {
            assert(there(e(within(x(), 1, Seq::empty()))));
        }
        assert(!has_element(e, x(), 2)) by {
            assert forall|rest: Text| goes_on(rest) implies !there(
                e(#[trigger] within(x(), 2, rest)),
            ) by {
                assert(within(x(), 2, rest)[2] == '2');
                assert(nth(x(), 0)[2] == '0');
                assert(nth(x(), 1)[2] == '1');
            }
        }
        let count = |e: Event| 2nat;
        assert(ends_at(e, x(), 2)) by {
            assert forall|i: nat| i < 2 implies #[trigger] has_element(e, x(), i) by {
                assert(i == 0 || i == 1);
            }
        }
        let made = Seq::new(2, |k: int| piece(e, x(), k as nat));
        lemma_one_event(e, pieces_of(x(), count), made);
        assert(split(q, seq![e], x(), made));
        assert(!split(q, seq![e], x(), seq![e])) by {
            if split(q, seq![e], x(), seq![e]) {
                let count = choose|count: spec_fn(Event) -> nat|
                    {
                        &&& forall|i: int|
                            0 <= i < seq![e].len() ==> ends_at(
                                seq![e][i],
                                x(),
                                #[trigger] count(seq![e][i]),
                            )
                        &&& #[trigger] each_or_none(seq![e], pieces_of(x(), count), seq![e])
                    };
                assert(ends_at(seq![e][0], x(), count(seq![e][0])));
                assert(count(e) == 2) by {
                    if count(e) > 2 {
                        assert(has_element(e, x(), 2));
                    }
                }
                let made = Seq::new(2, |k: int| piece(e, x(), k as nat));
                lemma_one_event(e, pieces_of(x(), count), made);
            }
        }
        // the element stands under the array's name, with its place
        assert(piece(e, x(), 1)(x()) == txt('2')) by {
            let rest = x().skip(1);
            assert(rest =~= Seq::<char>::empty());
            assert(x().take(1) =~= x());
            assert(within(x(), 1, rest) =~= nth(x(), 1));
            reveal_strlit("_index");
            reveal_strlit("@id");
            assert(x() != "_index"@);
            assert(x() != "@id"@);
        }
    }

    proof fn a_split_string_is_an_array(q: Asked) {
        lemma_places(x());
        let parts = seq![seq!['a'], seq!['b']];
        let made = written(none(), x(), 0, texts_as_values(parts), false);
        assert(made == written(none(), x(), 0, texts_as_values(parts), false));
        assert(split_string(q, none(), Some(parts), x(), None, made));
        lemma_written(none(), 0, texts_as_values(parts), false, 1);
        assert(made(nth(x(), 1)) == txt('b'));
        assert(!split_string(q, none(), Some(parts), x(), None, none())) by {
            if split_string(q, none(), Some(parts), x(), None, none()) {
                lemma_written(none(), 0, texts_as_values(parts), true, 1);
                lemma_written(none(), 0, texts_as_values(parts), false, 1);
            }
        }
        assert(split_string(q, none(), Some(parts), y(), Some(-1), one_field(y(), txt('b'))));
    }

    proof fn append_starts_at_the_first_gap(q: Asked) {
        reveal_with_fuel(Seq::filter, 3);
        lemma_places(x());
        let e = one_field(nth(x(), 0), txt('a'));
        let values = seq![|e: Event| Value::Missing, |e: Event| txt('b')];
        let new = values.map_values(|v: spec_fn(Event) -> Value| v(e)).filter(|v: Value| there(v));
        assert(new =~= seq![txt('b')]) by {
            let all = values.map_values(|v: spec_fn(Event) -> Value| v(e));
            assert(all =~= seq![Value::Missing, txt('b')]);
            assert(all.drop_last() =~= seq![Value::Missing]);
            assert(seq![Value::Missing].drop_last() =~= Seq::<Value>::empty());
        }
        let old = seq![txt('a')];
        assert(reads(e, x(), old));
        let after = written(e, x(), 1, new, true);
        assert(array_append(q, e, x(), values, after));
        lemma_written(e, 1, new, true, 0);
        assert(after(nth(x(), 1)) == txt('b'));
        assert(!array_append(q, e, x(), values, e)) by {
            if array_append(q, e, x(), values, e) {
                let old = choose|old: Seq<Value>|
                    {
                        &&& #[trigger] reads(e, x(), old)
                        &&& e == written(e, x(), old.len(), new, true)
                    };
                assert forall|i: nat| i < 1 implies there(e(#[trigger] nth(x(), i))) by {}
                lemma_reads(e, x(), old, 1);
                lemma_written(e, 1, new, true, 0);
            }
        }
    }

    proof fn a_filtered_array_keeps_its_order(q: Asked) {
        reveal_with_fuel(Seq::filter, 3);
        lemma_places(x());
        let e = two(txt('a'), txt('b'));
        lemma_two(txt('a'), txt('b'));
        let passes = |e: Event| e(x()) == txt('b');
        let items = seq![txt('a'), txt('b')];
        assert(txt('a') != txt('b')) by {
            assert(seq!['a'][0] != seq!['b'][0]);
        }
        assert(passing(e, items, x(), passes) =~= seq![txt('b')]) by {
            assert(items.drop_last() =~= seq![txt('a')]);
            assert(seq![txt('a')].drop_last() =~= Seq::<Value>::empty());
        }
        let after = written(e, y(), 0, passing(e, items, x(), passes), stays(q, x(), y()));
        assert(array_filter(q, e, x(), x(), passes, y(), after));
        assert(!array_filter(q, e, x(), x(), passes, x(), e)) by {
            if array_filter(q, e, x(), x(), passes, x(), e) {
                let got = choose|got: Seq<Value>|
                    {
                        let kept = passing(e, got, x(), passes);
                        &&& #[trigger] reads(e, x(), got)
                        &&& e == written(e, x(), 0, kept, false)
                    };
                assert(got == items);
                lemma_written(e, 0, passing(e, items, x(), passes), false, 0);
            }
        }
    }

    proof fn an_evaluated_array_holds_what_the_function_writes(q: Asked) {
        reveal_with_fuel(Seq::filter, 3);
        lemma_places(x());
        let e = two(txt('a'), txt('b'));
        lemma_two(txt('a'), txt('b'));
        // `y := x` where `x` is `b`; others are filtered out
        let body = |e: Event|
            if e(x()) == txt('b') {
                Some(set(e, y(), e(x())))
            } else {
                None
            };
        let items = seq![txt('a'), txt('b')];
        assert(txt('a') != txt('b')) by {
            assert(seq!['a'][0] != seq!['b'][0]);
        }
        let all = items.map_values(|v: Value| evaluated(e, x(), body, y(), v));
        let out = all.filter(|v: Value| there(v));
        assert(out =~= seq![txt('b')]) by {
            assert(all =~= seq![Value::Missing, txt('b')]);
            assert(all.drop_last() =~= seq![Value::Missing]);
            assert(seq![Value::Missing].drop_last() =~= Seq::<Value>::empty());
        }
        let after = written(e, y(), 0, out, stays(q, x(), y()));
        assert(array_eval(q, e, x(), x(), body, y(), after));
        assert(!array_eval(q, e, x(), x(), body, x(), e)) by {
            if array_eval(q, e, x(), x(), body, x(), e) {
                let got = choose|got: Seq<Value>|
                    {
                        &&& #[trigger] reads(e, x(), got)
                        &&& e == written(
                            e,
                            x(),
                            0,
                            got.map_values(|v: Value| evaluated(e, x(), body, x(), v)).filter(
                                |v: Value| there(v),
                            ),
                            false,
                        )
                    };
                assert(got == items);
                let all = items.map_values(|v: Value| evaluated(e, x(), body, x(), v));
                let out = all.filter(|v: Value| there(v));
                assert(out =~= seq![txt('b')]) by {
                    assert(all =~= seq![Value::Missing, txt('b')]);
                    assert(all.drop_last() =~= seq![Value::Missing]);
                    assert(seq![Value::Missing].drop_last() =~= Seq::<Value>::empty());
                }
                lemma_written(e, 0, out, false, 0);
            }
        }
    }

    #[verifier::spinoff_prover]
    proof fn an_array_of_texts_sorts_without_case(q: Asked)
        requires
            crate::told::second(q.env, "cql:sort_case"@),
            text_of(txt('b')) == seq!['b'],
            text_of(txt('A')) == seq!['A'],
    {
        reveal_with_fuel(opentide_semantics::value::texts, 3);
        lemma_places(x());
        let (b, a) = (txt('b'), txt('A'));
        let e = two(b, a);
        lemma_two(b, a);
        assert(folded(q, a) =~= seq!['a']);
        assert(folded(q, b) =~= seq!['b']);
        assert(stand(q, ReadAs::Text, true, false, false, a, b) is Before);
        assert(stand(q, ReadAs::Text, true, false, false, b, a) is After);
        let sorted = seq![a, b];
        let order = seq![1int, 0];
        assert(is_order(order, 2));
        assert(sorted =~= Seq::new(2, |i: int| seq![b, a][order[i]]));
        assert(arranged(q, sorted, false, false));
        let after = written(e, x(), 0, sorted, true);
        assert(array_sort(q, e, x(), false, false, x(), after));
        assert(!array_sort(q, e, x(), false, false, x(), e)) by {
            if array_sort(q, e, x(), false, false, x(), e) {
                let (items, order) = choose|items: Seq<Value>, order: Seq<int>|
                    {
                        let sorted = Seq::new(items.len(), |i: int| items[order[i]]);
                        &&& #[trigger] reads(e, x(), items)
                        &&& #[trigger] is_order(order, items.len())
                        &&& arranged(q, sorted, false, false)
                        &&& e == written(e, x(), 0, sorted, true)
                    };
                assert(items == seq![b, a]);
                let sorted = Seq::new(items.len(), |i: int| items[order[i]]);
                lemma_written(e, 0, sorted, true, 0);
                lemma_written(e, 0, sorted, true, 1);
                assert(sorted[0] == b && sorted[1] == a);
                assert(!(stand(
                    q,
                    ReadAs::Text,
                    true,
                    false,
                    false,
                    sorted[0],
                    sorted[1],
                ) is After));
            }
        }
    }

    proof fn the_flags_of_four(q: Asked)
        requires
            text_of(txt('4')) == seq!['4'],
    {
        reveal_with_fuel(leading, 3);
        reveal_with_fuel(digits_value, 3);
        reveal_with_fuel(two_to, 3);
        reveal_with_fuel(assign_all, 3);
        assert(seq!['4'].skip(1) =~= Seq::<char>::empty());
        assert(seq!['4'].drop_last() =~= Seq::<char>::empty());
        assert(whole(seq!['4']) == Some(4int));
        let e = one_field(x(), txt('4'));
        let output = seq![(1nat, seq!['e']), (2nat, seq!['w'])];
        let set_to = output.map_values(
            |o: (nat, Text)|
                (
                    o.1,
                    if bit(4, o.0) {
                        Value::Str("true"@)
                    } else if false {
                        Value::Missing
                    } else {
                        Value::Str("false"@)
                    },
                ),
        );
        let after = assign_all(e, set_to);
        assert(extract_flags(q, e, x(), output, false, after));
        assert(set_to.drop_last() =~= seq![set_to[0]]);
        assert(seq![set_to[0]].drop_last() =~= Seq::<(Text, Value)>::empty());
        assert(two_to(0) == 1 && two_to(1) == 2);
        assert(two_to(2) == 4);
        assert((4int / two_to(1) as int) % 2 == 0) by (nonlinear_arith)
            requires
                two_to(1) == 2,
        ;
        assert((4int / two_to(2) as int) % 2 == 1) by (nonlinear_arith)
            requires
                two_to(2) == 4,
        ;
        assert(!bit(4, 1));
        assert(bit(4, 2));
        assert(seq!['e'] != seq!['w']) by {
            assert(seq!['e'][0] != seq!['w'][0]);
        }
        assert(after(seq!['e']) == Value::Str("false"@));
        assert(after(seq!['w']) == Value::Str("true"@));
        assert(seq!['e'] != x()) by {
            assert(seq!['e'][0] != x()[0]);
        }
        assert(!extract_flags(q, e, x(), output, false, e));
    }

    proof fn no_flag_is_set_in_zero(q: Asked)
        requires
            text_of(txt('0')) == seq!['0'],
    {
        reveal_with_fuel(leading, 3);
        reveal_with_fuel(digits_value, 3);
        assert(seq!['0'].skip(1) =~= Seq::<char>::empty());
        assert(seq!['0'].drop_last() =~= Seq::<char>::empty());
        assert(whole(seq!['0']) == Some(0int));
        let names = seq![(0nat, seq!['n'])];
        let all = Seq::new(64, |i: int| i);
        let holds = |i: int| bit(0, i as nat) && named(names, i);
        assert(set_flags(0, names) =~= Seq::<Text>::empty()) by {
            if all.filter(holds).len() > 0 {
                all.lemma_filter_pred(holds, 0);
                let i = all.filter(holds)[0];
                lemma_two_to(i as nat);
                assert(0int / two_to(i as nat) as int == 0) by (nonlinear_arith)
                    requires
                        two_to(i as nat) > 0,
                ;
            }
        }
        lemma_places(y());
        let e = set(one_field(x(), txt('0')), nth(y(), 0), txt('o'));
        assert(x() != nth(y(), 0)) by {
            assert(nth(y(), 0).len() == 4);
        }
        let after = written(e, y(), 0, texts_as_values(set_flags(0, names)), false);
        assert(extract_flags_as_array(q, e, x(), names, y(), after));
        assert(after(nth(y(), 0)) == Value::Missing) by {
            assert(texts_as_values(set_flags(0, names)).len() == 0);
        }
        assert(!extract_flags_as_array(q, e, x(), names, y(), e));
        reveal_with_fuel(joined, 2);
        let text = set(e, y(), Value::Str(Seq::empty()));
        assert(extract_flags_as_string(q, e, x(), names, seq![' '], y(), text));
        assert(!extract_flags_as_string(q, e, x(), names, seq![' '], y(), e)) by {
            assert(y() != nth(y(), 0));
            assert(x() != y()) by {
                assert(x()[0] != y()[0]);
            }
            assert(e(y()) == Value::Missing);
            assert(text(y()) != e(y()));
        }
    }

    proof fn columns_the_text_does_not_reach_are_left(q: Asked) {
        reveal_with_fuel(assign_all, 3);
        assert(x() != y()) by {
            assert(x()[0] != y()[0]);
        }
        let e = one_field(y(), txt('o'));
        let columns = seq![x(), y()];
        let parts = seq![seq!['1']];
        let made = columns_set(e, columns, parts, false);
        let pairs = seq![(x(), txt('1'))];
        assert(Seq::new(
            fewer(columns.len(), parts.len()),
            |i: int| (columns[i], Value::Str(parts[i])),
        ) =~= pairs);
        assert(pairs.drop_last() =~= Seq::<(Text, Value)>::empty());
        assert(made =~= assign_all(e, pairs)) by {
            assert(Seq::new(
                fewer(columns.len(), parts.len()),
                |i: int|
                    (
                        columns[i],
                        if false && parts[i].len() == 0 {
                            Value::Missing
                        } else {
                            Value::Str(parts[i])
                        },
                    ),
            ) =~= pairs);
        }
        assert(parse_fixed_width(q, e, columns, parts)(x()) == txt('1'));
        assert(parse_fixed_width(q, e, columns, parts)(y()) == txt('o'));
        let read = |e: Event| Some(parts);
        let of = |e: Event|
            match read(e) {
                Some(parts) => Some(seq![columns_set(e, columns, parts, false)]),
                None => None::<Events>,
            };
        lemma_one_event(e, of, seq![made]);
        assert(parse_csv(q, seq![e], read, columns, false, seq![made]));
        assert(!parse_csv(q, seq![e], read, columns, false, seq![e])) by {
            if parse_csv(q, seq![e], read, columns, false, seq![e]) {
                assert(seq![e][0] == seq![made][0]);
                assert(made(x()) != e(x()));
            }
        }
    }

    proof fn a_null_of_json_is_the_text_null(q: Asked) {
        reveal_with_fuel(assign_all, 2);
        let members = seq![(x(), Value::Missing)];
        let read = |e: Event| Some(members);
        let null = Value::Str("null"@);
        let empty = Seq::<char>::empty();
        let made = json_set(none(), members, empty, Nulls::Keep, false, true);
        assert(made(x()) == null) by {
            assert(empty + x() =~= x());
            let pairs = members.map_values(
                |m: (Text, Value)|
                    {
                        let name = empty + m.0;
                        let own = name.len() > 0 && name[0] == '@' && there(none()(name));
                        (
                            name,
                            if own && !true {
                                Value::Missing
                            } else {
                                json_value(m.1, Nulls::Keep, false)
                            },
                        )
                    },
            );
            assert(pairs =~= seq![(x(), null)]);
            assert(pairs.drop_last() =~= Seq::<(Text, Value)>::empty());
        }
        lemma_one_event(none(), json_of(read, empty, Nulls::Keep, false, true), seq![made]);
        assert(parse_json(q, seq![none()], read, empty, Nulls::Keep, false, seq![made]));
        assert(!parse_json(q, seq![none()], read, empty, Nulls::Keep, false, seq![none()])) by {
            if parse_json(q, seq![none()], read, empty, Nulls::Keep, false, seq![none()]) {
                let replaces = choose|replaces: bool|
                    each_or_none(
                        seq![none()],
                        #[trigger] json_of(read, empty, Nulls::Keep, false, replaces),
                        seq![none()],
                    );
                let got = json_set(none(), members, empty, Nulls::Keep, false, replaces);
                lemma_one_event(
                    none(),
                    json_of(read, empty, Nulls::Keep, false, replaces),
                    seq![got],
                );
                assert(seq![none()][0] == seq![got][0]);
                assert(got(x()) == null) by {
                    assert(empty + x() =~= x());
                    let pairs = members.map_values(
                        |m: (Text, Value)|
                            {
                                let name = empty + m.0;
                                let own = name.len() > 0 && name[0] == '@' && there(none()(name));
                                (
                                    name,
                                    if own && !replaces {
                                        Value::Missing
                                    } else {
                                        json_value(m.1, Nulls::Keep, false)
                                    },
                                )
                            },
                    );
                    assert(pairs =~= seq![(x(), null)]);
                    assert(pairs.drop_last() =~= Seq::<(Text, Value)>::empty());
                }
            }
        }
    }

    proof fn the_last_of_a_repeated_key_wins(q: Asked) {
        reveal_with_fuel(assign_all, 3);
        reveal_with_fuel(Seq::filter, 3);
        let pairs = seq![(x(), seq!['1']), (x(), seq!['2'])];
        let empty = Seq::<char>::empty();
        let keep = |p: (Text, Text)| !(false && p.1.len() == 0);
        assert(pairs.filter(keep) =~= pairs) by {
            assert(pairs.drop_last() =~= seq![pairs[0]]);
            assert(seq![pairs[0]].drop_last() =~= Seq::<(Text, Text)>::empty());
        }
        let kept = pairs.filter(keep).map_values(
            |p: (Text, Text)| (kv_name(empty, p.0), Value::Str(p.1)),
        );
        assert(kept =~= seq![(x(), txt('1')), (x(), txt('2'))]);
        assert(kept.drop_last() =~= seq![(x(), txt('1'))]);
        assert(seq![(x(), txt('1'))].drop_last() =~= Seq::<(Text, Value)>::empty());
        let made = kv_set(none(), pairs, empty, false, false, false);
        assert(made(x()) == txt('2'));
        // a field that the event has stays
        assert(kv_set(one_field(x(), txt('o')), pairs, empty, false, false, false)(x()) == txt(
            'o',
        ));
        let read = |e: Event| pairs;
        let of = |e: Event|
            if read(e).len() == 0 {
                None::<Events>
            } else {
                Some(seq![kv_set(e, read(e), empty, false, false, false)])
            };
        lemma_one_event(none(), of, seq![made]);
        assert(kv_parse(q, seq![none()], read, empty, false, false, false, seq![made]));
        assert(!kv_parse(q, seq![none()], read, empty, false, false, false, seq![none()])) by {
            if kv_parse(q, seq![none()], read, empty, false, false, false, seq![none()]) {
                assert(seq![none()][0] == seq![made][0]);
            }
        }
    }

}

} // verus!
