//! What a condition and a value of a YARA-L query mean, apart from their
//! lowering: the answers of the profile (`data/catalogs/yaral/mir/*.toml`) and
//! of Google's pages (`docs.cloud.google.com/chronicle/docs/`) as definitions.
//!
//! [`holds`] says whether a condition holds and [`value`] what an expression is,
//! of an [`asked::Asked`]. Both are total. A part that no page gives a meaning
//! is the module's box, which is told what the part reads and its text.
//!
//! [`told`] is this meaning's claim of all that the vendor's answer for such a
//! part can depend on, for one event and one copy of it: what the box is told,
//! in the order the query writes it. It is trusted, as the rest of the meaning
//! is, and held to Google's pages by review. Telling more than the answer
//! depends on is sound; telling less is not.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, divide, modulo};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, read_time, second};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, Text, Value, column, in_order, key, keys, one, rank,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Quotient, Whole};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Kind, Least, Operator, Part, Path, Sign, Within};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use asked::{Asked, From, Root, Seen, Step, Typing};
#[cfg(verus_keep_ghost)]
use fields::{
    column_value, dotted, elements, field_key, field_value, grouped_list, grouped_names, is_list,
    item, keyed, looked, name_steps, named, path_type, record, root_of, rootless, seen, start,
    stepped, steps_of, whole, zero,
};
#[cfg(verus_keep_ghost)]
use functions::{call_value, found_in, group, letter_case, text_of};

#[cfg(verus_keep_ghost)]
use super::parts::children;

pub mod asked;
pub mod facts;
pub mod fields;
pub mod functions;
pub mod stages;

verus! {

/// How deep a part may be in a condition or a value: a limit of ours, not the
/// vendor's. What is deeper is a box.
pub open spec fn depth_limit() -> nat {
    10
}

/// The most terms above one another in arithmetic, a limit of ours too.
pub open spec fn height_limit() -> nat {
    22
}

/// The text of the query at a place, which a box is told.
pub uninterp spec fn source_at(query: Text, at: ByteSpan) -> Text;

/// What a variable that is no event holds.
pub open spec fn held(q: Asked, name: Text) -> Value {
    if q.held.dom().contains(name) {
        q.held[name]
    } else {
        Value::Missing
    }
}

/// What `#name` is.
pub open spec fn counted(q: Asked, name: Text) -> Value {
    if q.counts.dom().contains(name) {
        q.counts[name]
    } else {
        Value::Missing
    }
}

/// Whether `$name` holds as a test: "`$var` // equivalent to `#var > 0`"
/// (condition syntax) where it is counted; for an event variable, whether there
/// is an event; else whether it is `true`.
pub open spec fn exists_named(q: Asked, name: Text) -> bool {
    if q.counts.dom().contains(name) {
        match one(q.counts[name]) {
            Value::Int(n) => n > 0,
            _ => false,
        }
    } else if q.of.dom().contains(name) {
        q.of[name].there
    } else {
        one(held(q, name)) == Value::Bool(true)
    }
}

/// The value of the first repeated field on the steps, as the event has it,
/// with all it holds: not one copy's element. The steps before it are read as
/// [`fields::reached`] reads them. `None` where no step is a repeated field.
pub open spec fn outer_at(of: Typing, value: Value, before: Text, steps: Seq<Step>) -> Option<Value>
    decreases steps.len(),
{
    if steps.len() == 0 {
        None
    } else {
        let (next, repeated) = stepped(of, steps[0]);
        let rest = steps.skip(1);
        match steps[0] {
            Step::Name(name) => {
                let full = dotted(before, name);
                if repeated {
                    Some(looked(value, full))
                } else {
                    outer_at(next, value, full, rest)
                }
            },
            Step::Key(key) => outer_at(next, keyed(looked(value, before), key), Seq::empty(), rest),
            Step::Place(at) => outer_at(
                next,
                item(elements(looked(value, before)), at),
                Seq::empty(),
                rest,
            ),
        }
    }
}

/// The steps of a source's path in an event: its outermost list, as
/// [`outer_at`] says.
pub open spec fn outer_in(of: Seen, root: Root, steps: Seq<Step>) -> Option<Value> {
    outer_at(start(root), record(of), Seq::empty(), steps)
}

/// What a box is told of a path whose list the vendor takes as one value:
/// under `any` or `all`, or as an argument of a function of arrays. "Expressions
/// on repeated fields which use any or all operate on the list in
/// event_original" and "the element list is the same for each event copy"
/// (repeated fields): so it is the list of the event and not of the copy. For a
/// function of arrays, a path below two repeated fields is every element of
/// each: "If multiple repeated fields are along the path, returns the total
/// number of repeated field elements", `arrays.length($e.intermediary.ip) = 3`
/// (functions, arrays.length), which [`given`] says. For `any` and `all` the
/// repeated-fields page does not say it (`$e.about.ip`: each `ip` of each
/// `about`, or one for each `about`, with the zero value where an `about` has
/// none, as its table of copies of `event_repeated_message` has; a function's
/// page does not settle what an operator of the language goes over): that is a
/// box ([`nested`]). The outermost list, with all it holds, is what each reading
/// is made of, so a box is told it. A stage's column is its own list; a path with no
/// repeated field is its value.
pub open spec fn outer_list(q: Asked, path: Path) -> Value {
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    if of.from is Stage {
        looked(record(of), named(steps))
    } else {
        match outer_in(of, root_of(of.from, steps), rootless(steps)) {
            Some(list) => list,
            None => field_value(q, path),
        }
    }
}

/// What a box is told of one field of a grouped field of a search, whose fields
/// stand without a variable: its outermost list, or its list where it has no
/// repeated field.
pub open spec fn outer_grouped(q: Asked, name: Text) -> Value {
    match outer_in(seen(q, Seq::empty()), Root::Udm, name_steps(name)) {
        Some(list) => list,
        None => Value::List(grouped_list(q, name)),
    }
}

/// What a box is told of a field. Of a group, what `match` names is the
/// group's value. A path with a key whose escape no page has is read by one of
/// its two texts, which the path does not keep both of: the box is told the
/// whole event and the copy too ([`told_event`]). A field without a variable
/// beside event variables is the profile's box "bare field beside an event
/// variable", whose event no page says: it is told the event and copy of each
/// event variable ([`told_events`]).
pub open spec fn told_field(q: Asked, path: Path) -> Seq<Value> {
    if q.grouped && q.fields.dom().contains(field_key(path)) {
        seq![q.fields[field_key(path)]]
    } else if bare_beside_events(q, path) {
        seq![field_value(q, path), Value::Map(told_events(q))]
    } else if !path.known {
        seq![field_value(q, path), told_event(q, path.of@)]
    } else {
        seq![field_value(q, path)]
    }
}

/// What a box is told of `$name` and `#name`: all that [`exists_named`] reads,
/// as each of them is a test too ("`$var` // equivalent to `#var > 0`",
/// condition syntax): what the variable holds, its count, and whether its event
/// is there.
pub open spec fn told_named(q: Asked, name: Text) -> Seq<Value> {
    seq![held(q, name), counted(q, name), Value::Bool(seen(q, name).there)]
}

/// Whether a name is an event variable of the query here: of events, of the
/// entity graph or of detections.
pub open spec fn is_event_variable(q: Asked, name: Text) -> bool {
    name.len() > 0 && q.of.dom().contains(name) && (q.of[name].from is Events
        || q.of[name].from is Graph || q.of[name].from is Detections)
}

/// The names down to a repeated field of a copy, as one text: they are names
/// of fields, which have no dot.
pub open spec fn copy_name(names: Seq<Text>) -> Text {
    opentide_semantics::text::joined(names, seq!['.'])
}

/// Whether a record says which element a copy has of each repeated field: the
/// names down to the field, dotted, with the element's place, each once in
/// ascending order.
pub open spec fn lists_copy(copy: Map<Seq<Text>, nat>, r: Record) -> bool {
    &&& in_order(r)
    &&& forall|names: Seq<Text>| #[trigger]
        copy.dom().contains(names) ==> exists|i: int|
            0 <= i < r.len() && r[i] == (copy_name(names), Value::Int(copy[names] as int))
    &&& forall|i: int| 0 <= i < r.len() ==> copy_entry(copy, #[trigger] r[i])
}

/// Whether an entry says the element of one repeated field of a copy.
pub open spec fn copy_entry(copy: Map<Seq<Text>, nat>, entry: (Text, Value)) -> bool {
    exists|names: Seq<Text>| #[trigger]
        copy.dom().contains(names) && entry == (copy_name(names), Value::Int(copy[names] as int))
}

/// Which element a copy has of each repeated field, as a record ([`lists_copy`]).
pub open spec fn copy_record(copy: Map<Seq<Text>, nat>) -> Record {
    choose|r: Record| lists_copy(copy, r)
}

/// What the vendor may read a field of: the event of a variable, and the copy
/// of it that is looked at.
pub open spec fn told_event(q: Asked, name: Text) -> Value {
    Value::List(seq![record(seen(q, name)), Value::Map(copy_record(seen(q, name).copy))])
}

/// Whether a record has the event and copy of each event variable here, by its
/// name, each once in ascending order.
pub open spec fn lists_events(q: Asked, r: Record) -> bool {
    &&& in_order(r)
    &&& forall|name: Text| #[trigger]
        is_event_variable(q, name) ==> exists|i: int|
            0 <= i < r.len() && r[i] == (name, told_event(q, name))
    &&& forall|i: int|
        0 <= i < r.len() ==> is_event_variable(q, (#[trigger] r[i]).0) && r[i].1 == told_event(
            q,
            r[i].0,
        )
}

/// The event and copy of each event variable here ([`lists_events`]).
pub open spec fn told_events(q: Asked) -> Record {
    choose|r: Record| lists_events(q, r)
}

/// What a box is told of `window_start` or `window_end`: the group's bound.
pub open spec fn told_bound(q: Asked, start: bool) -> Value {
    match q.bounds {
        Some((first, last)) => if start {
            first
        } else {
            last
        },
        None => Value::Missing,
    }
}

/// What a box is told of an argument of a call: what the argument reads, and
/// of a field that a function of arrays takes as a list, that list
/// ([`outer_list`]).
pub open spec fn told_argument(q: Asked, call: Call, of: Part) -> Seq<Value>
    decreases of, 2nat,
{
    match of.is {
        Kind::Field(path) => if "arrays."@.is_prefix_of(call.name@) && is_list(q, path)
            && !q.totals.dom().contains(of.at) {
            seq![outer_list(q, path)]
        } else {
            told(q, of)
        },
        _ => told(q, of),
    }
}

/// What a box is told of each argument of a call, in their order; nothing of
/// `*`.
pub open spec fn told_arguments(q: Asked, call: Call) -> Seq<Seq<Value>>
    decreases call, 3nat,
{
    Seq::new(
        call.args@.len(),
        |i: int|
            if 0 <= i < call.args@.len() {
                match call.args@[i].value {
                    Some(of) => told_argument(q, call, of),
                    None => Seq::empty(),
                }
            } else {
                Seq::empty()
            },
    )
}

/// What a part reads, for a box: all that the vendor's answer for the part can
/// depend on, in the order written (see the module's text). That is:
/// - an aggregate (where the query writes one of an outcome): the group's value
///   of it;
/// - a field: the copy's value, or the group's where `match` names it
///   ([`told_field`]); a column of a data table: the value in the row that is
///   looked at; a variable, `#name`, `window_start` and `window_end`: their
///   values;
/// - `any` and `all` of a field: its list ([`outer_list`]), of a variable: its
///   value;
/// - an argument of a function of arrays that is a repeated field: its list
///   ([`told_argument`]); `group(..)`: the value of the group that this copy
///   has, which its fields' values do not say;
/// - a grouped field of a search: the lists of each of its fields;
/// - the parts of anything else, in their order.
///
/// The column that `in` looks in is not told: "Column-based: Value must exist
/// ANYWHERE in the column", "Column-based `in` checks evaluate each column
/// independently across the entire data table" (data tables), so it is the
/// same for every event, as a reference list is. A column on the left of `in`
/// is a value of the row that is looked at, as on either side of `=`
/// ("Row-based ... All conditions must match within the SAME row").
pub open spec fn told(q: Asked, part: Part) -> Seq<Value>
    decreases part, 1nat,
{
    if q.totals.dom().contains(part.at) {
        seq![q.totals[part.at]]
    } else {
        match part.is {
            Kind::Field(path) => told_field(q, path),
            Kind::Column(table, name) => seq![column_value(q, table@, name@)],
            Kind::Variable(name) => told_named(q, name@),
            Kind::Count(name) => told_named(q, name@),
            Kind::Bound(start) => seq![told_bound(q, start)],
            Kind::Word(_) => match grouped_side(q, part) {
                Some(names) => seq![
                    Value::List(Seq::new(names.len(), |i: int| outer_grouped(q, names[i]))),
                ],
                None => Seq::empty(),
            },
            Kind::Each(_, of) => match of.is {
                Kind::Field(path) => seq![outer_list(q, path)],
                _ => told(q, *of),
            },
            Kind::And(parts) | Kind::Or(parts) | Kind::Of(_, parts) | Kind::If(parts) => told_list(
                q,
                parts@,
            ),
            Kind::Array(parts) | Kind::Broken(parts) => told_list(q, parts@),
            Kind::Deep(parts, _) => told_deep(q, parts@),
            Kind::Not(of) => told(q, *of),
            Kind::Minus(of) => told(q, *of),
            Kind::Compare(a, _, b, _) => told(q, *a) + told(q, *b),
            Kind::In(a, _, _, _) => told(q, *a),
            Kind::Math(first, rest) => told(q, *first) + Seq::new(
                rest@.len(),
                |i: int|
                    if 0 <= i < rest@.len() {
                        told(q, rest@[i].1)
                    } else {
                        Seq::empty()
                    },
            ).flatten(),
            Kind::Call(call) => if call.name@ == "group"@ {
                seq![group(q, call)]
            } else {
                told_arguments(q, call).flatten()
            },
            Kind::Write(write) => Seq::new(
                write.args@.len(),
                |i: int|
                    if 0 <= i < write.args@.len() {
                        match write.args@[i].value {
                            Some(of) => told(q, of),
                            None => Seq::empty(),
                        }
                    } else {
                        Seq::empty()
                    },
            ).flatten(),
            _ => Seq::empty(),
        }
    }
}

/// What each of several parts reads, in their order.
pub open spec fn told_list(q: Asked, parts: Seq<Part>) -> Seq<Value>
    decreases parts, 0nat,
{
    Seq::new(
        parts.len(),
        |i: int|
            if 0 <= i < parts.len() {
                told(q, parts[i])
            } else {
                Seq::empty()
            },
    ).flatten()
}

/// What a field among the parts of a deep expression is told besides its
/// value: its list where it has one. The reader lists a call there without its
/// arguments ([`Kind::Deep`]), so whether a function of arrays takes the field
/// is not known: both are told.
pub open spec fn told_besides(q: Asked, part: Part) -> Seq<Value> {
    match part.is {
        Kind::Field(path) => if is_list(q, path) && !q.totals.dom().contains(part.at) {
            seq![outer_list(q, path)]
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// What the parts of a deep expression read, in their order.
pub open spec fn told_deep(q: Asked, parts: Seq<Part>) -> Seq<Value>
    decreases parts, 0nat,
{
    Seq::new(
        parts.len(),
        |i: int|
            if 0 <= i < parts.len() {
                told(q, parts[i]) + told_besides(q, parts[i])
            } else {
                Seq::empty()
            },
    ).flatten()
}

/// A box of the module's for a part, by its name: the vendor's own answer,
/// told what the part reads and then its text.
pub open spec fn boxed_as(q: Asked, name: Text, part: Part) -> Value {
    (q.said)(name, told(q, part).push(Value::Str(source_at(q.query, part.at))))
}

/// The module's box for a part that has no meaning here.
pub open spec fn boxed(q: Asked, part: Part) -> Value {
    boxed_as(q, "yaral"@, part)
}

/// Whether a box for a part answers that it holds.
pub open spec fn box_holds(q: Asked, part: Part) -> bool {
    one(boxed(q, part)) == Value::Bool(true)
}

/// A box of a part that stands in a test which `any` or `all` goes over, at
/// one element of the list: "`any` - If *any* element of the repeated field
/// satisfies the condition, the event as a whole satisfies the condition"
/// (repeated fields), so the vendor asks the part once for each element, and
/// its answer can depend on that element. The box is told it after what the
/// part reads, and before the text. With no element it is [`boxed_as`].
pub open spec fn boxed_as_at(q: Asked, name: Text, part: Part, bound: Option<Value>) -> Value {
    match bound {
        Some(element) => (q.said)(
            name,
            told(q, part).push(element).push(Value::Str(source_at(q.query, part.at))),
        ),
        None => boxed_as(q, name, part),
    }
}

/// The module's box for a part, at the element of `any` or `all` around it.
pub open spec fn boxed_at(q: Asked, part: Part, bound: Option<Value>) -> Value {
    boxed_as_at(q, "yaral"@, part, bound)
}

/// Whether that box answers that the part holds.
pub open spec fn box_holds_at(q: Asked, part: Part, bound: Option<Value>) -> bool {
    one(boxed_at(q, part, bound)) == Value::Bool(true)
}

/// Whether a part is a test by its kind.
pub open spec fn is_boolean(kind: Kind) -> bool {
    kind is And || kind is Or || kind is Not || kind is Compare || kind is In || kind is Of
}

/// The `any` and `all` in an expression, up to the next test inside it.
pub open spec fn eaches(part: Part) -> Seq<Part>
    decreases part,
{
    match part.is {
        Kind::Each(_, _) => seq![part],
        Kind::Call(call) => Seq::new(
            call.args@.len(),
            |i: int|
                if 0 <= i < call.args@.len() {
                    match call.args@[i].value {
                        Some(of) => eaches(of),
                        None => Seq::empty(),
                    }
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Math(first, rest) => eaches(*first) + Seq::new(
            rest@.len(),
            |i: int|
                if 0 <= i < rest@.len() {
                    eaches(rest@[i].1)
                } else {
                    Seq::empty()
                },
        ).flatten(),
        Kind::Minus(of) => eaches(*of),
        Kind::Array(parts) => eaches_list(parts@),
        _ => Seq::empty(),
    }
}

/// The `any` and `all` of several parts, in their order.
pub open spec fn eaches_list(parts: Seq<Part>) -> Seq<Part>
    decreases parts,
{
    Seq::new(
        parts.len(),
        |i: int|
            if 0 <= i < parts.len() {
                eaches(parts[i])
            } else {
                Seq::empty()
            },
    ).flatten()
}

/// The `any` and `all` of one test.
pub open spec fn eaches_of(test: Part) -> Seq<Part> {
    match test.is {
        Kind::Compare(a, _, b, _) => eaches(*a) + eaches(*b),
        Kind::In(a, _, _, _) => eaches(*a),
        _ => eaches(test),
    }
}

/// How many repeated fields are on the steps.
pub open spec fn levels(of: Typing, steps: Seq<Step>) -> nat
    decreases steps.len(),
{
    if steps.len() == 0 {
        0
    } else {
        (if stepped(of, steps[0]).1 {
            1nat
        } else {
            0nat
        }) + levels(stepped(of, steps[0]).0, steps.skip(1))
    }
}

/// Whether a path goes through two repeated fields or more. No page says what
/// `any` and `all` of such a path go over (see [`outer_list`]): one of them
/// there is the module's box.
pub open spec fn nested(q: Asked, path: Path) -> bool {
    let of = seen(q, path.of@);
    let steps = steps_of(path);
    !(of.from is Stage) && levels(start(root_of(of.from, steps)), rootless(steps)) >= 2
}

/// The list that `any` or `all` of a path goes over. "No page says what `any`
/// and `all` give on a repeated field with no element" (profile, open
/// `empty_list`): the list is empty, or has the field's zero value.
pub open spec fn each_list(q: Asked, path: Path) -> Seq<Value> {
    let list = whole(q, path);
    if list.len() == 0 && crate::told::second(q.env, "yaral:empty_list"@) {
        seq![zero(q, path_type(q, path))]
    } else {
        list
    }
}

/// The type that the schema or the query gives an expression. An `if` has that of
/// what it gives: "The THEN_CLAUSE and ELSE_CLAUSE must be the same data type" (outcome
/// syntax). The page goes on: "We support integers, floats, and strings", so an enum that
/// it gives may be one or its name. No theorem speaks of that (`compare::known_alike`).
pub open spec fn typing(q: Asked, part: Part) -> Typing
    decreases part,
{
    match part.is {
        Kind::Field(path) => path_type(q, path),
        Kind::Each(_, of) => match of.is {
            Kind::Field(path) => path_type(q, path),
            _ => Typing::Unknown,
        },
        Kind::Variable(name) => if q.typed.dom().contains(name@) {
            q.typed[name@]
        } else {
            Typing::Unknown
        },
        Kind::If(parts) => if parts@.len() > 1 {
            typing(q, parts@[1])
        } else {
            Typing::Unknown
        },
        _ => Typing::Unknown,
    }
}

/// The letter case that a comparison of two sides goes by: "`nocase` ignores case
/// in a string or regular expression comparison and not in an enum comparison"
/// (profile). Google's page says that it "cannot be used" there; what a query that
/// has it does is on no page, and it is read as if it were not written. A search ignores
/// case by its own setting (profile, "letter case"). See
/// [`letter_case`].
pub open spec fn case_of_sides(q: Asked, nocase: bool, a: Typing, b: Typing) -> Case {
    if a is Enum || b is Enum {
        Case::Exact
    } else {
        letter_case(q, nocase)
    }
}

/// `=` of two values: the whole value (profile, "words"). What is missing equals
/// nothing. Texts are folded by the case given: a written `nocase` wins over a
/// search's setting ([`letter_case`]).
pub open spec fn equal(a: Value, b: Value, case: Case) -> bool {
    let (a, b) = (one(a), one(b));
    if a is Missing || b is Missing {
        false
    } else if a is Str && b is Str {
        fold(case, a->Str_0) == fold(case, b->Str_0)
    } else {
        key(a) == key(b)
    }
}

/// [`equal`] of two sides; `enums` where the schema makes both enums. An enum
/// that an event does not have is the value whose number is 0, also where the
/// page names none for it (only `EntityType`): that value has no name here, so
/// it is missing, and two of them are the same number. The zero of another enum
/// has a name, and the two compare as different values.
pub open spec fn same(enums: bool, a: Value, b: Value, case: Case) -> bool {
    enums && one(a) is Missing && one(b) is Missing || equal(a, b, case)
}

/// `<`, `<=`, `>` and `>=` of two values of one kind; no other two stand in an
/// order.
pub open spec fn ordered(a: Value, b: Value, sign: Sign) -> bool {
    let (x, y) = (key(one(a)), key(one(b)));
    !(one(a) is Missing) && !(one(b) is Missing) && rank(x) == rank(y) && match sign {
        Sign::Lt => keys(x, y) is Before,
        Sign::Le => !(keys(x, y) is After),
        Sign::Gt => keys(x, y) is After,
        Sign::Ge => !(keys(x, y) is Before),
        _ => false,
    }
}

/// A text beside a window's bound, as the time it is: "bounds of a stage's
/// window are seconds". The offset may be written `+00`.
pub open spec fn instant(bound: Value, text: Value) -> Value {
    match text {
        Value::Str(written) => {
            let full = if written.len() > 3 && written.skip(written.len() - 3) == "+00"@ {
                written + ":00"@
            } else {
                written
            };
            match read_time(full) {
                Some(at) => if bound is Int {
                    Value::Int(at / second())
                } else {
                    Value::Time(at)
                },
                None => text,
            }
        },
        _ => text,
    }
}

/// What a row of a list or of a data table has in a column: a column that is null
/// is one the row lacks.
pub open spec fn cell(row: Record, name: Text) -> Value {
    one(column(Value::Map(stored(row)), name))
}

/// Whether a value is in one value of a list, as `in` compares.
///
/// No page says what a pattern is in a row that has no text there. It is read as no
/// pattern, by which nothing is found; an empty text is the empty pattern, which is
/// found in every text. Nor does a page say how a cell with several values, of a
/// column that is "repeated" (data tables), is compared: that is not decided here,
/// and the proof leaves such a table out (`lists::list_ready`).
pub open spec fn member(within: Within, value: Value, of: Value, case: Case) -> bool {
    match within {
        Within::Plain => equal(value, of, case),
        Within::Regex => one(of) matches Value::Str(pattern) && found_in(pattern, value, case),
        Within::Cidr => in_network(value, of) == Truth::True,
    }
}

/// The open value of the type of one column of a data table. "When comparing
/// columns in data tables that are CIDR or regular expression data types, the
/// cidr and regex keywords are optional" (data tables): the vendor goes by each
/// column's own type, so each column has its own answer, and two `in` of one
/// column share it.
pub open spec fn column_type(table: Text, column: Text) -> Text {
    "yaral:column_type:"@ + table + seq!['.'] + column
}

/// How `in` compares with a column of a data table: "`in` tests a column of a
/// data table for equality, or as networks or patterns where the table gives
/// the column that type, which the query does not say" (profile, open
/// `column_type`, one for each column: [`column_type`]).
pub open spec fn column_within(q: Asked, within: Within, table: Text, column: Text) -> Within {
    if within == Within::Plain {
        if (q.env.opened)(column_type(table, column)).nth == 1 {
            Within::Cidr
        } else if (q.env.opened)(column_type(table, column)).nth == 2 {
            Within::Regex
        } else {
            Within::Plain
        }
    } else {
        within
    }
}

/// Whether a value is in a list or in a column: in one of their values.
pub open spec fn found_among(
    q: Asked,
    within: Within,
    value: Value,
    among: Kind,
    case: Case,
) -> Option<bool> {
    match among {
        Kind::List(name) => Some(
            exists|i: int|
                0 <= i < (q.env.references)(name@).len() && member(
                    within,
                    value,
                    cell(#[trigger] (q.env.references)(name@)[i], "value"@),
                    case,
                ),
        ),
        Kind::Column(table, column) => Some(
            exists|i: int|
                0 <= i < (q.env.references)(table@).len() && member(
                    column_within(q, within, table@, column@),
                    value,
                    cell(#[trigger] (q.env.references)(table@)[i], column@),
                    case,
                ),
        ),
        _ => None,
    }
}

/// The fields of a side that is a grouped field of a search.
pub open spec fn grouped_side(q: Asked, part: Part) -> Option<Seq<Text>> {
    match part.is {
        Kind::Word(name) => if q.search {
            grouped_names(name@)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a part is the empty text.
pub open spec fn is_empty_text(part: Part) -> bool {
    part.is matches Kind::Text(texts) && texts@.len() == 1 && texts@[0]@.len() == 0
}

/// Whether some value of some field of a grouped field equals a value, or a
/// pattern is found in it.
pub open spec fn grouped_holds(
    q: Asked,
    names: Seq<Text>,
    other: Value,
    pattern: bool,
    case: Case,
) -> bool {
    exists|i: int, j: int|
        0 <= i < names.len() && 0 <= j < grouped_list(q, names[i]).len() && if pattern {
            found_in(text_of(other), #[trigger] grouped_list(q, names[i])[j], case)
        } else {
            equal(grouped_list(q, names[i])[j], other, case)
        }
}

/// Whether a path stands without a variable where the query has event variables:
/// the profile's box "bare field beside an event variable".
pub open spec fn bare_beside_events(q: Asked, path: Path) -> bool {
    path.of@.len() == 0 && exists|name: Text| #[trigger]
        q.of.dom().contains(name) && name.len() > 0 && (q.of[name].from is Events
            || q.of[name].from is Graph || q.of[name].from is Detections)
}

/// What a field is here: of a group, what `match` names; of an event, what its
/// copy has.
pub open spec fn field_here(q: Asked, path: Path, part: Part) -> Value {
    if q.grouped {
        if q.fields.dom().contains(field_key(path)) {
            q.fields[field_key(path)]
        } else {
            boxed_as(q, "yaral.grouped_field"@, part)
        }
    } else if bare_beside_events(q, path) || !path.known {
        boxed(q, part)
    } else {
        field_value(q, path)
    }
}

/// One operator of arithmetic. A division is one of real numbers.
pub open spec fn applied(operator: Operator, a: Value, b: Value) -> Value {
    match operator {
        Operator::Add => arithmetic(Operation::Add, a, b),
        Operator::Subtract => arithmetic(Operation::Subtract, a, b),
        Operator::Multiply => arithmetic(Operation::Multiply, a, b),
        Operator::Divide => divide(a, b, Quotient::Real),
        Operator::Modulo => modulo(a, b, Whole::Truncate),
    }
}

/// A chain of arithmetic, from the left.
pub open spec fn calculated(first: Value, rest: Seq<(Operator, Value)>) -> Value
    decreases rest.len(),
{
    if rest.len() == 0 {
        first
    } else {
        applied(rest.last().0, calculated(first, rest.drop_last()), rest.last().1)
    }
}

/// How many of some answers are `true`.
pub open spec fn tally(answers: Seq<bool>) -> nat
    decreases answers.len(),
{
    if answers.len() == 0 {
        0
    } else {
        tally(answers.drop_last()) + if answers.last() {
            1nat
        } else {
            0nat
        }
    }
}

/// Whether so many of a list are enough: `0 of` is always true, and more than
/// there are parts never (profile, "any of [..]"). A list of more than 100
/// parts is past a limit of ours, and a box ([`holds`]).
pub open spec fn enough(least: Least, found: nat, of: nat) -> bool {
    match least {
        Least::Any => found >= 1,
        Least::All => found == of,
        Least::Number(n) => found >= n,
        Least::Past => false,
    }
}

/// Whether each part of a list holds.
pub open spec fn each_of(q: Asked, parts: Seq<Part>, depth: nat) -> Seq<bool>
    decreases parts, 6nat,
{
    Seq::new(parts.len(), |i: int| 0 <= i < parts.len() && holds(q, parts[i], depth))
}

/// Whether a condition holds, `depth` parts deep. A test is true or false: "A
/// test therefore never sees a missing value, so `and`, `or` and `not` are
/// two-valued" (profile, "missing").
pub open spec fn holds(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 5nat,
{
    if depth >= depth_limit() {
        box_holds(q, part)
    } else {
        match part.is {
            Kind::And(parts) => forall|i: int|
                0 <= i < parts@.len() ==> holds(q, #[trigger] parts@[i], depth + 1),
            Kind::Or(parts) => exists|i: int|
                0 <= i < parts@.len() && holds(q, #[trigger] parts@[i], depth + 1),
            Kind::Not(of) => !holds(q, *of, depth + 1),
            Kind::Of(least, parts) => if parts@.len() > 100 {
                box_holds(q, part)
            } else {
                enough(least, tally(each_of(q, parts@, depth + 1)), parts@.len())
            },
            Kind::Compare(_, _, _, _) => tested(q, part, depth),
            Kind::In(_, _, _, _) => tested(q, part, depth),
            Kind::Call(_) => tested(q, part, depth),
            Kind::Variable(name) => exists_named(q, name@),
            // "State the existence of the event variable, such as #e"
            // (getting started): it holds where the count is over 0.
            Kind::Count(name) => exists_named(q, name@),
            _ => one(leaf(q, part, depth, None)) == Value::Bool(true),
        }
    }
}

/// A comparison, an `in` or a call as a test. `any` and `all` in it stand for
/// the smallest test that has them: it holds for one element of the list, or for
/// every one. No page says what two of them in one test mean, nor what one of a
/// path through two repeated fields goes over ([`nested`]): those are boxes.
pub open spec fn tested(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 4nat,
{
    let found = eaches_of(part);
    if found.len() == 0 {
        atom(q, part, depth, None)
    } else if found.len() == 1 {
        match found[0].is {
            Kind::Each(every, of) => match of.is {
                Kind::Field(path) => if nested(q, path) {
                    box_holds(q, part)
                } else {
                    let list = each_list(q, path);
                    if every {
                        forall|i: int|
                            0 <= i < list.len() ==> atom(q, part, depth, Some(#[trigger] list[i]))
                    } else {
                        exists|i: int|
                            0 <= i < list.len() && atom(q, part, depth, Some(#[trigger] list[i]))
                    }
                },
                _ => box_holds(q, part),
            },
            _ => box_holds(q, part),
        }
    } else {
        box_holds(q, part)
    }
}

/// The pattern of a part that is a regular expression, however deep it is
/// written: a test takes it as it stands, and not as a value.
pub open spec fn pattern_of(part: Part) -> Text {
    match part.is {
        Kind::Regex(pattern) => pattern@,
        _ => Seq::empty(),
    }
}

/// Whether a pattern that the query writes is found in a value. One that starts with
/// `(?i)` ignores case whatever is written beside it, and in all of Unicode: "i:
/// case-insensitive (default false)" (RE2 syntax), which folds as Unicode's simple case
/// folding does.
pub open spec fn literal_found(pattern: Text, value: Value, case: Case) -> bool {
    if "(?i)"@.is_prefix_of(pattern) {
        found_in(pattern.skip(4), value, Case::Simple)
    } else {
        found_in(pattern, value, case)
    }
}

/// One test, with the element that its `any` or `all` is at.
pub open spec fn atom(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> bool
    decreases part, 3nat,
{
    match part.is {
        Kind::Compare(a, sign, b, nocase) => {
            let of_a = grouped_side(q, *a);
            let of_b = grouped_side(q, *b);
            if (of_a is Some && !is_empty_text(*b)) || (of_b is Some && !is_empty_text(*a)) {
                // A grouped field: some value of some field; `!=` is `not =`.
                let side = if of_a is Some {
                    *b
                } else {
                    *a
                };
                let other = if side.is is Regex {
                    Value::Str(pattern_of(side))
                } else if of_a is Some {
                    value_in(q, *b, depth + 1, bound)
                } else {
                    value_in(q, *a, depth + 1, bound)
                };
                let names = if of_a is Some {
                    of_a->0
                } else {
                    of_b->0
                };
                let found = grouped_holds(
                    q,
                    names,
                    other,
                    a.is is Regex || b.is is Regex,
                    letter_case(q, nocase),
                );
                if sign == Sign::Eq {
                    found
                } else if sign == Sign::Ne {
                    !found
                } else {
                    box_holds_at(q, part, bound)
                }
            } else if is_boolean(a.is) || is_boolean(b.is) {
                box_holds_at(q, part, bound)
            } else {
                let x = value_in(q, *a, depth + 1, bound);
                let y = value_in(q, *b, depth + 1, bound);
                let types = (typing(q, *a), typing(q, *b));
                let case = case_of_sides(q, nocase, types.0, types.1);
                if a.is is Regex || b.is is Regex {
                    // "`!=` is `not =`, so it holds where the value is missing."
                    let found = if b.is is Regex {
                        literal_found(pattern_of(*b), x, case)
                    } else {
                        literal_found(pattern_of(*a), y, case)
                    };
                    if sign == Sign::Eq {
                        found
                    } else if sign == Sign::Ne {
                        !found
                    } else {
                        box_holds_at(q, part, bound)
                    }
                } else {
                    let left = if b.is is Bound {
                        instant(y, x)
                    } else {
                        x
                    };
                    let right = if a.is is Bound {
                        instant(x, y)
                    } else {
                        y
                    };
                    let enums = types.0 is Enum && types.1 is Enum;
                    if sign == Sign::Eq {
                        same(enums, left, right, case)
                    } else if sign == Sign::Ne {
                        !same(enums, left, right, case)
                    } else if types.0 is Enum || types.1 is Enum {
                        // The profile's box "enum order".
                        one(boxed_as_at(q, "yaral.enum_order"@, part, bound)) == Value::Bool(true)
                    } else {
                        ordered(left, right, sign)
                    }
                }
            }
        },
        Kind::In(a, within, b, nocase) => match grouped_side(q, *a) {
            Some(names) => exists|i: int, j: int|
                0 <= i < names.len() && 0 <= j < grouped_list(q, names[i]).len() && found_among(
                    q,
                    within,
                    #[trigger] grouped_list(q, names[i])[j],
                    b.is,
                    letter_case(q, nocase),
                ) == Some(true),
            None => if is_boolean(a.is) {
                box_holds_at(q, part, bound)
            } else {
                let x = one(value_in(q, *a, depth + 1, bound));
                match found_among(
                    q,
                    within,
                    x,
                    b.is,
                    case_of_sides(q, nocase, typing(q, *a), Typing::Unknown),
                ) {
                    Some(found) => found,
                    None => box_holds_at(q, part, bound),
                }
            },
        },
        _ => one(leaf(q, part, depth, bound)) == Value::Bool(true),
    }
}

/// The value of an expression inside another: an aggregate's is the group's, a
/// test's is whether it holds.
pub open spec fn value_in(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 6nat,
{
    if q.totals.dom().contains(part.at) {
        q.totals[part.at]
    } else if is_boolean(part.is) {
        Value::Bool(holds(q, part, depth))
    } else if depth >= depth_limit() {
        boxed_at(q, part, bound)
    } else {
        leaf(q, part, depth, bound)
    }
}

/// Whether an argument of a call is the whole list of a repeated field: of a function of
/// arrays, but for what `arrays.contains` looks for, which is one value
/// (`arrays.contains($tags, "malware")`, conditions). There a repeated field has the element
/// of its copy, as it has in any expression without `any` and `all` (repeated fields).
pub open spec fn takes_whole(call: Call, at: int) -> bool {
    "arrays."@.is_prefix_of(call.name@) && !(call.name@ == "arrays.contains"@ && at > 0)
}

/// What an argument of a call gives. A function of arrays has the whole list of
/// a repeated field ([`takes_whole`]); a word, which a metric takes, is its own text, and `*` is
/// the text `*` ([`functions::call_value`]).
pub open spec fn given(
    q: Asked,
    part: Part,
    call: Call,
    at: int,
    depth: nat,
    bound: Option<Value>,
) -> Value
    decreases part, 0nat,
    when part.is matches Kind::Call(c) && c == call
{
    if 0 <= at < call.args@.len() {
        match call.args@[at].value {
            None => Value::Str(seq!['*']),
            Some(of) => match of.is {
                Kind::Word(word) => Value::Str(word@),
                Kind::Field(path) => if takes_whole(call, at) && is_list(q, path) {
                    Value::List(whole(q, path))
                } else {
                    value_in(q, of, depth + 1, bound)
                },
                _ => value_in(q, of, depth + 1, bound),
            },
        }
    } else {
        Value::Missing
    }
}

/// `[a, b]`. More than 1,000 elements is past a limit of ours.
pub open spec fn listed_parts(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 1nat,
{
    match part.is {
        Kind::Array(parts) => if parts@.len() > 1000 {
            boxed_at(q, part, bound)
        } else {
            Value::List(
                Seq::new(
                    parts@.len(),
                    |i: int|
                        if 0 <= i < parts@.len() {
                            value_in(q, parts@[i], depth + 1, bound)
                        } else {
                            Value::Missing
                        },
                ),
            )
        },
        _ => boxed_at(q, part, bound),
    }
}

/// The terms that a function puts above its arguments, counted by what the profile makes
/// of it. One that is not named here puts two there at most.
#[verifier::opaque]
pub open spec fn call_storeys(call: Call) -> nat {
    let name = call.name@;
    let one = call.args@.len() <= 1;
    if name == "strings.length"@ || name == "strings.to_lower"@ || name == "strings.to_upper"@
        || name == "strings.reverse"@ || name == "hash.sha256"@ {
        1
    } else if name == "arrays.index_to_str"@ || name == "arrays.index_to_int"@ || name
        == "arrays.index_to_float"@ || name == "cast.as_string"@ || name == "strings.coalesce"@
        || name == "strings.split"@ || name == "math.ceil"@ || name == "math.floor"@ || name
        == "math.sqrt"@ || name == "math.pow"@ || name == "re.regex"@ || name
        == "net.ip_in_range_cidr"@ || name == "strings.contains"@ || name == "timestamp.get_date"@
        || name == "timestamp.get_hour"@ || name == "timestamp.get_minute"@ || name
        == "timestamp.as_unix_seconds"@ {
        3
    } else if name == "arrays.max"@ || (name == "arrays.min"@ && one) || name == "arrays.contains"@
        || name == "cast.as_bool"@ || name == "cast.as_float"@ || name == "math.is_increasing"@
        || name == "strings.count_substrings"@ || name == "strings.trim"@ || name
        == "strings.ltrim"@ || name == "strings.rtrim"@ {
        4
    } else if (name == "math.round"@ && !one) || name == "arrays.length"@ || name
        == "strings.starts_with"@ || name == "strings.ends_with"@ || name
        == "timestamp.get_day_of_week"@ {
        5
    } else if name == "timestamp.get_week"@ || name == "arrays.min"@ {
        6
    } else if name == "timestamp.get_timestamp"@ {
        7
    } else {
        2
    }
}

/// What a part takes of the room for terms above one another, but for the parts in
/// it: a chain nests one term for each operator, `not` settles its test, and `in` asks the rows of a
/// list.
pub open spec fn storeys(part: Part) -> nat {
    match part.is {
        Kind::Math(_, rest) => rest@.len(),
        Kind::Call(call) => call_storeys(call),
        Kind::Not(_) => 2,
        Kind::In(_, _, right, _) => if right.is is Column {
            6
        } else {
            5
        },
        _ => 1,
    }
}

/// Whether a part is a call that the profile has as a test, and stands where a test is
/// asked for: right in `and`, `or` or `not`, or as the first of `if`. It is two terms less
/// there than it is as a value, which settles it.
#[verifier::opaque]
pub open spec fn asked_there(part: Part, i: int) -> bool {
    &&& part.is is And || part.is is Or || part.is is Not || (part.is is If && i == 0)
    &&& 0 <= i < children(part).len()
    &&& children(part)[i].is matches Kind::Call(call) && {
        let name = call.name@;
        name == "re.regex"@ || name == "net.ip_in_range_cidr"@ || name == "strings.contains"@
            || name == "strings.starts_with"@ || name == "strings.ends_with"@ || name
            == "arrays.contains"@ || name == "cast.as_bool"@ || name == "math.is_increasing"@
    }
}

/// Whether a part aggregates the rows of a group. Its value is a column that the group
/// has, so what is in it stands elsewhere.
#[verifier::opaque]
pub open spec fn aggregated(part: Part) -> bool {
    part.is matches Kind::Call(call) && stages::outcomes::is_aggregate(call.name@)
}

/// How many terms a part puts above one another, `depth` parts deep. One that is a
/// box is one term, whatever is in it.
pub open spec fn reach(part: Part, depth: nat) -> nat
    decreases part, 1nat, 0nat,
{
    if depth >= depth_limit() {
        1
    } else if aggregated(part) {
        2
    } else {
        let own = storeys(part) + reach_under(part, depth, children(part).len());
        if part.is is Math && (storeys(part) >= 40 || own > height_limit()) {
            1
        } else {
            own
        }
    }
}

/// The most that one of the first `n` parts right under a part does.
pub open spec fn reach_under(part: Part, depth: nat, n: nat) -> nat
    decreases part, 0nat, n,
{
    if 0 < n <= children(part).len() && is_smaller_than(children(part)[n - 1], part) {
        let whole = reach(children(part)[n - 1], depth + 1);
        let last = if whole > 2 && asked_there(part, n - 1) {
            (whole - 2) as nat
        } else {
            whole
        };
        let before = reach_under(part, depth, (n - 1) as nat);
        if last > before {
            last
        } else {
            before
        }
    } else {
        0
    }
}

/// Whether a chain puts more terms above one another than a limit of ours.
pub open spec fn towers(part: Part, depth: nat) -> bool {
    storeys(part) + reach_under(part, depth, children(part).len()) > height_limit()
}

/// A chain of arithmetic. More than 40 operands is past a limit of ours, and so is
/// one that nests too far ([`towers`]), whose box has a name of its own.
pub open spec fn chain(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 1nat,
{
    match part.is {
        Kind::Math(first, rest) => if rest@.len() >= 40 {
            boxed_at(q, part, bound)
        } else if towers(part, depth) {
            boxed_as_at(q, "yaral.nesting"@, part, bound)
        } else {
            calculated(
                value_in(q, *first, depth + 1, bound),
                Seq::new(
                    rest@.len(),
                    |i: int|
                        if 0 <= i < rest@.len() {
                            (rest@[i].0, value_in(q, rest@[i].1, depth + 1, bound))
                        } else {
                            (Operator::Add, Value::Missing)
                        },
                ),
            )
        },
        _ => boxed_at(q, part, bound),
    }
}

/// `if(a, b)` and `if(a, b, c)`. "You can omit the ELSE_CLAUSE if the data type
/// is integer or a float. If omitted, the ELSE_CLAUSE evaluates to 0" (outcome
/// syntax).
pub open spec fn chosen(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 1nat,
{
    match part.is {
        Kind::If(parts) => if 2 <= parts@.len() <= 3 {
            if holds(q, parts@[0], depth + 1) {
                value_in(q, parts@[1], depth + 1, bound)
            } else if parts@.len() == 3 {
                value_in(q, parts@[2], depth + 1, bound)
            } else {
                Value::Int(0)
            }
        } else {
            boxed_at(q, part, bound)
        },
        _ => boxed_at(q, part, bound),
    }
}

/// A call. More than 32 arguments is past a limit of ours.
pub open spec fn called(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 1nat,
{
    match part.is {
        Kind::Call(call) => if call.args@.len() > 32 {
            boxed_at(q, part, bound)
        } else {
            call_value(
                q,
                call,
                Seq::new(call.args@.len(), |i: int| given(q, part, call, i, depth, bound)),
                boxed_at(q, part, bound),
            )
        },
        _ => boxed_at(q, part, bound),
    }
}

/// An expression that is no test by its kind.
pub open spec fn leaf(q: Asked, part: Part, depth: nat, bound: Option<Value>) -> Value
    decreases part, 2nat,
{
    match part.is {
        // "No page says whether the backslash of these is a part of the text"
        // (profile, open `string_escape`): without it, or with it.
        Kind::Text(texts) => if texts@.len() == 1 {
            Value::Str(texts@[0]@)
        } else if texts@.len() == 2 {
            Value::Str(
                if crate::told::second(q.env, "yaral:string_escape"@) {
                    texts@[1]@
                } else {
                    texts@[0]@
                },
            )
        } else {
            boxed_at(q, part, bound)
        },
        Kind::Regex(pattern) => Value::Str(pattern@),
        Kind::Int(n) => Value::Int(n as int),
        Kind::Real(r) => Value::Real(r.to_bits_spec()),
        // The pages write a duration after `by` and `over` of `match` alone
        // (windowing logic): anywhere else it has no meaning.
        Kind::Duration(_) => boxed_at(q, part, bound),
        Kind::Bool(b) => Value::Bool(b),
        Kind::Array(_) => listed_parts(q, part, depth, bound),
        Kind::Field(path) => field_here(q, path, part),
        Kind::Column(table, name) => column_value(q, table@, name@),
        Kind::Variable(name) => held(q, name@),
        Kind::Count(name) => counted(q, name@),
        Kind::Bound(start) => match q.bounds {
            Some((first, last)) => if start {
                first
            } else {
                last
            },
            None => Value::Missing,
        },
        Kind::Each(_, of) => match bound {
            Some(element) => element,
            None => match of.is {
                Kind::Field(path) => if nested(q, path) {
                    boxed_at(q, part, bound)
                } else {
                    Value::List(each_list(q, path))
                },
                _ => boxed_at(q, part, bound),
            },
        },
        Kind::Math(_, _) => chain(q, part, depth, bound),
        Kind::Minus(of) => arithmetic(
            Operation::Subtract,
            Value::Int(0),
            value_in(q, *of, depth + 1, bound),
        ),
        Kind::If(_) => chosen(q, part, depth, bound),
        Kind::Call(_) => called(q, part, depth, bound),
        _ => boxed_at(q, part, bound),
    }
}

/// The value of an expression, `depth` parts deep.
pub open spec fn value(q: Asked, part: Part, depth: nat) -> Value {
    value_in(q, part, depth, None)
}

} // verus!
