//! What a condition of YARA-L means over one copy of each event variable, apart
//! from its translation: the answers of `data/catalogs/yaral/mir/profile.toml`,
//! the rows of `functions.toml` and Google's pages as definitions.
//!
//! A condition [`holds`] or it does not, and an expression is [`worth`] a value.
//! Both read an event's fields, a query's variables, counts and window bounds
//! through one function, [`Asked::read`], so they serve every stage of a query.
//! [`copy_read`] is that function for one event variable. Nothing here speaks of
//! a module. What the pages leave open is an open value of the environment, by
//! the profile's name. What nobody lowers is a box: the vendor's answer for its
//! name and arguments ([`boxed`]). A box that would not have all it reads as
//! arguments ([`steady`]) is one nothing is said of, and nor of a condition that
//! has one ([`spoken`]).
//!
//! A function whose row has `term =` or `test =` means that expression with the
//! call's arguments in its holes. To say so without building a filled
//! expression, each hole `{"arg": n}` of the row is read as a parameter, the
//! parameters stand for the arguments' values, and the expression is worth what
//! the module's semantics says it is worth ([`row_value`], [`row_holds`]). The
//! proof of the translation shows that the filled expression, whose arguments are
//! terms worth these values, is worth the same. A row with `code =` is written
//! here by hand from the page ([`coded`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
#[cfg(verus_keep_ghost)]
use crate::profile::Lowers;
#[cfg(verus_keep_ghost)]
use crate::told::{answer, second};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, RunId, Scope, Site, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, get, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, fold, read_pattern};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::is_alphabetic;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{
    Argument, Call, Gives, Kind, Least, Operator, Part, Path as Raw, Sign, Step as RawStep, Within,
};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::{is_ascii, is_ascii_alphabetic};

verus! {

// ---- The schema -------------------------------------------------------------
/// The type of a field of the UDM schema.
pub ghost enum Type {
    /// A string, and what a map gives.
    Text,
    /// A whole number.
    Int,
    /// A float.
    Real,
    /// A boolean.
    Bool,
    /// An enum: the names of its values, and the name of the one numbered 0,
    /// where the schema has one.
    Enum(Seq<Text>, Option<Text>),
    /// A message, by its name.
    Message(Text),
    /// What the schema does not type.
    Unknown,
}

/// What a message of the UDM schema has under a name: the type, and whether the
/// field repeats. Which fields there are is the schema's to say, not this file's.
pub uninterp spec fn member(message: Text, name: Text) -> Option<(Type, bool)>;

/// Which schema a path reads: "Events have the UDM schema … The entity graph
/// (`graph.`) is a table".
pub ghost enum Root {
    /// A UDM event, written bare or behind `udm.`.
    Event,
    /// An entity of the graph, behind `graph.`.
    Entity,
    /// A detection, behind `detection.`.
    Detection,
}

/// The message at the root of a path.
pub uninterp spec fn root_message(root: Root) -> Text;

// ---- Paths ------------------------------------------------------------------
/// A step of a path as the query writes it.
pub ghost enum Written {
    /// `.name`.
    Name(Text),
    /// `["key"]`.
    Key(Text),
    /// `[n]`.
    Number(int),
}

/// A step of a path as the schema types it.
pub ghost enum Step {
    /// `.name`, and whether the field repeats here.
    Field(Text, bool),
    /// `[n]` of a repeated field.
    Index(int),
    /// `["key"]` of a list of labels.
    Label(Text),
    /// `["key"]` of a map.
    Key(Text),
}

/// A path, typed.
pub ghost struct Path {
    /// The event variable without `$`; empty for a field of Search.
    pub of: Text,
    /// The schema it reads.
    pub root: Root,
    /// Its steps.
    pub steps: Seq<Step>,
    /// What the field at its end is.
    pub ty: Type,
}

/// A step as written.
pub open spec fn written(step: RawStep) -> Written {
    match step {
        RawStep::Name(n) => Written::Name(n@),
        RawStep::Key(k) => Written::Key(k@),
        RawStep::Number(n) => Written::Number(n as int),
    }
}

/// What a type has under a name.
pub open spec fn under(ty: Type, name: Text) -> Option<(Type, bool)> {
    match ty {
        Type::Message(m) => member(m, name),
        _ => None,
    }
}

/// Steps with no field that repeats. "In the uncommon edge case that map access
/// refers to multiple values, the map access will deterministic return the
/// first value. This can happen if a label has a duplicate key or a label has an
/// ancestor repeated field."
pub open spec fn unrepeated(steps: Seq<Step>) -> Seq<Step> {
    steps.map_values(
        |s: Step|
            match s {
                Step::Field(name, _) => Step::Field(name, false),
                _ => s,
            },
    )
}

/// The same for the last step alone, which `[n]` reads one element of.
pub open spec fn last_unrepeated(steps: Seq<Step>) -> Seq<Step> {
    if steps.len() > 0 && steps.last() is Field {
        steps.drop_last().push(Step::Field(steps.last()->Field_0, false))
    } else {
        steps
    }
}

/// A list of labels: a repeated message with a `key` and a `value`, asked for
/// `["k"]`.
pub open spec fn labels(at: Type, done: Seq<Step>) -> bool {
    &&& done.len() > 0 && (done.last() matches Step::Field(_, true))
    &&& under(at, "key"@) is Some && under(at, "value"@) is Some
}

/// The steps of a path typed one by one, from a value of the type `at`. Where
/// a key was the last to be read (`keyed`), the path ends in a text: "Map
/// syntax can only return a string value". A field behind a key of a label is
/// still looked up in the type of the label's value.
pub open spec fn typed_from(at: Type, raw: Seq<Written>, done: Seq<Step>, keyed: bool) -> (
    Seq<Step>,
    Type,
)
    decreases raw.len(),
{
    if raw.len() == 0 {
        (
            done,
            if keyed {
                Type::Text
            } else {
                at
            },
        )
    } else {
        let rest = raw.drop_first();
        match raw[0] {
            Written::Name(n) => match under(at, n) {
                Some((ty, repeated)) => typed_from(
                    ty,
                    rest,
                    done.push(Step::Field(n, repeated)),
                    false,
                ),
                None => typed_from(Type::Unknown, rest, done.push(Step::Field(n, false)), false),
            },
            Written::Number(n) => typed_from(
                at,
                rest,
                last_unrepeated(done).push(Step::Index(n)),
                keyed,
            ),
            Written::Key(k) => if labels(at, done) {
                typed_from(
                    under(at, "value"@)->Some_0.0,
                    rest,
                    unrepeated(done).push(Step::Label(k)),
                    true,
                )
            } else {
                typed_from(Type::Unknown, rest, unrepeated(done).push(Step::Key(k)), true)
            },
        }
    }
}

/// The schema a path reads, and its steps behind the word that says so.
pub open spec fn rooted(raw: Seq<Written>) -> (Root, Seq<Written>) {
    if raw.len() > 1 && raw[0] == Written::Name("udm"@) {
        (Root::Event, raw.drop_first())
    } else if raw.len() > 1 && raw[0] == Written::Name("graph"@) {
        (Root::Entity, raw.drop_first())
    } else if raw.len() > 1 && raw[0] == Written::Name("detection"@) {
        (Root::Detection, raw.drop_first())
    } else {
        (Root::Event, raw)
    }
}

/// The path of an event variable, typed.
pub open spec fn typed_path(of: Text, raw: Seq<Written>) -> Path {
    let (root, raw) = rooted(raw);
    let (steps, ty) = typed_from(Type::Message(root_message(root)), raw, Seq::empty(), false);
    Path { of, root, steps, ty }
}

// ---- A copy of an event -----------------------------------------------------
/// One copy of one event variable: "a repeated field gives one copy of the event
/// for each element, and every test that does not say `any` or `all` must hold
/// on the same copy."
pub ghost struct Copy {
    /// The event as it was: "`event_original`".
    pub event: Value,
    /// Which element of each repeated field this copy has, by the steps that
    /// lead to the field: "a nested repeated field unnests level by level".
    pub picks: Map<Seq<Step>, nat>,
}

/// The elements of a repeated field's value. An absent one has none.
pub open spec fn elements(v: Value) -> Seq<Value> {
    if v is Missing {
        Seq::empty()
    } else {
        listed(v)
    }
}

/// One dotted name behind another.
pub open spec fn dotted(before: Text, name: Text) -> Text {
    if before.len() == 0 {
        name
    } else {
        before + seq!['.'] + name
    }
}

/// What a value has under the names gathered so far, a list of one value being
/// that value.
pub open spec fn at_name(v: Value, name: Text) -> Value {
    one(
        if name.len() == 0 {
            v
        } else {
            column(v, name)
        },
    )
}

/// What a path has come to: behind a step that is no field (`keyed`) it is the
/// value itself, and before one it is what the names gathered so far lead to.
pub open spec fn here(v: Value, name: Text, keyed: bool) -> Value {
    if keyed {
        v
    } else {
        at_name(v, name)
    }
}

/// The first of the values that map access finds.
pub open spec fn first(v: Value) -> Value {
    let all = present(listed(v));
    if all.len() > 0 {
        all[0]
    } else {
        Value::Missing
    }
}

/// Whether an entry of a list of labels has this key.
pub open spec fn keyed_by(entry: Value, key: Text) -> bool {
    let keys = listed(one(get(entry, Value::Str("key"@))));
    exists|i: int| 0 <= i < keys.len() && one(#[trigger] keys[i]) == Value::Str(key)
}

/// "The value of that key in a map, or of the entry with that key in a list of
/// labels."
pub open spec fn labelled(entries: Value, key: Text) -> Value {
    let found = listed(entries).filter(|e: Value| keyed_by(e, key));
    first(get(Value::List(found), Value::Str("value"@)))
}

/// One step from a value: a field, "0-indexed" elements, or a key.
pub open spec fn stepped(v: Value, step: Step) -> Value {
    match step {
        Step::Field(n, _) => get(v, Value::Str(n)),
        Step::Index(n) => get(Value::List(present(listed(v))), Value::Int(n)),
        Step::Label(k) => labelled(v, k),
        Step::Key(k) => first(get(v, Value::Str(k))),
    }
}

/// What a copy has at a path from its step `i` on, having come to `v` and the
/// names `name` that are not yet looked up in it.
pub open spec fn walked(
    v: Value,
    picks: Map<Seq<Step>, nat>,
    steps: Seq<Step>,
    i: nat,
    name: Text,
    keyed: bool,
) -> Value
    decreases steps.len() - i,
{
    if i >= steps.len() {
        here(v, name, keyed)
    } else {
        match steps[i as int] {
            Step::Field(n, repeated) => if repeated {
                let all = elements(
                    if keyed {
                        stepped(v, steps[i as int])
                    } else {
                        at_name(v, dotted(name, n))
                    },
                );
                let key = steps.take(i + 1int);
                if picks.contains_key(key) && picks[key] < all.len() {
                    walked(all[picks[key] as int], picks, steps, i + 1, Seq::empty(), false)
                } else {
                    Value::Missing
                }
            } else if keyed {
                walked(stepped(v, steps[i as int]), picks, steps, i + 1, name, true)
            } else {
                walked(v, picks, steps, i + 1, dotted(name, n), false)
            },
            _ => walked(
                stepped(here(v, name, keyed), steps[i as int]),
                picks,
                steps,
                i + 1,
                Seq::empty(),
                true,
            ),
        }
    }
}

/// Every value of a path in the event as it was, each repeated field with all of
/// its elements. Where `padded`, a repeated field without any has one absent
/// value instead.
pub open spec fn listing(
    v: Value,
    steps: Seq<Step>,
    i: nat,
    name: Text,
    keyed: bool,
    padded: bool,
) -> Seq<Value>
    decreases steps.len() - i,
{
    if i >= steps.len() {
        seq![here(v, name, keyed)]
    } else {
        match steps[i as int] {
            Step::Field(n, repeated) => if repeated {
                let all = elements(
                    if keyed {
                        stepped(v, steps[i as int])
                    } else {
                        at_name(v, dotted(name, n))
                    },
                );
                if all.len() == 0 {
                    if padded {
                        seq![Value::Missing]
                    } else {
                        Seq::empty()
                    }
                } else {
                    all.map_values(
                        |e: Value| listing(e, steps, i + 1, Seq::empty(), false, padded),
                    ).flatten()
                }
            } else if keyed {
                listing(stepped(v, steps[i as int]), steps, i + 1, name, true, padded)
            } else {
                listing(v, steps, i + 1, dotted(name, n), false, padded)
            },
            _ => listing(
                stepped(here(v, name, keyed), steps[i as int]),
                steps,
                i + 1,
                Seq::empty(),
                true,
                padded,
            ),
        }
    }
}

/// Whether the field at step `i` of a path repeats.
pub open spec fn repeats_at(steps: Seq<Step>, i: int) -> bool {
    0 <= i < steps.len() && (steps[i] matches Step::Field(_, true))
}

/// The elements a copy picks one of at step `i` of a path.
pub open spec fn picked_among(c: Copy, steps: Seq<Step>, i: int) -> Seq<Value> {
    elements(walked(c.event, c.picks, last_unrepeated(steps.take(i + 1)), 0, Seq::empty(), false))
}

/// Whether a copy is one of the event's, along a path: it picks an element of
/// each repeated field that has one. "An event with no element keeps one copy,
/// in which the field has its zero value."
pub open spec fn is_copy(c: Copy, p: Path) -> bool {
    forall|i: int| #[trigger]
        repeats_at(p.steps, i) ==> {
            let key = p.steps.take(i + 1);
            let many = picked_among(c, p.steps, i).len();
            if many == 0 {
                !c.picks.contains_key(key)
            } else {
                c.picks.contains_key(key) && c.picks[key] < many
            }
        }
}

// ---- The module's functions -------------------------------------------------
/// What a function of the semantics gives for these values.
pub open spec fn applied(env: Env, f: means::Function, args: Seq<Value>) -> Value {
    match call(env, f, args, false, |i: int, v: Value| Ok::<Value, Stop>(v)) {
        Ok(v) => v,
        Err(_) => Value::Missing,
    }
}

/// A conversion that gives nothing where it fails.
pub open spec fn converted(to: words::Kind, unit: Option<int>) -> means::Function {
    means::Function::Cast {
        to,
        on_fail: means::Choice::Set(words::OnFail::Missing),
        unit,
        fraction: means::Choice::Set(words::Fraction::Cut),
    }
}

/// Whole seconds since the epoch.
pub open spec fn seconds_of(env: Env, time: Value) -> Value {
    applied(env, converted(words::Kind::Int, Some(1_000_000_000)), seq![time])
}

// ---- Values of fields -------------------------------------------------------
/// The zero value of a type: "an absent field reads as the zero value of its
/// type: \"\" for text, 0 for a number, false for a boolean, and the value
/// numbered 0 of an enum. An entity's type is the one enum whose page lists no
/// such value: an absent one stays missing". A message has no value to give, and
/// what an uncatalogued field reads as is open.
pub open spec fn zero(env: Env, ty: Type) -> Value {
    match ty {
        Type::Text => Value::Str(Seq::empty()),
        Type::Int => Value::Int(0),
        Type::Real => Value::Real(0),
        Type::Bool => Value::Bool(false),
        Type::Enum(_, Some(name)) => Value::Str(name),
        Type::Enum(_, None) => Value::Missing,
        Type::Message(_) => Value::Missing,
        Type::Unknown => (env.opened)("yaral:uncatalogued_type"@).value,
    }
}

/// A value, or the zero value of a type where it is absent.
pub open spec fn or_zero(env: Env, v: Value, ty: Type) -> Value {
    if v is Missing {
        zero(env, ty)
    } else {
        v
    }
}

/// Whether a path is `metadata.` and this name, of a UDM event.
pub open spec fn metadata(p: Path, name: Text) -> bool {
    &&& p.root != Root::Entity
    &&& p.steps.len() >= 2
    &&& p.steps[0] == Step::Field("metadata"@, false)
    &&& p.steps[1] == Step::Field(name, false)
}

/// What a copy has at a path, before an absent value is filled.
pub open spec fn found(env: Env, c: Copy, p: Path) -> Value {
    // "`metadata.id` is the event's id and `metadata.event_timestamp` its time."
    if p.steps.len() == 2 && metadata(p, "id"@) {
        column(c.event, "$id"@)
    } else if p.steps.len() == 2 && metadata(p, "event_timestamp"@) {
        column(c.event, "$time"@)
    } else if p.steps.len() == 3 && metadata(p, "event_timestamp"@) && p.steps[2] == Step::Field(
        "seconds"@,
        false,
    ) {
        // "`timestamp.seconds` is a number of seconds."
        seconds_of(env, column(c.event, "$time"@))
    } else {
        walked(c.event, c.picks, p.steps, 0, Seq::empty(), false)
    }
}

/// The value of a path in a copy.
pub open spec fn value_at(env: Env, c: Copy, p: Path) -> Value {
    or_zero(env, found(env, c, p), p.ty)
}

/// The list that `any` and `all` test: "`any` and `all` test the list of the
/// original event."
pub open spec fn original(env: Env, c: Copy, p: Path, padded: bool) -> Seq<Value> {
    listing(c.event, p.steps, 0, Seq::empty(), false, padded).map_values(
        |v: Value| or_zero(env, v, p.ty),
    )
}

/// A repeated field as one value, the argument of an array function: the list of
/// its last field, under the elements the copy has of the fields above it.
pub open spec fn whole(env: Env, c: Copy, p: Path) -> Value {
    if repeats_at(p.steps, p.steps.len() - 1) {
        Value::List(
            picked_among(c, p.steps, p.steps.len() - 1).map_values(
                |v: Value| or_zero(env, v, p.ty),
            ),
        )
    } else {
        value_at(env, c, p)
    }
}

// ---- What is asked ----------------------------------------------------------
/// What a query reads that its text does not say.
pub ghost enum Read {
    /// A field.
    Field(Path),
    /// A repeated field as one list.
    Whole(Path),
    /// Every value of a repeated field, as `any` and `all` see it; where the
    /// flag says so, an empty list is one absent value.
    Elements(Path, bool),
    /// A column of a data table: the table's and the column's name.
    Column(Text, Text),
    /// `$x`, a placeholder or an outcome.
    Variable(Text),
    /// `#x`.
    Count(Text),
    /// `window_start` (true) or `window_end`.
    Bound(bool),
    /// An aggregate, by where it is written.
    Aggregate(ByteSpan),
    /// `group(…)`, by where it is written.
    Group(ByteSpan),
}

/// How one event variable answers, and `rest` for what is not its own.
pub open spec fn copy_read(env: Env, c: Copy, rest: spec_fn(Read) -> Value) -> spec_fn(
    Read,
) -> Value {
    |r: Read|
        match r {
            Read::Field(p) => value_at(env, c, p),
            Read::Whole(p) => whole(env, c, p),
            Read::Elements(p, padded) => Value::List(original(env, c, p, padded)),
            _ => rest(r),
        }
}

// ---- A query ----------------------------------------------------------------
/// What the profile's row of a function says it lowers to.
pub ghost enum Row {
    /// `term = …`: an expression with holes.
    Term(formal::Json),
    /// `test = …`: a test with holes.
    Test(formal::Json),
    /// `code = …`, which [`coded`] writes down from the page.
    Code,
    /// A box, and whether it says that nothing but its arguments decides it,
    /// the same way each time.
    Box(bool),
}

/// The row an entry of the profile is.
pub open spec fn row_of(lowers: Lowers) -> Row {
    match lowers {
        Lowers::Term(t) => Row::Term(t.formal()),
        Lowers::Test(t) => Row::Test(t.formal()),
        Lowers::Code(_) => Row::Code,
        Lowers::Box(signature) => Row::Box(signature.of_arguments()),
        Lowers::Nothing(_) => Row::Box(false),
    }
}

/// The type of a value, as far as a comparison asks: whether it is text, which
/// has a letter case, or an enum, by the names of its values.
pub ghost enum Sort {
    /// A number, a boolean, a time or a whole message.
    Plain,
    /// Text.
    Text,
    /// An enum.
    Enum(Seq<Text>),
}

/// What a condition is asked of.
pub ghost struct Asked {
    /// The module's semantics that a row's expression is read with, and the
    /// environment that says what is open.
    pub world: World,
    /// The query.
    pub text: Text,
    /// Whether it is a query of Search, not a rule.
    pub search: bool,
    /// What the query reads.
    pub read: spec_fn(Read) -> Value,
    /// What a box cannot be told of, as there is no column for it where it is
    /// asked: a variable or a field that reads no column there, and the count of
    /// a table's rows that have no id. Nothing is said of a box that reads one.
    pub unread: spec_fn(Read) -> bool,
    /// The type of a variable or of a data table's column.
    pub sort: spec_fn(Read) -> Sort,
    /// The rows of the profile's functions.
    pub row: spec_fn(Text) -> Option<Row>,
    /// How high the term of an operand is that is no sum or literal.
    pub high: spec_fn(Part) -> nat,
    /// The `any` or `all` whose element a test is being asked of, and the
    /// element.
    pub bound: Option<(ByteSpan, Value)>,
}

/// The text the query writes at a place.
pub open spec fn source_at(text: Text, at: ByteSpan) -> Text {
    crate::session::written_at(text, at)
}

/// What the module's semantics calls the time zone a query writes: a name of the
/// IANA database, or an offset `(+|-)H[H][:M[M]]`; none where it is neither.
/// "`EST` is not supported".
pub uninterp spec fn zone(written: Text) -> Option<Text>;

/// Whether the weeks of a zone can be reckoned on its own calendar.
pub uninterp spec fn weeks_in(zone: Text) -> bool;

/// How deep an expression is read before it is a box.
pub open spec fn nest() -> nat {
    10
}

/// Whether a value is true: what a test of a value asks.
pub open spec fn is_true(v: Value) -> bool {
    one(v) == Value::Bool(true)
}

// ---- Paths, types and literals of a query -----------------------------------
/// A path of the query, typed.
pub open spec fn path_of(raw: Raw) -> Path {
    typed_path(raw.of@, raw.steps@.map_values(|s: RawStep| written(s)))
}

/// A path that names no field here: a key with an escape that no page has, or,
/// in a rule, a field without an event variable.
pub open spec fn unnamed(q: Asked, raw: Raw) -> bool {
    !raw.known || (raw.of@.len() == 0 && !q.search)
}

/// Whether a path has a repeated field.
pub open spec fn repeated(p: Path) -> bool {
    exists|i: int| #[trigger] repeats_at(p.steps, i)
}

/// A part and all that is in it, in the order the query writes them.
pub open spec fn pre_order(part: Part) -> Seq<Part>
    decreases part,
{
    seq![part] + match part.is {
        Kind::And(of) | Kind::Or(of) | Kind::If(of) | Kind::Array(of) | Kind::Broken(of) => walks(
            of@,
        ),
        Kind::Of(_, of) | Kind::Deep(of, _) => walks(of@),
        Kind::Not(of) | Kind::Minus(of) => pre_order(*of),
        Kind::Each(_, of) => pre_order(*of),
        Kind::Compare(left, _, right, _) => pre_order(*left) + pre_order(*right),
        // A column right under `in` is the table that is looked in, not a value
        // of the event. One in parentheses begins after the test does.
        Kind::In(left, _, right, _) => (if left.is is Column && left.at.start == part.at.start {
            Seq::empty()
        } else {
            pre_order(*left)
        }) + (if right.is is Column {
            Seq::empty()
        } else {
            pre_order(*right)
        }),
        Kind::Math(first, rest) => pre_order(*first) + walks_after(rest@),
        Kind::Call(c) => walks_values(c.args@),
        Kind::Write(w) => walks_values(w.args@),
        _ => Seq::empty(),
    }
}

/// Some parts, each with all that is in it.
pub open spec fn walks(of: Seq<Part>) -> Seq<Part>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        walks(of.drop_last()) + pre_order(of.last())
    }
}

/// The same of what follows the operators of arithmetic.
pub open spec fn walks_after(of: Seq<(Operator, Part)>) -> Seq<Part>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        walks_after(of.drop_last()) + pre_order(of.last().1)
    }
}

/// The same of the values of a call's arguments.
pub open spec fn walks_values(of: Seq<Argument>) -> Seq<Part>
    decreases of,
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        walks_values(of.drop_last()) + match of.last().value {
            Some(value) => pre_order(value),
            None => Seq::empty(),
        }
    }
}

/// Every `any` and `all` in a part.
pub open spec fn eaches(part: Part) -> Seq<Part> {
    pre_order(part).filter(an_each())
}

/// Whether a part is an `any` or an `all`.
pub open spec fn an_each() -> spec_fn(Part) -> bool {
    |p: Part| p.is is Each
}

/// The sort of a field's type.
pub open spec fn sort_type(ty: Type) -> Sort {
    match ty {
        Type::Int | Type::Real | Type::Bool | Type::Message(_) => Sort::Plain,
        Type::Enum(names, _) => Sort::Enum(names),
        Type::Text | Type::Unknown => Sort::Text,
    }
}

/// The aggregates, which are of the rows of a group.
pub open spec fn aggregate(name: Text) -> bool {
    ||| name == "array"@
    ||| name == "array_distinct"@
    ||| name == "avg"@
    ||| name == "count"@
    ||| name == "count_distinct"@
    ||| name == "earliest"@
    ||| name == "latest"@
    ||| name == "max"@
    ||| name == "min"@
    ||| name == "stddev"@
    ||| name == "sum"@
    ||| name == "window.avg"@
    ||| name == "window.first"@
    ||| name == "window.last"@
    ||| name == "window.median"@
    ||| name == "window.range"@
    ||| name == "window.stddev"@
    ||| name == "window.variance"@
}

/// The sort of what a function returns, by the pages' return types.
pub open spec fn call_sort(name: Text) -> Sort {
    if {
        ||| name.len() >= 5 && name.take(5) == "math."@
        ||| aggregate(name)
        ||| name == "arrays.length"@
        ||| name == "arrays.size"@
        ||| name == "arrays.index_to_int"@
        ||| name == "arrays.index_to_float"@
        ||| name == "arrays.max"@
        ||| name == "arrays.min"@
        ||| name == "cast.as_int"@
        ||| name == "cast.as_float"@
        ||| name == "cast.as_uint"@
        ||| name == "cast.as_bool"@
        ||| name == "strings.length"@
        ||| name
            == "strings.count_substrings"@
        // A date's text has no letters.
        ||| name == "timestamp.get_date"@
        ||| name == "timestamp.get_day_of_week"@
        ||| name == "timestamp.get_hour"@
        ||| name == "timestamp.get_minute"@
        ||| name == "timestamp.get_week"@
        ||| name == "timestamp.as_unix_seconds"@
        ||| name == "timestamp.current_seconds"@
        ||| name == "timestamp.now"@
    } {
        Sort::Plain
    } else {
        Sort::Text
    }
}

/// The sort of an expression. `if` has the sort of its first value, `min` and
/// `max` that of their argument, `window.first` and `window.last` that of their
/// second.
pub open spec fn sort_of(q: Asked, part: Part) -> Sort
    decreases part,
{
    match part.is {
        Kind::Regex(_) | Kind::Int(_) | Kind::Real(_) => Sort::Plain,
        Kind::Duration(_) | Kind::Bool(_) => Sort::Plain,
        Kind::Field(p) => sort_type(path_of(p).ty),
        Kind::Column(t, c) => (q.sort)(Read::Column(t@, c@)),
        Kind::Variable(n) => (q.sort)(Read::Variable(n@)),
        Kind::Each(_, of) => sort_of(q, *of),
        Kind::If(of) => if of@.len() > 1 {
            sort_of(q, of@[1])
        } else {
            Sort::Text
        },
        Kind::Call(c) => {
            let n: int = if c.name@ == "min"@ || c.name@ == "max"@ {
                0
            } else if c.name@ == "window.first"@ || c.name@ == "window.last"@ {
                1
            } else {
                -1
            };
            if 0 <= n < c.args@.len() && c.args@[n].value is Some {
                sort_of(q, c.args@[n].value->Some_0)
            } else {
                call_sort(c.name@)
            }
        },
        Kind::Count(_) | Kind::Math(..) | Kind::Minus(_) | Kind::Bound(_) => Sort::Plain,
        Kind::And(_) | Kind::Or(_) | Kind::Not(_) => Sort::Plain,
        Kind::Compare(..) | Kind::In(..) => Sort::Plain,
        Kind::Deep(_, Gives::Plain) => Sort::Plain,
        Kind::Deep(_, Gives::Part(p)) => sort_of(q, *p),
        // A number past what the pages have has no parts.
        Kind::Broken(of) => if of@.len() == 0 {
            Sort::Plain
        } else {
            Sort::Text
        },
        _ => Sort::Text,
    }
}

/// A string literal. Where it has an escape that no page has, it is one of two
/// texts: without its backslash, or with it.
pub open spec fn reading(env: Env, of: Seq<String>) -> Text {
    if of.len() == 2 && second(env, "yaral:string_escape"@) {
        of[1]@
    } else {
        of[0]@
    }
}

/// A literal's value. "`/a/`" as a value is its pattern's text.
pub open spec fn literal(env: Env, is: Kind) -> Value {
    match is {
        Kind::Text(of) => Value::Str(reading(env, of@)),
        Kind::Regex(p) => Value::Str(p@),
        Kind::Int(n) => Value::Int(n as int),
        Kind::Real(x) => Value::Real(x.to_bits_spec()),
        Kind::Duration(s) => Value::Duration(s as int * 1_000_000_000),
        Kind::Bool(b) => Value::Bool(b),
        _ => Value::Missing,
    }
}

/// The field an expression is, where it is one.
pub open spec fn as_field(is: Kind) -> Option<Raw> {
    match is {
        Kind::Field(p) => Some(p),
        _ => None,
    }
}

/// The pattern of a `/regex/`.
pub open spec fn as_regex(is: Kind) -> Option<Text> {
    match is {
        Kind::Regex(p) => Some(p@),
        _ => None,
    }
}

/// The text of a string literal that has one reading.
pub open spec fn literal_text(part: Part) -> Option<Text> {
    match part.is {
        Kind::Text(of) => if of@.len() == 1 {
            Some(of@[0]@)
        } else {
            None
        },
        _ => None,
    }
}

// ---- Letter case ------------------------------------------------------------
/// A text that every case folding folds alike.
pub open spec fn folds_alike(t: Text) -> bool {
    forall|i: int|
        0 <= i < t.len() ==> {
            let c = #[trigger] t[i];
            c <= '\x7f' && c != 'k' && c != 'K' && c != 's' && c != 'S'
        }
}

/// A letter, which has another case.
pub open spec fn lettered(c: char) -> bool {
    is_alphabetic(c) && (!is_ascii(c) || is_ascii_alphabetic(c))
}

/// Whether a text has a letter: one without has no case.
pub open spec fn cased(t: Text) -> bool {
    exists|i: int| 0 <= i < t.len() && lettered(#[trigger] t[i])
}

/// The same of a pattern, in which a class of digits or of white space, and an
/// escaped sign, are no letters.
pub open spec fn pattern_cased(p: Text) -> bool
    decreases p.len(), 1nat,
{
    if p.len() == 0 {
        false
    } else if p[0] == '\\' {
        escaped_cased(p.drop_first())
    } else {
        is_alphabetic(p[0]) || pattern_cased(p.drop_first())
    }
}

/// The same behind a backslash.
pub open spec fn escaped_cased(p: Text) -> bool
    decreases p.len(), 0nat,
{
    p.len() > 0 && ((!class_escape(p[0]) && is_alphabetic(p[0])) || pattern_cased(p.drop_first()))
}

/// `\d`, `\s`, `\b` and their like.
pub open spec fn class_escape(c: char) -> bool {
    c == 'd' || c == 'D' || c == 's' || c == 'S' || c == 'b' || c == 'B' || c == 'A' || c == 'z'
        || c == 'n' || c == 'r' || c == 't' || c == 'f' || c == 'v'
}

/// The case a comparison or a pattern of text is made in: "A rule compares text
/// with its letter case. `nocase` ignores case … Which case folding `nocase`
/// uses is open, except beside a text that both fold alike. Search ignores case
/// by default, and a setting of the screen changes it, so its comparisons of
/// text … are open". A text without letters has no case.
pub open spec fn case_of(q: Asked, nocase: bool, beside: Option<Text>) -> words::Case {
    if beside is Some && !cased(beside->Some_0) {
        words::Case::Exact
    } else if nocase {
        if beside is Some && folds_alike(beside->Some_0) {
            words::Case::Ascii
        } else if second(q.world.env, "yaral:case_folding"@) {
            words::Case::Simple
        } else {
            words::Case::Ascii
        }
    } else if q.search && second(q.world.env, "yaral:search_case"@) {
        words::Case::Simple
    } else {
        words::Case::Exact
    }
}

/// The case of a comparison: `nocase` is for text "and not in an enum
/// comparison". A number has none.
pub open spec fn case_between(q: Asked, nocase: bool, left: Part, right: Part) -> words::Case {
    let (a, b) = (sort_of(q, left), sort_of(q, right));
    let named = |s: Sort, other: Part|
        s is Enum && literal_text(other) is Some && s->Enum_0.contains(literal_text(other)->Some_0);
    if a is Plain || b is Plain || (a is Enum && b is Enum) || named(a, right) || named(b, left) {
        words::Case::Exact
    } else {
        let beside = if literal_text(right) is Some {
            literal_text(right)
        } else {
            literal_text(left)
        };
        case_of(q, nocase, beside)
    }
}

// ---- Tests ------------------------------------------------------------------
/// Whether a test of one value with another holds, an undecided one not.
pub open spec fn passes(
    q: Asked,
    op: means::Op,
    case: words::Case,
    v: Value,
    against: Value,
    both_missing: Truth,
    convert: Option<words::As>,
) -> bool {
    let p = means::Test {
        test: means::Term::Const(v),
        op,
        values: Seq::empty(),
        matches: means::Choice::Set(words::Quantor::Any),
        case: means::Choice::Set(case),
        convert: match convert {
            Some(a) => Some(means::Choice::Set(a)),
            None => None,
        },
        elements: means::Choice::Set(words::Elements::Any),
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(both_missing),
    };
    test(q.world.env, Map::empty(), p, v, seq![against]) is True
}

/// `=` without case conversion: "`=` compares the whole value".
pub open spec fn equals(q: Asked, case: words::Case, a: Value, b: Value) -> bool {
    passes(q, means::Op::Eq, case, a, b, Truth::False, None)
}

/// A comparison of two values. `!=` is `not =`: "a test therefore never sees a
/// missing value". Two enums that are both absent are the same value, the one
/// numbered 0.
pub open spec fn compared(
    q: Asked,
    sign: Sign,
    case: words::Case,
    a: Value,
    b: Value,
    enums: bool,
    time: bool,
) -> bool {
    // "The page compares the bounds of a window with a timestamp's text."
    let convert = if time {
        Some(words::As::Time)
    } else {
        None
    };
    let both = if enums {
        Truth::True
    } else {
        Truth::False
    };
    let order = |op: means::Op| passes(q, op, case, a, b, Truth::False, convert);
    match sign {
        Sign::Eq => passes(q, means::Op::Eq, case, a, b, both, convert),
        Sign::Ne => !passes(q, means::Op::Eq, case, a, b, both, convert),
        Sign::Lt => order(means::Op::Lt),
        Sign::Le => order(means::Op::Le),
        Sign::Gt => order(means::Op::Gt),
        Sign::Ge => order(means::Op::Ge),
    }
}

/// A pattern without a leading `(?i)`, and the case it is asked in: the flag
/// says its own, and a pattern without letters has none.
pub open spec fn cased_pattern(q: Asked, pattern: Text, nocase: bool) -> (Text, words::Case) {
    if pattern.len() >= 4 && pattern.take(4) == "(?i)"@ {
        (pattern.skip(4), words::Case::Simple)
    } else if !pattern_cased(pattern) {
        (pattern, words::Case::Exact)
    } else {
        (pattern, case_of(q, nocase, None))
    }
}

/// A regular expression test: "a `/regex/` matches anywhere in" the value.
pub open spec fn matches_pattern(q: Asked, v: Value, pattern: Text, nocase: bool) -> bool {
    let (pattern, case) = cased_pattern(q, pattern, nocase);
    passes(q, regex(), case, v, Value::Str(pattern), Truth::False, None)
}

/// RE2, anywhere in the value.
pub open spec fn regex() -> means::Op {
    means::Op::Regex(
        means::Choice::Set(words::Dialect::Re2),
        Seq::empty(),
        means::Choice::Set(words::Span::Part),
    )
}

/// The pattern that a function's argument writes, as a string or between
/// slashes.
pub open spec fn pattern_text(env: Env, part: Part) -> Option<Text> {
    match part.is {
        Kind::Regex(p) => Some(p@),
        Kind::Text(of) => if of@.len() > 0 {
            Some(reading(env, of@))
        } else {
            None
        },
        _ => None,
    }
}

/// Whether one value of `in` meets one of the list's.
pub open spec fn meets(
    q: Asked,
    within: Within,
    listed_only: bool,
    nocase: bool,
    case: words::Case,
    v: Value,
    item: Value,
) -> bool {
    let cidr = passes(q, means::Op::Cidr, words::Case::Exact, v, item, Truth::False, None);
    let pattern = passes(q, regex(), case_of(q, nocase, None), v, item, Truth::False, None);
    let equal = equals(q, case, v, item);
    match within {
        Within::Cidr => cidr,
        Within::Regex => pattern,
        // "Of a data table's column without `regex` or `cidr`, which of them is
        // open."
        Within::Plain => if listed_only {
            equal
        } else if (q.world.env.opened)("yaral:column_type"@).nth == 1 {
            cidr
        } else if (q.world.env.opened)("yaral:column_type"@).nth == 2 {
            pattern
        } else {
            equal
        },
    }
}

/// `v in %list`, `v in cidr %table.column`: some row of the list, or of the
/// table, meets it. A list is a table of one column, `value`.
pub open spec fn contained(
    q: Asked,
    within: Within,
    nocase: bool,
    case: words::Case,
    v: Value,
    right: Kind,
) -> bool {
    let (table, col) = match right {
        Kind::List(name) => (name@, "value"@),
        Kind::Column(table, col) => (table@, col@),
        _ => (Seq::empty(), Seq::empty()),
    };
    let rows = (q.world.env.references)(table);
    exists|i: int|
        0 <= i < rows.len() && meets(
            q,
            within,
            right is List,
            nocase,
            case,
            v,
            column(Value::Map(stored(#[trigger] rows[i])), col),
        )
}

// ---- Grouped fields of Search -----------------------------------------------
/// The steps a dotted name writes, `word` gathered so far.
pub open spec fn names(t: Text, word: Text) -> Seq<Written>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![Written::Name(word)]
    } else if t[0] == '.' {
        seq![Written::Name(word)] + names(t.drop_first(), Seq::empty())
    } else {
        names(t.drop_first(), word.push(t[0]))
    }
}

/// The fields a grouped field stands for, as the page "UDM Search syntax" lists
/// them.
pub open spec fn grouped(name: Text) -> Option<Seq<Text>> {
    let name = name.map_values(|c: char| opentide_semantics::text::ascii_lower(c));
    if name == "domain"@ {
        Some(
            seq![
                "about.administrative_domain"@,
                "about.asset.network_domain"@,
                "network.dns.questions.name"@,
                "network.dns_domain"@,
                "principal.administrative_domain"@,
                "principal.asset.network_domain"@,
                "target.administrative_domain"@,
                "target.asset.hostname"@,
                "target.asset.network_domain"@,
                "target.hostname"@,
            ],
        )
    } else if name == "email"@ {
        Some(
            seq![
                "intermediary.user.email_addresses"@,
                "network.email.from"@,
                "network.email.to"@,
                "principal.user.email_addresses"@,
                "security_result.about.user.email_addresses"@,
                "target.user.email_addresses"@,
            ],
        )
    } else if name == "file_path"@ {
        Some(
            seq![
                "principal.file.full_path"@,
                "principal.process.file.full_path"@,
                "principal.process.parent_process.file.full_path"@,
                "target.file.full_path"@,
                "target.process.file.full_path"@,
                "target.process.parent_process.file.full_path"@,
            ],
        )
    } else if name == "hash"@ {
        Some(
            seq![
                "about.file.md5"@,
                "about.file.sha1"@,
                "about.file.sha256"@,
                "principal.process.file.md5"@,
                "principal.process.file.sha1"@,
                "principal.process.file.sha256"@,
                "security_result.about.file.sha256"@,
                "target.file.md5"@,
                "target.file.sha1"@,
                "target.file.sha256"@,
                "target.process.file.md5"@,
                "target.process.file.sha1"@,
                "target.process.file.sha256"@,
            ],
        )
    } else if name == "hostname"@ {
        Some(
            seq![
                "intermediary.hostname"@,
                "observer.hostname"@,
                "principal.asset.hostname"@,
                "principal.hostname"@,
                "src.asset.hostname"@,
                "src.hostname"@,
                "target.asset.hostname"@,
                "target.hostname"@,
            ],
        )
    } else if name == "ip"@ {
        Some(
            seq![
                "intermediary.ip"@,
                "observer.ip"@,
                "principal.artifact.ip"@,
                "principal.asset.ip"@,
                "principal.ip"@,
                "src.artifact.ip"@,
                "src.asset.ip"@,
                "src.ip"@,
                "target.artifact.ip"@,
                "target.asset.ip"@,
                "target.ip"@,
            ],
        )
    } else if name == "namespace"@ {
        Some(seq!["principal.namespace"@, "src.namespace"@, "target.namespace"@])
    } else if name == "process_id"@ {
        Some(
            seq![
                "principal.process.parent_process.pid"@,
                "principal.process.parent_process.product_specific_process_id"@,
                "principal.process.pid"@,
                "principal.process.product_specific_process_id"@,
                "target.process.parent_process.pid"@,
                "target.process.parent_process.product_specific_process_id"@,
                "target.process.pid"@,
                "target.process.product_specific_process_id"@,
            ],
        )
    } else if name == "user"@ {
        Some(
            seq![
                "about.user.userid"@,
                "observer.user.userid"@,
                "principal.user.user_display_name"@,
                "principal.user.userid"@,
                "principal.user.windows_sid"@,
                "src.user.userid"@,
                "target.user.user_display_name"@,
                "target.user.userid"@,
                "target.user.windows_sid"@,
            ],
        )
    } else {
        None
    }
}

/// The grouped field a part names, in Search.
pub open spec fn group_named(q: Asked, part: Part) -> Option<Seq<Text>> {
    match part.is {
        Kind::Word(n) => if q.search {
            grouped(n@)
        } else {
            None
        },
        _ => None,
    }
}

/// The values of all the fields of a group. A field that is not there has its
/// zero value, and an empty list has none.
pub open spec fn group_values(q: Asked, fields: Seq<Text>) -> Seq<Value> {
    fields.map_values(
        |f: Text|
            listed(
                (q.read)(Read::Elements(typed_path(Seq::empty(), names(f, Seq::empty())), false)),
            ),
    ).flatten()
}

// ---- Boxes ------------------------------------------------------------------
/// What nobody lowers answers: the vendor's answer for a name and arguments.
pub open spec fn boxed(q: Asked, name: Text, args: Seq<Value>) -> Value {
    answer(q.world.env, name, args)
}

/// A field's value, or, `whole`, a repeated field's as one list; a box where the
/// path names no field.
pub open spec fn field_worth(q: Asked, raw: Raw, at: ByteSpan, whole: bool) -> Value {
    if unnamed(q, raw) {
        boxed(q, "yaral"@, seq![Value::Str(source_at(q.text, at))])
    } else if whole {
        (q.read)(Read::Whole(path_of(raw)))
    } else {
        (q.read)(Read::Field(path_of(raw)))
    }
}

/// The arguments of the box of a part: every field, data table column, variable
/// and count in it, in the order the query writes them, and then its text, which
/// says what is asked of them.
pub open spec fn box_args(q: Asked, part: Part) -> Seq<Value> {
    let reads = pre_order(part).filter(
        |p: Part| p.is is Field || p.is is Column || p.is is Variable || p.is is Count,
    );
    reads.map_values(
        |p: Part|
            match p.is {
                Kind::Field(f) => field_worth(q, f, p.at, false),
                Kind::Column(t, c) => (q.read)(Read::Column(t@, c@)),
                Kind::Variable(n) => (q.read)(Read::Variable(n@)),
                Kind::Count(n) => (q.read)(Read::Count(n@)),
                _ => Value::Missing,
            },
    ).push(Value::Str(source_at(q.text, part.at)))
}

/// The box of a part, by a name.
pub open spec fn part_box(q: Asked, part: Part, name: Text) -> Value {
    boxed(q, name, box_args(q, part))
}

/// A function of arrays, which reads a repeated field as its list.
pub open spec fn of_lists(name: Text) -> bool {
    name.len() >= 7 && name.take(7) == "arrays."@
}

/// Whether a call reads its arguments' values alone, and gives the same for the
/// same: it is no aggregate and no `group`, does not read the time of the run,
/// has a row that does not say otherwise, names no argument and leaves none
/// out, and takes no field as a list.
pub open spec fn plain_call(q: Asked, c: Call) -> bool {
    let name = c.name@;
    &&& !aggregate(name) && name != "group"@
    &&& name != "timestamp.current_seconds"@ && name != "timestamp.now"@
    &&& (q.row)(name) is Some && (q.row)(name) != Some(Row::Box(false))
    &&& forall|i: int|
        0 <= i < c.args@.len() ==> {
            let a = #[trigger] c.args@[i];
            &&& a.name is None && a.value is Some
            &&& !(of_lists(name) && (i == 0 || name == "arrays.concat"@) && as_field(
                crate::yaral::expr::itself_of(a.value->Some_0).is,
            ) is Some)
        }
}

/// Whether a part, apart from what is in it, reads no more than a box of it has.
/// A bare word, a list, each element of a list, the window and what the reader
/// does not follow are read another way.
pub open spec fn reads_its_own(q: Asked, part: Part) -> bool {
    match part.is {
        Kind::Word(_) | Kind::List(_) | Kind::In(..) | Kind::Each(..) => false,
        Kind::Deep(..) | Kind::Write(_) | Kind::Bound(_) | Kind::Broken(_) => false,
        Kind::Field(p) => !unnamed(q, p) && !(q.unread)(Read::Field(path_of(p))),
        Kind::Column(t, c) => !(q.unread)(Read::Column(t@, c@)),
        Kind::Variable(n) => !(q.unread)(Read::Variable(n@)),
        Kind::Count(n) => !(q.unread)(Read::Count(n@)),
        Kind::Call(c) => plain_call(q, c),
        _ => true,
    }
}

/// Whether a box of a part is asked all that the part reads: its fields, data
/// table columns, variables and counts, and its text. Where something in it
/// reads the event another way, the box declares nothing, and nothing is said of
/// a query that has it.
pub open spec fn steady(q: Asked, part: Part) -> bool {
    forall|i: int|
        0 <= i < pre_order(part).len() ==> reads_its_own(q, #[trigger] pre_order(part)[i])
}

// ---- Functions that a row writes --------------------------------------------
/// The argument a hole `{"arg": n}` of a row stands for.
pub open spec fn hole(j: formal::Json) -> Option<int> {
    match j {
        formal::Json::Object(of) => if of.len() == 1 && of[0].0 == "arg"@ && of[0].1 is Int {
            Some(of[0].1->Int_0)
        } else {
            None
        },
        _ => None,
    }
}

/// The name a row's expression reads its argument `n` by.
pub open spec fn name_of(n: nat) -> Text {
    Seq::new(n + 1, |i: int| 'a')
}

/// A row's expression with each hole reading a name, and each `"case": "exact"`
/// the case the call asks.
pub open spec fn holed(j: formal::Json, case: Text) -> formal::Json
    decreases j,
{
    match j {
        formal::Json::List(of) => formal::Json::List(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        holed(of[i], case)
                    } else {
                        formal::Json::Null
                    },
            ),
        ),
        formal::Json::Object(of) => if hole(j) is Some {
            formal::Json::Object(
                seq![("param"@, formal::Json::Str(name_of(hole(j)->Some_0 as nat)))],
            )
        } else {
            formal::Json::Object(
                Seq::new(
                    of.len(),
                    |i: int|
                        if 0 <= i < of.len() {
                            if of[i].0 == "case"@ && of[i].1 == formal::Json::Str("exact"@) {
                                (of[i].0, formal::Json::Str(case))
                            } else {
                                (of[i].0, holed(of[i].1, case))
                            }
                        } else {
                            (Seq::empty(), formal::Json::Null)
                        },
                ),
            )
        },
        _ => j,
    }
}

/// Whether a call has an argument for every hole of a row.
pub open spec fn fits(j: formal::Json, n: nat) -> bool
    decreases j,
{
    match j {
        formal::Json::List(of) => forall|i: int| 0 <= i < of.len() ==> fits(#[trigger] of[i], n),
        formal::Json::Object(of) => if hole(j) is Some {
            0 <= hole(j)->Some_0 < n
        } else {
            forall|i: int| 0 <= i < of.len() ==> fits((#[trigger] of[i]).1, n)
        },
        _ => true,
    }
}

/// The first `n` arguments, each under its name.
pub open spec fn under_names(args: Seq<Value>, n: nat) -> Map<Text, Value>
    decreases n,
{
    if n == 0 {
        Map::empty()
    } else {
        under_names(args, (n - 1) as nat).insert(name_of((n - 1) as nat), args[n - 1])
    }
}

/// Where a row's expression is worth something: its names are the arguments.
pub open spec fn given_to(args: Seq<Value>) -> Scope {
    Scope {
        params: under_names(args, args.len()),
        ..Scope::empty(Site { run: RunId::Nth(0), way: Seq::empty() })
    }
}

/// What a `term =` row is worth of some arguments.
pub open spec fn row_value(q: Asked, row: formal::Json, args: Seq<Value>) -> Value {
    let x = choose|x: means::Term| says_term(holed(row, "exact"@), x);
    match term(q.world, x, given_to(args)) {
        Ok(v) => v,
        Err(_) => Value::Missing,
    }
}

/// Whether a `test =` row holds of some arguments, in a case.
pub open spec fn row_holds(q: Asked, row: formal::Json, args: Seq<Value>, case: Text) -> bool {
    let p = choose|p: means::Predicate| says(holed(row, case), p);
    pred(q.world, p, given_to(args)) matches Ok(t) && t is True
}

/// The word of a case.
pub open spec fn case_word(case: words::Case) -> Text {
    match case {
        words::Case::Exact => "exact"@,
        words::Case::Ascii => "ascii"@,
        words::Case::Simple => "simple"@,
        words::Case::Full => "full"@,
    }
}

// ---- Functions written by hand ----------------------------------------------
/// A replacement of RE2 as the semantics writes it: "You can use
/// backslash-escaped digits (\1 to \9) within replacementText to insert text
/// matching the corresponding parenthesized group … Use \0 to refer to the
/// entire matching text", and `$` is itself.
pub open spec fn replacement(t: Text) -> Text
    decreases t.len(),
{
    if t.len() == 0 {
        t
    } else if t[0] == '$' {
        seq!['$', '$'] + replacement(t.drop_first())
    } else if t[0] == '\\' && t.len() > 1 {
        let rest = replacement(t.skip(2));
        if '0' <= t[1] <= '9' {
            seq!['$', '{', t[1], '}'] + rest
        } else {
            seq![t[1]] + rest
        }
    } else {
        seq![t[0]] + replacement(t.drop_first())
    }
}

/// How many groups of a pattern capture.
pub open spec fn groups(pattern: Text) -> nat {
    match read_pattern(words::Dialect::Re2, pattern, Seq::empty(), words::Case::Exact, Asks::Part) {
        Some(of) => of.groups,
        None => 0,
    }
}

/// Whether GoogleSQL and `strftime` read each element of a format alike.
pub open spec fn plain_format(format: Text) -> bool
    decreases format.len(),
{
    if format.len() == 0 {
        true
    } else if format[0] != '%' || format.len() == 1 {
        format[0] != '%' && plain_format(format.drop_first())
    } else {
        "aAbBdeFHIjmMpRSTuUwWyY%"@.contains(format[1]) && plain_format(format.skip(2))
    }
}

/// The first argument from `i` on that is neither absent nor `""`, else `""`:
/// "returns the value of the first expression that does not evaluate to an
/// empty string … If all arguments evaluate to an empty string, the function
/// call returns an empty string."
pub open spec fn coalesced(q: Asked, args: Seq<Value>, i: nat) -> Value
    decreases args.len() - i,
{
    let empty = Value::Str(Seq::empty());
    if i >= args.len() {
        empty
    } else if !(args[i as int] is Missing) && !equals(
        q,
        words::Case::Exact,
        args[i as int],
        empty,
    ) {
        args[i as int]
    } else {
        coalesced(q, args, i + 1)
    }
}

/// A value, or another where it is absent.
pub open spec fn or_else(env: Env, v: Value, other: Value) -> Value {
    applied(env, means::Function::Coalesce { empty: means::Choice::Set(false) }, seq![v, other])
}

/// The part or the text of a time: `timestamp.get_*(seconds, …)`. "If omitted,
/// the default is "GMT"."
pub open spec fn of_time(
    q: Asked,
    name: Text,
    args: Seq<Argument>,
    given: Seq<Value>,
    otherwise: Value,
) -> Value {
    let env = q.world.env;
    let stamped = name == "timestamp.get_timestamp"@;
    // Where the zone is written: behind the seconds, or behind the format.
    let at: int = if stamped {
        2
    } else {
        1
    };
    let text = |i: int|
        match args[i].value {
            Some(v) => literal_text(v),
            None => None,
        };
    let format = if stamped && args.len() > 1 {
        text(1)
    } else {
        Some("%F %T"@)
    };
    let in_zone = if args.len() > at {
        match text(at) {
            Some(z) => zone(z),
            None => None,
        }
    } else {
        Some("UTC"@)
    };
    if args.len() < 1 || args.len() > at + 1 || format is None || in_zone is None {
        otherwise
    } else {
        let z = means::Choice::Set(in_zone->Some_0);
        let time = applied(env, converted(words::Kind::Time, Some(1_000_000_000)), seq![given[0]]);
        let part = |part: words::DatePart|
            applied(env, means::Function::DatePart { part, zone: z }, seq![time]);
        let shown = |format: Text, t: Value|
            applied(env, means::Function::FormatTime { format, zone: z }, seq![t]);
        // "Sunday" is 1; the semantics' Monday is 1.
        let after_sunday = applied(
            env,
            means::Function::Modulo { result: means::Choice::Set(words::Whole::Truncate) },
            seq![part(words::DatePart::Weekday), Value::Int(7)],
        );
        let f = format->Some_0;
        if name == "timestamp.get_date"@ {
            shown("%Y-%m-%d"@, time)
        } else if name == "timestamp.get_hour"@ {
            part(words::DatePart::Hour)
        } else if name == "timestamp.get_minute"@ {
            part(words::DatePart::Minute)
        } else if name == "timestamp.get_day_of_week"@ {
            // "an integer in the range [1, 7] representing the day of week
            // starting with Sunday."
            applied(env, means::Function::Add, seq![after_sunday, Value::Int(1)])
        } else if name == "timestamp.get_week"@ {
            // "Weeks begin with Sunday. Dates before the first Sunday of the
            // year are in week 0."
            applied(env, converted(words::Kind::Int, None), seq![shown("%U"@, time)])
        } else if f == "DATE"@ {
            shown("%F"@, time)
        } else if f == "YEAR"@ {
            shown("%Y"@, time)
        } else if f == "SECOND"@ {
            shown("%F %T"@, time)
        } else if f == "MINUTE"@ {
            shown("%F %H:%M"@, time)
        } else if f == "HOUR"@ {
            shown("%F %H"@, time)
        } else if f == "MONTH"@ {
            shown("%Y-%m"@, time)
        } else if f == "WEEK"@ && weeks_in(in_zone->Some_0) {
            // The day its week starts on.
            let day = Value::Duration(86_400int * 1_000_000_000int);
            let back = applied(env, means::Function::Multiply, seq![after_sunday, day]);
            shown("%F"@, applied(env, means::Function::Subtract, seq![time, back]))
        } else if f != "WEEK"@ && plain_format(f) {
            shown(f, time)
        } else {
            otherwise
        }
    }
}

/// The functions whose row says `code =`, from their pages: `given` has the
/// arguments' values, `otherwise` the box of a call that is not one of the
/// forms here.
pub open spec fn coded(
    q: Asked,
    c: Call,
    at: ByteSpan,
    given: Seq<Value>,
    otherwise: Value,
) -> Value {
    let env = q.world.env;
    let name = c.name@;
    let args = c.args@;
    let n = args.len();
    let arg = |i: int| args[i].value->Some_0;
    let exact = words::Case::Exact;
    let empty = Value::Str(Seq::empty());
    if name == "re.capture"@ || name == "re.capture_all"@ {
        // "If the regular expression contains 0 capture groups, the function
        // returns the first entire matching substring. If … 1 capture group, it
        // returns the first matching substring for the capture group."
        let p = pattern_text(env, arg(1));
        if n == 2 && p is Some && groups(cased_pattern(q, p->Some_0, c.nocase).0) <= 1 {
            let (pattern, case) = cased_pattern(q, p->Some_0, c.nocase);
            applied(
                env,
                means::Function::Capture {
                    pattern,
                    dialect: means::Choice::Set(words::Dialect::Re2),
                    case: means::Choice::Set(case),
                    flags: Seq::empty(),
                    group: Some(means::CaptureGroup::Number(groups(pattern))),
                    no_match: means::Choice::Set(words::NoMatch::Empty),
                    all: means::Choice::Set(name == "re.capture_all"@),
                    max: None,
                },
                seq![given[0]],
            )
        } else {
            otherwise
        }
    } else if name == "re.replace"@ {
        // "Performs a regular expression replacement."
        let p = pattern_text(env, arg(1));
        if n == 3 && p is Some && literal_text(arg(2)) is Some {
            let (pattern, case) = cased_pattern(q, p->Some_0, c.nocase);
            let with = replacement(literal_text(arg(2))->Some_0);
            applied(
                env,
                means::Function::Replace {
                    dialect: Some((means::Choice::Set(words::Dialect::Re2), Seq::empty())),
                    case: means::Choice::Set(case),
                    first: means::Choice::Set(false),
                },
                seq![given[0], Value::Str(pattern), Value::Str(with)],
            )
        } else {
            otherwise
        }
    } else if name == "arrays.length"@ {
        // "Returns the number of repeated field elements. If multiple repeated
        // fields are along the path, returns the total number."
        if n != 1 {
            otherwise
        } else if as_field(arg(0).is) is Some && !unnamed(q, as_field(arg(0).is)->Some_0) && exists|
            i: int,
        | #[trigger]
            repeats_at(path_of(as_field(arg(0).is)->Some_0).steps, i) {
            let all = Read::Elements(path_of(as_field(arg(0).is)->Some_0), false);
            Value::Int(listed((q.read)(all)).len() as int)
        } else {
            or_else(env, applied(env, means::Function::Size, seq![given[0]]), Value::Int(0))
        }
    } else if name == "strings.trim"@ || name == "strings.ltrim"@ || name == "strings.rtrim"@ {
        // "Trims leading and trailing white spaces from a given string. Also,
        // remove unwanted characters (specified by the cutset argument)". Whether
        // white space goes too where the cutset does not name it is open.
        if n != 2 || literal_text(arg(1)) is None {
            otherwise
        } else {
            let cut = literal_text(arg(1))->Some_0;
            let spaces = " \t\r\n"@;
            let side = if name == "strings.trim"@ {
                words::TextSide::Both
            } else if name == "strings.ltrim"@ {
                words::TextSide::Start
            } else {
                words::TextSide::End
            };
            let all_named = forall|i: int|
                0 <= i < spaces.len() ==> cut.contains(#[trigger] spaces[i]);
            let cut = if !all_named && second(env, "yaral:trimmed_space"@) {
                cut + spaces
            } else {
                cut
            };
            if cut.len() == 0 {
                given[0]
            } else {
                applied(
                    env,
                    means::Function::Trim { chars: Some(cut), side: means::Choice::Set(side) },
                    seq![given[0]],
                )
            }
        }
    } else if name == "strings.concat"@ {
        // "each of which can be a string, integer, or float." A string literal
        // is a text already.
        let texts = Seq::new(
            n,
            |i: int|
                if args[i].value is Some && arg(i).is is Text {
                    given[i]
                } else {
                    applied(env, converted(words::Kind::Str, None), seq![given[i]])
                },
        );
        applied(env, means::Function::Concat { missing: means::Choice::Set("spread"@) }, texts)
    } else if name == "strings.coalesce"@ {
        coalesced(q, given, 0)
    } else if name == "strings.split"@ {
        // "The default delimiter is a comma". "an empty delimiter" gives each
        // character.
        let by = if n == 2 {
            literal_text(arg(1))
        } else {
            Some(","@)
        };
        if n < 1 || n > 2 || by is None {
            otherwise
        } else if by->Some_0.len() == 0 {
            applied(
                env,
                means::Function::Capture {
                    pattern: "(?s)."@,
                    dialect: means::Choice::Set(words::Dialect::Re2),
                    case: means::Choice::Set(exact),
                    flags: Seq::empty(),
                    group: Some(means::CaptureGroup::Number(0)),
                    no_match: means::Choice::Set(words::NoMatch::Empty),
                    all: means::Choice::Set(true),
                    max: None,
                },
                seq![given[0]],
            )
        } else {
            applied(env, means::Function::Split, seq![given[0], Value::Str(by->Some_0)])
        }
    } else if name == "cast.as_string"@ {
        // "If you omit the default_string argument … the function returns an
        // empty string."
        if n < 1 || n > 2 {
            otherwise
        } else {
            let text = applied(env, converted(words::Kind::Str, None), seq![given[0]]);
            or_else(
                env,
                text,
                if n == 2 {
                    given[1]
                } else {
                    empty
                },
            )
        }
    } else if name == "arrays.join_string"@ {
        // "If no delimiter is provided, the empty string is used."
        if n < 1 || n > 2 {
            otherwise
        } else {
            let by = if n == 2 {
                given[1]
            } else {
                empty
            };
            applied(env, means::Function::Join, seq![given[0], by])
        }
    } else if name == "arrays.min"@ {
        // "Returns the smallest element in an array or zero if the array is
        // empty. If the second, optional argument is set to true, elements equal
        // to zero are ignored."
        let written = n == 2 && (arg(1).is is Text || arg(1).is is Regex || arg(1).is is Int || arg(
            1,
        ).is is Real || arg(1).is is Duration || arg(1).is is Bool);
        if !(n == 1 || written) {
            otherwise
        } else {
            let of = if n == 2 && arg(1).is == Kind::Bool(true) {
                Value::List(listed(given[0]).filter(|x: Value| !equals(q, exact, x, Value::Int(0))))
            } else {
                given[0]
            };
            let sorted = applied(env, means::Function::ListSort, seq![of]);
            let least = applied(env, means::Function::Get, seq![sorted, Value::Int(0)]);
            or_else(env, least, Value::Int(0))
        }
    } else if name == "math.round"@ {
        rounded(q, args, given, otherwise)
    } else if name == "timestamp.as_unix_seconds"@ {
        // "timestamp is a string … The format needs to be %F %T." What another
        // text gives is open.
        let in_zone = if n == 2 {
            match literal_text(arg(1)) {
                Some(z) => zone(z),
                None => None,
            }
        } else {
            Some("UTC"@)
        };
        if n < 1 || n > 2 || in_zone is None {
            otherwise
        } else {
            let time = applied(
                env,
                means::Function::ParseTime {
                    format: "%Y-%m-%d %H:%M:%S"@,
                    zone: means::Choice::Set(in_zone->Some_0),
                    on_fail: means::Choice::Set(words::OnFail::Missing),
                },
                seq![given[0]],
            );
            let seconds = seconds_of(env, time);
            or_else(env, seconds, (env.opened)("yaral:bad_time"@).value)
        }
    } else if {
        ||| name == "timestamp.get_date"@
        ||| name == "timestamp.get_day_of_week"@
        ||| name == "timestamp.get_hour"@
        ||| name == "timestamp.get_minute"@
        ||| name == "timestamp.get_week"@
        ||| name == "timestamp.get_timestamp"@
    } {
        of_time(q, name, args, given, otherwise)
    } else if name == "group"@ {
        // "Supported in: Search".
        if q.search {
            (q.read)(Read::Group(at))
        } else {
            otherwise
        }
    } else {
        otherwise
    }
}

/// `math.round(x, places)`: "Returns a value rounded to the nearest integer or
/// to the specified number of decimal places." Where a half goes is open, and so
/// is what the digits cut: the page gives 1.25 for two places of 1.2567.
pub open spec fn rounded(
    q: Asked,
    args: Seq<Argument>,
    given: Seq<Value>,
    otherwise: Value,
) -> Value {
    let env = q.world.env;
    let n = args.len();
    let places: int = if n == 2 && args[1].value is Some {
        match args[1].value->Some_0.is {
            Kind::Int(d) => d as int,
            _ => -1,
        }
    } else {
        -1
    };
    let half = if second(env, "yaral:round_half"@) {
        words::Half::Even
    } else {
        words::Half::Away
    };
    let round = |digits: int|
        applied(
            env,
            means::Function::Round { half: means::Choice::Set(half), digits },
            seq![given[0]],
        );
    if n == 1 {
        or_else(env, round(0), Value::Int(0))
    } else if !(0 <= places <= 15) {
        otherwise
    } else if !second(env, "yaral:round_digits"@) {
        or_else(env, round(places), Value::Int(0))
    } else {
        let tens = applied(
            env,
            converted(words::Kind::Real, None),
            seq![Value::Int(pow10(places))],
        );
        let shifted = applied(env, means::Function::Multiply, seq![given[0], tens]);
        let cut = applied(env, converted(words::Kind::Int, None), seq![shifted]);
        let divide = means::Function::Divide { result: means::Choice::Set(words::Quotient::Real) };
        or_else(env, applied(env, divide, seq![cut, tens]), Value::Int(0))
    }
}

/// Ten to a power.
pub open spec fn pow10(n: int) -> int
    decreases n,
{
    if n <= 0 {
        1
    } else {
        10 * pow10(n - 1)
    }
}

// ---- Arithmetic -------------------------------------------------------------
/// The function of an operator: "`/`" gives a float, "`%`" what is left.
pub open spec fn operation(operator: Operator) -> means::Function {
    match operator {
        Operator::Add => means::Function::Add,
        Operator::Subtract => means::Function::Subtract,
        Operator::Multiply => means::Function::Multiply,
        Operator::Divide => means::Function::Divide {
            result: means::Choice::Set(words::Quotient::Real),
        },
        Operator::Modulo => means::Function::Modulo {
            result: means::Choice::Set(words::Whole::Truncate),
        },
    }
}

/// How high the term of an operand is: a literal is 1, and each operator stands
/// one over the higher of what it joins. A field, a column or a variable can
/// stand higher than one column, as a time's whole seconds do, so its height is
/// the term's ([`Asked::high`]).
pub open spec fn height(q: Asked, part: Part) -> nat
    decreases part,
{
    match part.is {
        Kind::Int(_) | Kind::Real(_) | Kind::Duration(_) | Kind::Bool(_) => 1,
        Kind::Math(first, rest) => Seq::new(
            rest@.len(),
            |i: int|
                if 0 <= i < rest@.len() {
                    height(q, rest@[i].1)
                } else {
                    0
                },
        ).fold_left(
            height(q, *first),
            |h: nat, x: nat|
                if h > x {
                    h + 1
                } else {
                    x + 1
                },
        ),
        _ => (q.high)(part),
    }
}

// ---- What a condition means -------------------------------------------------
/// The order in which [`holds`] and [`worth`] ask each other of one part.
pub open spec fn connective(part: Part) -> nat {
    match part.is {
        Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Compare(..) | Kind::In(..) => 5,
        _ => 2,
    }
}

/// Whether a condition holds. "`and`, `or` and `not` are two-valued."
///
/// `depth` counts the expressions this one is in: past [`nest`] it is a box.
pub open spec fn holds(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 4nat,
{
    if depth >= nest() {
        is_true(part_box(q, part, "yaral"@))
    } else {
        match part.is {
            Kind::And(of) => forall|i: int|
                0 <= i < of@.len() ==> holds(q, #[trigger] of@[i], depth + 1),
            Kind::Or(of) => exists|i: int|
                0 <= i < of@.len() && holds(q, #[trigger] of@[i], depth + 1),
            Kind::Not(of) => !holds(q, *of, depth + 1),
            Kind::Compare(..) | Kind::In(..) | Kind::Call(_) => if eaches(part).len() > 0
                && q.bound is None {
                quantified(q, part, depth)
            } else {
                atom(q, part, depth)
            },
            Kind::Bool(b) => b,
            // "evaluated to true if at least N expressions from the list are
            // true."
            Kind::Of(least, of) => if of@.len() > 100 {
                is_true(part_box(q, part, "yaral"@))
            } else {
                let many = Seq::new(
                    of@.len(),
                    |i: int|
                        if 0 <= i < of@.len() {
                            holds(q, of@[i], depth + 1)
                        } else {
                            false
                        },
                ).filter(|b: bool| b).len();
                match least {
                    Least::Any => many >= 1,
                    Least::All => many >= of@.len(),
                    Least::Number(n) => many >= n,
                    Least::Past => false,
                }
            },
            _ => is_true(worth(q, part, depth + 1)),
        }
    }
}

/// Whether an `any` or `all` stands in a test of its own inside this one, in an
/// aggregate, or in the condition of an `if`: then it is not this test that it
/// quantifies.
pub open spec fn hides_each(part: Part) -> bool {
    let all = pre_order(part);
    exists|i: int|
        0 <= i < all.len() && match (#[trigger] all[i]).is {
            Kind::And(_)
            | Kind::Or(_)
            | Kind::Not(_)
            | Kind::Compare(..)
            | Kind::In(..)
            | Kind::Of(..) => i > 0 && eaches(all[i]).len() > 0,
            Kind::Call(c) => aggregate(c.name@) && eaches(all[i]).len() > 0,
            Kind::If(of) => of@.len() > 0 && eaches(of@[0]).len() > 0,
            _ => false,
        }
}

/// The `any` or `all` that a test is quantified by, the first in it: whether it
/// is `all`, and its path.
pub open spec fn quantifier(part: Part) -> (bool, Option<Raw>) {
    match eaches(part)[0].is {
        // Past the reader's depth, a path is the one part of a `Deep`.
        Kind::Each(all, of) => (
            all,
            match of.is {
                Kind::Deep(parts, _) => if parts@.len() > 0 && parts@[0].at == of.at {
                    as_field(parts@[0].is)
                } else {
                    None
                },
                is => as_field(is),
            },
        ),
        _ => (false, None),
    }
}

/// Whether a test with `any` or `all` can be asked of each element: the
/// quantifier is the test's own, and of a field with a list.
pub open spec fn quantifiable(q: Asked, part: Part) -> bool {
    let field = quantifier(part).1;
    !hides_each(part) && field is Some && !unnamed(q, field->Some_0) && repeated(
        path_of(field->Some_0),
    )
}

/// A test with `any` or `all` in it: it is asked of each element of the path
/// behind the first of them. "`any` and `all` test the list of the original
/// event." "What `any` or `all` give on an empty list is open": nothing to test,
/// or one absent element.
pub open spec fn quantified(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 3nat,
{
    let each = eaches(part)[0];
    let (all, field) = quantifier(part);
    if !quantifiable(q, part) {
        is_true(part_box(q, part, "yaral"@))
    } else {
        let padded = second(q.world.env, "yaral:empty_list"@);
        let values = listed((q.read)(Read::Elements(path_of(field->Some_0), padded)));
        if all {
            forall|i: int|
                0 <= i < values.len() ==> atom(
                    Asked { bound: Some((each.at, #[trigger] values[i])), ..q },
                    part,
                    depth,
                )
        } else {
            exists|i: int|
                0 <= i < values.len() && atom(
                    Asked { bound: Some((each.at, #[trigger] values[i])), ..q },
                    part,
                    depth,
                )
        }
    }
}

/// The name of the box that a comparison or a list test is by its form, where it
/// is one.
pub open spec fn boxed_atom(q: Asked, part: Part) -> Option<Text> {
    let other = Some("yaral"@);
    match part.is {
        Kind::Compare(left, sign, right, _) => {
            let (l, r) = (*left, *right);
            let equality = sign is Eq || sign is Ne;
            if group_named(q, l) is Some || group_named(q, r) is Some {
                // A grouped field is read for `=` and `!=` with a text that is
                // not empty, the group on the left.
                if group_named(q, l) is Some && equality && literal_text(r) is Some && literal_text(
                    r,
                )->Some_0.len() > 0 {
                    None
                } else {
                    other
                }
            } else if as_regex(r.is) is Some || as_regex(l.is) is Some {
                if equality {
                    None
                } else {
                    other
                }
            } else if (sort_of(q, l) is Enum || sort_of(q, r) is Enum) && !equality {
                // "what is before or after one goes by numbers the catalogue
                // does not have, and is a box."
                Some("yaral.enum_order"@)
            } else {
                None
            }
        },
        Kind::In(left, _, right, _) => if (right.is is List || right.is is Column) && group_named(
            q,
            *left,
        ) is None {
            None
        } else {
            other
        },
        _ => None,
    }
}

/// A comparison, a list test or a call, as a condition.
pub open spec fn atom(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 2nat,
{
    if boxed_atom(q, part) is Some {
        is_true(part_box(q, part, boxed_atom(q, part)->Some_0))
    } else {
        atom_read(q, part, depth)
    }
}

/// The same where the form is one that is read.
pub open spec fn atom_read(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 1nat,
{
    match part.is {
        Kind::Compare(left, sign, right, nocase) => {
            let (l, r) = (*left, *right);
            if group_named(q, l) is Some {
                // Some field of the group equals the text.
                let values = group_values(q, group_named(q, l)->Some_0);
                let text = literal_text(r)->Some_0;
                let some = exists|i: int|
                    0 <= i < values.len() && equals(
                        q,
                        case_of(q, nocase, Some(text)),
                        #[trigger] values[i],
                        Value::Str(text),
                    );
                if sign is Eq {
                    some
                } else {
                    !some
                }
            } else if as_regex(r.is) is Some || as_regex(l.is) is Some {
                // "`=` compares the whole value and a `/regex/` matches anywhere
                // in it."
                let found = if as_regex(r.is) is Some {
                    matches_pattern(q, worth(q, l, depth + 1), as_regex(r.is)->Some_0, nocase)
                } else {
                    matches_pattern(q, worth(q, r, depth + 1), as_regex(l.is)->Some_0, nocase)
                };
                if sign is Eq {
                    found
                } else {
                    !found
                }
            } else {
                compared(
                    q,
                    sign,
                    case_between(q, nocase, l, r),
                    worth(q, l, depth + 1),
                    worth(q, r, depth + 1),
                    sort_of(q, l) is Enum && sort_of(q, r) is Enum,
                    (l.is is Bound && r.is is Text) || (r.is is Bound && l.is is Text),
                )
            }
        },
        Kind::In(left, within, right, nocase) => {
            let l = *left;
            let case = if sort_of(q, l) is Text {
                case_of(q, nocase, None)
            } else {
                words::Case::Exact
            };
            contained(q, within, nocase, case, worth(q, l, depth + 1), right.is)
        },
        Kind::Call(_) => is_true(call_worth(q, part, depth)),
        _ => is_true(part_box(q, part, "yaral"@)),
    }
}

/// What an expression is worth.
pub open spec fn worth(q: Asked, part: Part, depth: nat) -> Value
    decreases part, connective(part),
{
    if depth >= nest() {
        part_box(q, part, "yaral"@)
    } else if q.bound is Some && q.bound->Some_0.0 == part.at {
        q.bound->Some_0.1
    } else {
        match part.is {
            Kind::Text(_) | Kind::Regex(_) | Kind::Int(_) | Kind::Real(_) => literal(
                q.world.env,
                part.is,
            ),
            Kind::Duration(_) | Kind::Bool(_) => literal(q.world.env, part.is),
            Kind::Field(p) => field_worth(q, p, part.at, false),
            Kind::Column(t, c) => (q.read)(Read::Column(t@, c@)),
            Kind::Variable(n) => (q.read)(Read::Variable(n@)),
            Kind::Count(n) => (q.read)(Read::Count(n@)),
            Kind::Bound(start) => (q.read)(Read::Bound(start)),
            Kind::Call(_) => call_worth(q, part, depth),
            Kind::Math(first, rest) => if rest@.len() >= 40 {
                part_box(q, part, "yaral"@)
            } else if height(q, part) > 22 {
                part_box(q, part, "yaral.nesting"@)
            } else {
                Seq::new(
                    rest@.len(),
                    |i: int|
                        if 0 <= i < rest@.len() {
                            (rest@[i].0, worth(q, rest@[i].1, depth + 1))
                        } else {
                            (Operator::Add, Value::Missing)
                        },
                ).fold_left(
                    worth(q, *first, depth + 1),
                    |a: Value, x: (Operator, Value)|
                        applied(q.world.env, operation(x.0), seq![a, x.1]),
                )
            },
            Kind::Minus(of) => applied(
                q.world.env,
                means::Function::Subtract,
                seq![Value::Int(0), worth(q, *of, depth + 1)],
            ),
            // `!x` as a value is on no page; `not x` is the condition's truth.
            Kind::Not(_) => if source_at(q.text, part.at).len() > 0 && source_at(q.text, part.at)[0]
                == '!' {
                part_box(q, part, "yaral"@)
            } else {
                Value::Bool(holds(q, part, depth + 1))
            },
            Kind::And(_) | Kind::Or(_) | Kind::Compare(..) | Kind::In(..) => Value::Bool(
                holds(q, part, depth + 1),
            ),
            // "omit the ELSE_CLAUSE if the data type is integer or a float. If
            // omitted, the ELSE_CLAUSE evaluates to 0."
            Kind::If(of) => if 2 <= of@.len() <= 3 {
                if holds(q, of@[0], depth + 1) {
                    worth(q, of@[1], depth + 1)
                } else if of@.len() == 3 {
                    worth(q, of@[2], depth + 1)
                } else {
                    Value::Int(0)
                }
            } else {
                part_box(q, part, "yaral"@)
            },
            Kind::Array(of) => if of@.len() > 1000 {
                part_box(q, part, "yaral"@)
            } else {
                Value::List(
                    Seq::new(
                        of@.len(),
                        |i: int|
                            if 0 <= i < of@.len() {
                                worth(q, of@[i], depth + 1)
                            } else {
                                Value::Missing
                            },
                    ),
                )
            },
            _ => part_box(q, part, "yaral"@),
        }
    }
}

/// The depth at which the arguments of a box are read, where nearly nothing
/// more is.
pub open spec fn low(depth: nat) -> nat {
    (if depth > nest() - 2 {
        depth
    } else {
        (nest() - 2) as nat
    }) + 1
}

/// What a call is worth.
pub open spec fn call_worth(q: Asked, part: Part, depth: nat) -> Value
    decreases part, 0nat,
{
    match part.is {
        Kind::Call(c) => {
            let name = c.name@;
            let args = c.args@;
            let n = args.len();
            let named = exists|i: int| 0 <= i < n && (#[trigger] args[i]).name is Some;
            let valued = forall|i: int| 0 <= i < n ==> (#[trigger] args[i]).value is Some;
            let low = low(depth);
            let otherwise = boxed(
                q,
                name,
                Seq::new(
                    n,
                    |i: int|
                        if 0 <= i < n && args[i].value is Some {
                            worth(q, args[i].value->Some_0, low)
                        } else {
                            Value::Str("*"@)
                        },
                ),
            );
            // "Both sides of `arrays.concat` are lists; of the others only the
            // first": a repeated field there is its list.
            let given = Seq::new(
                n,
                |i: int|
                    if 0 <= i < n && args[i].value is Some {
                        let a = args[i].value->Some_0;
                        let list = of_lists(name) && (i == 0 || name == "arrays.concat"@);
                        if list && as_field(a.is) is Some {
                            field_worth(q, as_field(a.is)->Some_0, a.at, true)
                        } else {
                            worth(q, a, depth + 1)
                        }
                    } else {
                        Value::Missing
                    },
            );
            let row = (q.row)(name);
            if n > 32 {
                part_box(q, part, "yaral"@)
            } else if aggregate(name) && !named {
                (q.read)(Read::Aggregate(part.at))
            } else if row is None || named || !valued {
                otherwise
            } else {
                match row->Some_0 {
                    Row::Term(j) => if fits(j, n) {
                        row_value(q, j, given)
                    } else {
                        otherwise
                    },
                    Row::Test(j) => if name == "re.regex"@ && n == 2 && pattern_text(
                        q.world.env,
                        args[1].value->Some_0,
                    ) is Some {
                        // Both ways of writing a regular expression test are one.
                        let p = pattern_text(q.world.env, args[1].value->Some_0)->Some_0;
                        Value::Bool(matches_pattern(q, given[0], p, c.nocase))
                    } else if fits(j, n) {
                        let beside = if n > 1 {
                            literal_text(args[1].value->Some_0)
                        } else {
                            None
                        };
                        let case = case_word(case_of(q, c.nocase, beside));
                        Value::Bool(row_holds(q, j, given, case))
                    } else {
                        otherwise
                    },
                    Row::Code => coded(q, c, part.at, given, otherwise),
                    Row::Box(_) => otherwise,
                }
            }
        },
        _ => Value::Missing,
    }
}

// ---- What is spoken of ------------------------------------------------------
/// Whether the theorem speaks of a condition, or, not `test`, of a value: each
/// box that [`holds`] or [`worth`] makes of it, or of what is in it, is of a
/// part that is [`steady`].
pub open spec fn spoken(q: Asked, part: Part, depth: nat, test: bool) -> bool
    decreases
            part,
            if test == (connective(part) == 5) {
                1nat
            } else {
                2nat
            },
{
    let a_test = part.is is And || part.is is Or || part.is is Not || part.is is Compare
        || part.is is In || part.is is Of || part.is is Call || part.is is Bool;
    if depth >= nest() {
        steady(q, part)
    } else if !test && q.bound is Some && q.bound->Some_0.0 == part.at {
        true
    } else if test && !a_test {
        spoken(q, part, depth + 1, false)
    } else if test && (part.is is Compare || part.is is In || part.is is Call) && q.bound is None
        && eaches(part).len() > 0 {
        quantifiable(q, part) && spoken_atom(
            Asked { bound: Some((eaches(part)[0].at, Value::Missing)), ..q },
            part,
            depth,
        )
    } else {
        match part.is {
            Kind::And(of) | Kind::Or(of) => if test {
                forall|i: int| 0 <= i < of@.len() ==> spoken(q, #[trigger] of@[i], depth + 1, true)
            } else {
                spoken(q, part, depth + 1, true)
            },
            Kind::Not(of) => if test {
                spoken(q, *of, depth + 1, true)
            } else if source_at(q.text, part.at).len() > 0 && source_at(q.text, part.at)[0] == '!' {
                steady(q, part)
            } else {
                spoken(q, part, depth + 1, true)
            },
            Kind::Compare(..) | Kind::In(..) => if test {
                spoken_atom(q, part, depth)
            } else {
                spoken(q, part, depth + 1, true)
            },
            Kind::Call(_) => spoken_atom(q, part, depth),
            Kind::Of(_, of) => if test && of@.len() <= 100 {
                forall|i: int| 0 <= i < of@.len() ==> spoken(q, #[trigger] of@[i], depth + 1, true)
            } else {
                steady(q, part)
            },
            Kind::Math(first, rest) => if rest@.len() >= 40 || height(q, part) > 22 {
                steady(q, part)
            } else {
                &&& spoken(q, *first, depth + 1, false)
                &&& forall|i: int|
                    0 <= i < rest@.len() ==> spoken(q, (#[trigger] rest@[i]).1, depth + 1, false)
            },
            Kind::Minus(of) => spoken(q, *of, depth + 1, false),
            Kind::If(of) => if 2 <= of@.len() <= 3 {
                &&& spoken(q, of@[0], depth + 1, true)
                &&& forall|i: int|
                    1 <= i < of@.len() ==> spoken(q, #[trigger] of@[i], depth + 1, false)
            } else {
                steady(q, part)
            },
            Kind::Array(of) => if of@.len() <= 1000 {
                forall|i: int| 0 <= i < of@.len() ==> spoken(q, #[trigger] of@[i], depth + 1, false)
            } else {
                steady(q, part)
            },
            Kind::Field(p) => !unnamed(q, p) && !(q.unread)(Read::Field(path_of(p))),
            Kind::Column(t, c) => !(q.unread)(Read::Column(t@, c@)),
            Kind::Variable(n) => !(q.unread)(Read::Variable(n@)),
            Kind::Text(_) | Kind::Regex(_) | Kind::Int(_) | Kind::Real(_) => true,
            Kind::Duration(_) | Kind::Bool(_) | Kind::Bound(_) => true,
            Kind::Count(_) => true,
            _ => steady(q, part),
        }
    }
}

/// The same of a comparison, a list test or a call: what [`atom`] and
/// [`call_worth`] read of it.
pub open spec fn spoken_atom(q: Asked, part: Part, depth: nat) -> bool
    decreases part, 0nat,
{
    match part.is {
        _ if boxed_atom(q, part) is Some => steady(q, part),
        Kind::Compare(left, _, right, _) => group_named(q, *left) is Some || (spoken(
            q,
            *left,
            depth + 1,
            false,
        ) && spoken(q, *right, depth + 1, false)),
        Kind::In(left, _, _, _) => spoken(q, *left, depth + 1, false),
        Kind::Call(c) => {
            let name = c.name@;
            let args = c.args@;
            let named = exists|i: int| 0 <= i < args.len() && (#[trigger] args[i]).name is Some;
            let valued = forall|i: int| 0 <= i < args.len() ==> (#[trigger] args[i]).value is Some;
            if args.len() > 32 {
                steady(q, part)
            } else if aggregate(name) && !named {
                true
            } else if name == "group"@ && q.search && !named && valued {
                true
            } else if (q.row)(name) is None || (q.row)(name) == Some(Row::Box(false)) || named
                || !valued {
                steady(q, part)
            } else {
                // An argument may be read for a box, further in than for a term.
                forall|i: int|
                    0 <= i < args.len() && (#[trigger] args[i]).value is Some ==> spoken(
                        q,
                        args[i].value->Some_0,
                        low(depth),
                        false,
                    )
            }
        },
        _ => steady(q, part),
    }
}

// ---- Sanity -----------------------------------------------------------------
/// `not` turns a comparison round, one expression further in.
pub proof fn lemma_not(q: Asked, part: Part, depth: nat)
    requires
        depth < nest(),
        part.is is Not,
    ensures
        match part.is {
            Kind::Not(of) => holds(q, part, depth) == !holds(q, *of, depth + 1),
            _ => true,
        },
{
}

/// An absent text is `""`.
pub proof fn lemma_absent_text(env: Env, c: Copy, p: Path)
    requires
        p.ty is Text,
        found(env, c, p) is Missing,
    ensures
        value_at(env, c, p) == Value::Str(Seq::empty()),
{
}

/// The one comparison of `""` with a text, as written.
proof fn lemma_compares_empty(e: Env, p: means::Test, a: Text)
    requires
        p.op is Eq,
        p.case == means::Choice::<words::Case>::Set(words::Case::Exact),
        p.convert is None,
    ensures
        compare(e, Map::empty(), p, Value::Str(Seq::empty()), Value::Str(a)) == if a.len() == 0 {
            Truth::True
        } else {
            Truth::False
        },
{
    reveal_with_fuel(one, 2);
    assert(fold(words::Case::Exact, a) == a);
    assert(fold(words::Case::Exact, Seq::<char>::empty()) == Seq::<char>::empty());
    if a.len() == 0 {
        assert(a =~= Seq::empty());
    }
}

/// A text is the one value a test compares with.
proof fn lemma_one_text(v: Value)
    requires
        v is Str,
    ensures
        compared_with(seq![v], words::Elements::Any) == seq![v],
{
    reveal_with_fuel(one, 2);
    let each = seq![v].map_values(
        |x: Value|
            match one(x) {
                Value::List(items) => if items.len() == 0 {
                    seq![Value::Missing]
                } else {
                    items
                },
                x => seq![x],
            },
    );
    assert(each =~= seq![seq![v]]);
    each.lemma_flatten_one_element();
    assert(compared_with(seq![v], words::Elements::Any) =~= each.flatten());
}

/// `""` is equal to `""` and to no other text, as written.
pub proof fn lemma_text_equals(q: Asked, a: Text)
    ensures
        equals(q, words::Case::Exact, Value::Str(Seq::empty()), Value::Str(a)) <==> a.len() == 0,
{
    hide(compare);
    reveal(test);
    reveal_with_fuel(one, 2);
    let v = Value::Str(a);
    let empty = Value::Str(Seq::empty());
    lemma_one_text(v);
    let p = means::Test {
        test: means::Term::Const(empty),
        op: means::Op::Eq,
        values: Seq::empty(),
        matches: means::Choice::Set(words::Quantor::Any),
        case: means::Choice::Set(words::Case::Exact),
        convert: None,
        elements: means::Choice::Set(words::Elements::Any),
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(Truth::False),
    };
    lemma_compares_empty(q.world.env, p, a);
    let c = compare(q.world.env, Map::empty(), p, empty, v);
    assert forall|of: Seq<Truth>| of.len() == 1 && of[0] == c implies (#[trigger] any(of) is True)
        == (c is True) by {
        assert(of =~= seq![c]);
        if c is True {
            assert(of[0] == Truth::True);
            assert(of.contains(Truth::True));
        }
    }
}

/// So `x != "a"` holds of an absent field, and `x = ""` does.
pub proof fn lemma_absent_differs(q: Asked, a: Text)
    requires
        a.len() > 0,
    ensures
        compared(
            q,
            Sign::Ne,
            words::Case::Exact,
            Value::Str(Seq::empty()),
            Value::Str(a),
            false,
            false,
        ),
        compared(
            q,
            Sign::Eq,
            words::Case::Exact,
            Value::Str(Seq::empty()),
            Value::Str(Seq::empty()),
            false,
            false,
        ),
{
    lemma_text_equals(q, a);
    lemma_text_equals(q, Seq::empty());
}

/// An event with no element of a repeated field has one absent value of it
/// where padded, and none otherwise.
pub proof fn lemma_empty_list(v: Value, name: Text, padded: bool)
    requires
        name.len() > 0,
        column(v, name) is Missing,
    ensures
        listing(v, seq![Step::Field(name, true)], 0, Seq::empty(), false, padded) == if padded {
            seq![Value::Missing]
        } else {
            Seq::<Value>::empty()
        },
{
}

} // verus!
