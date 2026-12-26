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
//! name and arguments ([`boxed`]).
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
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, listed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Step as RawStep;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

/// A list of labels: a repeated message with a `key`, asked for `["k"]`.
pub open spec fn labels(at: Type, done: Seq<Step>) -> bool {
    done.len() > 0 && (done.last() matches Step::Field(_, true)) && under(at, "key"@) is Some
}

/// The steps of a path typed one by one, from a value of the type `at`.
pub open spec fn typed_from(at: Type, raw: Seq<Written>, done: Seq<Step>) -> (Seq<Step>, Type)
    decreases raw.len(),
{
    if raw.len() == 0 {
        (done, at)
    } else {
        let rest = raw.drop_first();
        match raw[0] {
            Written::Name(n) => match under(at, n) {
                Some((ty, repeated)) => typed_from(ty, rest, done.push(Step::Field(n, repeated))),
                None => typed_from(Type::Unknown, rest, done.push(Step::Field(n, false))),
            },
            Written::Number(n) => typed_from(at, rest, last_unrepeated(done).push(Step::Index(n))),
            // "Map syntax can only return a string value."
            Written::Key(k) => if labels(at, done) {
                typed_from(Type::Text, rest, unrepeated(done).push(Step::Label(k)))
            } else {
                typed_from(Type::Text, rest, unrepeated(done).push(Step::Key(k)))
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
    let (steps, ty) = typed_from(Type::Message(root_message(root)), raw, Seq::empty());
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

/// What a value has under the names gathered so far.
pub open spec fn at_name(v: Value, name: Text) -> Value {
    if name.len() == 0 {
        v
    } else {
        column(v, name)
    }
}

/// The first of several values that map access finds.
pub open spec fn first(v: Value) -> Value {
    if v is List && v->List_0.len() > 0 {
        v->List_0[0]
    } else {
        v
    }
}

/// "The value of that key in a map, or of the entry with that key in a list of
/// labels."
pub open spec fn labelled(entries: Value, key: Text) -> Value {
    let found = elements(entries).filter(|e: Value| column(e, "key"@) == Value::Str(key));
    if found.len() > 0 {
        column(found[0], "value"@)
    } else {
        Value::Missing
    }
}

/// What a copy has at a path from its step `i` on, under the names `name` that
/// are not yet looked up in `v`.
pub open spec fn walked(
    v: Value,
    picks: Map<Seq<Step>, nat>,
    steps: Seq<Step>,
    i: nat,
    name: Text,
) -> Value
    decreases steps.len() - i,
{
    if i >= steps.len() {
        at_name(v, name)
    } else {
        match steps[i as int] {
            Step::Field(n, repeated) => if repeated {
                let all = elements(at_name(v, dotted(name, n)));
                let key = steps.take(i + 1int);
                if picks.contains_key(key) && picks[key] < all.len() {
                    walked(all[picks[key] as int], picks, steps, i + 1, Seq::empty())
                } else {
                    Value::Missing
                }
            } else {
                walked(v, picks, steps, i + 1, dotted(name, n))
            },
            // "You can perform array indexing on repeated fields … elements are
            // 0-indexed".
            Step::Index(n) => {
                let all = elements(at_name(v, name));
                if 0 <= n < all.len() {
                    walked(all[n], picks, steps, i + 1, Seq::empty())
                } else {
                    Value::Missing
                }
            },
            Step::Label(k) => walked(
                labelled(at_name(v, name), k),
                picks,
                steps,
                i + 1,
                Seq::empty(),
            ),
            Step::Key(k) => walked(
                first(column(at_name(v, name), k)),
                picks,
                steps,
                i + 1,
                Seq::empty(),
            ),
        }
    }
}

/// Every value of a path in the event as it was, each repeated field with all of
/// its elements. Where `padded`, a repeated field without any has one absent
/// value instead.
pub open spec fn listing(v: Value, steps: Seq<Step>, i: nat, name: Text, padded: bool) -> Seq<Value>
    decreases steps.len() - i,
{
    if i >= steps.len() {
        seq![at_name(v, name)]
    } else {
        match steps[i as int] {
            Step::Field(n, repeated) => if repeated {
                let all = elements(at_name(v, dotted(name, n)));
                if all.len() == 0 {
                    if padded {
                        seq![Value::Missing]
                    } else {
                        Seq::empty()
                    }
                } else {
                    all.map_values(
                        |e: Value| listing(e, steps, i + 1, Seq::empty(), padded),
                    ).flatten()
                }
            } else {
                listing(v, steps, i + 1, dotted(name, n), padded)
            },
            // No repeated field is left behind these that a list could be of.
            _ => seq![walked(v, Map::empty(), steps, i, name)],
        }
    }
}

/// Whether the field at step `i` of a path repeats.
pub open spec fn repeats_at(steps: Seq<Step>, i: int) -> bool {
    0 <= i < steps.len() && (steps[i] matches Step::Field(_, true))
}

/// The elements a copy picks one of at step `i` of a path.
pub open spec fn picked_among(c: Copy, steps: Seq<Step>, i: int) -> Seq<Value> {
    elements(walked(c.event, c.picks, last_unrepeated(steps.take(i + 1)), 0, Seq::empty()))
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
        walked(c.event, c.picks, p.steps, 0, Seq::empty())
    }
}

/// The value of a path in a copy.
pub open spec fn value_at(env: Env, c: Copy, p: Path) -> Value {
    or_zero(env, found(env, c, p), p.ty)
}

/// The list that `any` and `all` test: "`any` and `all` test the list of the
/// original event."
pub open spec fn original(env: Env, c: Copy, p: Path, padded: bool) -> Seq<Value> {
    listing(c.event, p.steps, 0, Seq::empty(), padded).map_values(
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

} // verus!
