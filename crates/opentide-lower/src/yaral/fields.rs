//! What a field path reads: its type in the UDM catalogue, so that an absent
//! field has the zero value of that type, and each event variable's input,
//! the source with those values and its repeated fields unnested.
//!
//! Proved: [`walk`] types a path as [`meaning::typed_path`](super::meaning)
//! does, and [`written`] gives two paths that read differently two names
//! ([`lemma_one_name`]). What [`value_of`] and each of its steps are worth is
//! what the meaning reads there. The catalogue is trusted: [`field_of`] looks a field
//! up.
//!
//! Verus: pending #5246

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
use opentide_core::duration::decimal_of;
use opentide_yaral::catalog::{Message, TypeKind, Udm};
/// A step as the query writes it: `.name`, `["k"]` or `[0]`.
pub(super) use opentide_yaral::reading::Step as Raw;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, each as each_fate, taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call as applies, chosen, function, get, present, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, conversion, converted, folded};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{decimal, digit, int_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Value, column, key, listed, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::written::lemma_decimal;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

use super::kinds;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use crate::called::{is_filtered, lemma_arguments_give, lemma_call_gives, lemma_filtered_made};
#[cfg(verus_keep_ghost)]
use crate::form::Predicate;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Op, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, call_json, each, says, says_function, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed, lemma_dressed_term};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_any_value;
#[cfg(verus_keep_ghost)]
use crate::told::many::{lemma_plain_names, lemma_together, together};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_constant_worth, lemma_each, lemma_get_named, lemma_plain_gives,
    lemma_tests_tell, lemma_text_worth, plain, tells, tests, true_when, value_in, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Truth};
use crate::words::{DropKeep, Maps};

/// One step of a path.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Step {
    /// `.name`. `repeated` is what the catalogue says, unless an index or a
    /// label key already picked one element.
    Field { name: String, repeated: bool },
    /// `[0]`.
    Index(i64),
    /// `["k"]` on a list of labels: the value of the entry with that key.
    Label(String),
    /// `["k"]` on a map.
    Key(String),
}

/// What a path reads when the event does not have it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Zero {
    Text,
    Int,
    Real,
    Bool,
    /// An enum's first value, which says that it is unspecified or unknown. All
    /// its values are here.
    Enum(&'static [String]),
    /// An enum none of whose values on the page has the number 0. The value
    /// stays missing, which like that value is none of the listed ones.
    EnumOpen(&'static [String]),
    /// A message, such as a whole `principal`: left as it is.
    Message,
    /// The catalogue does not have the field.
    Open,
}

/// A path as the query writes it, typed.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub(super) struct Path {
    pub steps: Vec<Step>,
    pub zero: Zero,
    /// Whether the last field is a repeated one, not yet indexed.
    pub list: bool,
}

/// The data source a path starts with, if it names one.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Root {
    Event,
    Entity,
    Detection,
}

/// A message of the catalogue, by which its fields are looked up.
// unproved(library): the catalogue is data, read by `opentide-yaral`
#[verus_verify(external_body)]
pub(super) struct Held(&'static Message);

/// The type of a field, as the catalogue says it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
pub(super) enum Found {
    Message(Held),
    Text,
    Int,
    Real,
    Bool,
    /// An enum's values, and whether its first is the one numbered 0.
    Enum(&'static [String], bool),
    Free,
}

verus! {

impl Held {
    /// The message's name.
    pub uninterp spec fn name(self) -> Seq<char>;
}

/// The names of an enum's values.
pub open spec fn names_of(names: Seq<String>) -> Seq<Seq<char>> {
    names.map_values(|n: String| n@)
}

/// The type of the meaning that a type of the catalogue is.
pub(super) open spec fn type_of(of: Found) -> meaning::Type {
    match of {
        Found::Message(m) => meaning::Type::Message(m.name()),
        Found::Text => meaning::Type::Text,
        Found::Int => meaning::Type::Int,
        Found::Real => meaning::Type::Real,
        Found::Bool => meaning::Type::Bool,
        Found::Enum(names, named) => meaning::Type::Enum(
            names_of(names@),
            if named && names@.len() > 0 {
                Some(names@[0]@)
            } else {
                None
            },
        ),
        Found::Free => meaning::Type::Unknown,
    }
}

/// The type a field is looked up in.
pub(super) open spec fn type_at(current: Option<Found>) -> meaning::Type {
    match current {
        Some(of) => type_of(of),
        None => meaning::Type::Unknown,
    }
}

/// The schema of the meaning.
pub(super) open spec fn schema(root: Root) -> meaning::Root {
    match root {
        Root::Event => meaning::Root::Event,
        Root::Entity => meaning::Root::Entity,
        Root::Detection => meaning::Root::Detection,
    }
}

/// The step of the meaning that a step is.
pub(super) open spec fn step_of(step: Step) -> meaning::Step {
    match step {
        Step::Field { name, repeated } => meaning::Step::Field(name@, repeated),
        Step::Index(n) => meaning::Step::Index(n as int),
        Step::Label(key) => meaning::Step::Label(key@),
        Step::Key(key) => meaning::Step::Key(key@),
    }
}

pub(super) open spec fn steps_of(steps: Seq<Step>) -> Seq<meaning::Step> {
    steps.map_values(|s: Step| step_of(s))
}

/// The steps of a query, as written.
pub(super) open spec fn raw_of(raw: Seq<Raw>) -> Seq<meaning::Written> {
    raw.map_values(|s: Raw| meaning::written(s))
}

/// Whether a zero is that of a type of the meaning.
pub(super) open spec fn zero_of(zero: Zero, ty: meaning::Type) -> bool {
    match zero {
        Zero::Text => ty == meaning::Type::Text,
        Zero::Int => ty == meaning::Type::Int,
        Zero::Real => ty == meaning::Type::Real,
        Zero::Bool => ty == meaning::Type::Bool,
        Zero::Enum(names) => names@.len() > 0 && ty == meaning::Type::Enum(
            names_of(names@),
            Some(names@[0]@),
        ),
        Zero::EnumOpen(names) => ty == meaning::Type::Enum(names_of(names@), None),
        Zero::Message => ty is Message,
        Zero::Open => ty == meaning::Type::Unknown,
    }
}

/// Whether a term is worth a value; with no term, the value is missing.
pub(super) open spec fn filled_with(w: World, term: Option<Term>, at: Scope, v: Value) -> bool {
    match term {
        Some(t) => worth(w, t, at, v),
        None => v == Value::Missing,
    }
}

/// Whether the last step is a field that repeats.
pub(super) open spec fn ends_repeated(steps: Seq<meaning::Step>) -> bool {
    steps.len() > 0 && (steps.last() matches meaning::Step::Field(_, true))
}

} // verus!
#[verus_verify]
impl Zero {
    /// The value an absent field reads as; `None` where it stays missing.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, ty: meaning::Type|
                zero_of(*self, ty) ==> #[trigger] filled_with(w, r, at, meaning::zero(w.env, ty)),
    )]
    pub(super) fn term(&self, _profile: &Profile) -> Option<Term> {
        match self {
            Self::Text => {
                let t = Term::text("");
                proof! {
                    reveal_strlit("");
                    assert forall|w: World, at: Scope| #[trigger]
                        worth(w, t, at, Value::Str(Seq::empty())) by {
                        assert(""@ =~= Seq::<char>::empty());
                        lemma_text_worth(w, t, at, ""@);
                    }
                }
                Some(t)
            }
            Self::Int => {
                let of = Constant::Int(0);
                proof_decl! { let ghost given = of; }
                let t = Term::constant(of);
                proof! {
                    assert forall|w: World, at: Scope| #[trigger] worth(w, t, at, Value::Int(0)) by {
                        lemma_constant_worth(w, given, t, at);
                    }
                }
                Some(t)
            }
            Self::Real => {
                let of = Constant::Real(0.0);
                proof_decl! { let ghost given = of; }
                let t = Term::constant(of);
                proof! {
                    assert((0.0f64).to_bits_spec() == 0) by (compute);
                    assert forall|w: World, at: Scope| #[trigger] worth(w, t, at, Value::Real(0)) by {
                        lemma_constant_worth(w, given, t, at);
                    }
                }
                Some(t)
            }
            Self::Bool => {
                let of = Constant::Bool(false);
                proof_decl! { let ghost given = of; }
                let t = Term::constant(of);
                proof! {
                    assert forall|w: World, at: Scope| #[trigger]
                        worth(w, t, at, Value::Bool(false)) by {
                        lemma_constant_worth(w, given, t, at);
                    }
                }
                Some(t)
            }
            Self::Enum(names) => {
                let t = if names.is_empty() {
                    Term::text("")
                } else {
                    Term::text(names[0].as_str())
                };
                proof! {
                    if names@.len() > 0 {
                        assert forall|w: World, at: Scope| #[trigger]
                            worth(w, t, at, Value::Str(names@[0]@)) by {
                            lemma_text_worth(w, t, at, names@[0]@);
                        }
                    }
                }
                Some(t)
            }
            Self::Open => {
                let why = kinds::unknown("uncatalogued_type");
                let t = Term::any(&why);
                proof! {
                    reveal_strlit("yaral:");
                    reveal_strlit("uncatalogued_type");
                    reveal_strlit("yaral:uncatalogued_type");
                    assert(why.name() =~= "yaral:uncatalogued_type"@);
                    assert forall|w: World, at: Scope| #[trigger]
                        worth(w, t, at, (w.env.opened)("yaral:uncatalogued_type"@).value) by {
                        assert forall|x: means::Term| #[trigger] says_term(t.formal(), x) implies crate::told::gives(
                            w,
                            x,
                            at,
                            (w.env.opened)("yaral:uncatalogued_type"@).value,
                        ) by {
                            lemma_any_value(w, x->Open_0, at);
                        }
                    }
                }
                Some(t)
            }
            Self::Message | Self::EnumOpen(_) => None,
        }
    }
}

/// Which root a path reads, and the path below it.
#[verus_spec(r =>
    ensures
        (schema(r.0), raw_of(r.1@)) == meaning::rooted(raw_of(raw@)),
)]
pub(super) fn root_of(raw: &[Raw]) -> (Root, &[Raw]) {
    proof! {
        reveal_strlit("udm");
        reveal_strlit("graph");
        reveal_strlit("detection");
    }
    if raw.len() <= 1 {
        return (Root::Event, raw);
    }
    let Raw::Name(n) = &raw[0] else {
        return (Root::Event, raw);
    };
    let root = if n.as_str() == "udm" {
        Root::Event
    } else if n.as_str() == "graph" {
        Root::Entity
    } else if n.as_str() == "detection" {
        Root::Detection
    } else {
        return (Root::Event, raw);
    };
    let rest = raw.split_at(1).1;
    proof! { assert(raw_of(rest@) =~= raw_of(raw@).drop_first()); }
    (root, rest)
}

/// The message at the root of a schema.
// unproved(library): the catalogue is data, read by `opentide-yaral`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r.name() == meaning::root_message(schema(root)),
)]
fn root_message(root: Root) -> Held {
    let (message, _) = Udm::cached().root_for(match root {
        Root::Event => "udm",
        Root::Entity => "graph",
        Root::Detection => "detection",
    });
    Held(message)
}

/// The field of this name: its type, and whether it repeats. What fields there
/// are is the catalogue's to say.
// unproved(library): the catalogue is data, read by `opentide-yaral`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        meaning::member(of.name(), name@) == match r {
            Some((found, repeated)) => Some((type_of(found), repeated)),
            None => None,
        },
)]
fn field_of(of: &Held, name: &str) -> Option<(Found, bool)> {
    let field = of.0.fields.iter().find(|f| f.name == name)?;
    let found = match Udm::cached().kind_of(field) {
        TypeKind::Scalar("bool") => Found::Bool,
        TypeKind::Scalar("double" | "float") => Found::Real,
        TypeKind::Scalar("string" | "bytes") => Found::Text,
        TypeKind::Scalar(_) => Found::Int,
        TypeKind::Enum(_, values) => Found::Enum(
            values,
            values
                .first()
                .is_some_and(|v| v.contains("UNSPECIFIED") || v.contains("UNKNOWN")),
        ),
        TypeKind::Message(m) => Found::Message(Held(m)),
        TypeKind::Free => Found::Free,
    };
    Some((found, field.repeated))
}

/// The catalogue's types along a path.
#[verus_spec(r =>
    ensures
        ({
            let typed = meaning::typed_from(
                meaning::Type::Message(meaning::root_message(schema(root))),
                raw_of(raw@),
                Seq::empty(),
                false,
            );
            &&& steps_of(r.steps@) == typed.0
            &&& zero_of(r.zero, typed.1)
            &&& r.list == ends_repeated(typed.0)
        }),
)]
pub(super) fn walk(root: Root, raw: &[Raw]) -> Path {
    let mut current = Some(Found::Message(root_message(root)));
    let mut steps: Vec<Step> = Vec::new();
    // Whether the value read is free text: a key of a map or of a label.
    let mut mapped = false;
    proof_decl! {
        let ghost whole = meaning::typed_from(
            meaning::Type::Message(meaning::root_message(schema(root))),
            raw_of(raw@),
            Seq::empty(),
            false,
        );
    }
    proof! {
        assert(raw_of(raw@).skip(0) =~= raw_of(raw@));
        assert(steps_of(steps@) =~= Seq::<meaning::Step>::empty());
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= raw@.len(),
            whole == meaning::typed_from(
                type_at(current),
                raw_of(raw@).skip(i as int),
                steps_of(steps@),
                mapped,
            ),
        decreases raw@.len() - i,
    ))]
    while i < raw.len() {
        proof_decl! {
            let ghost done = steps_of(steps@);
            let ghost at = type_at(current);
        }
        proof! {
            let rest = raw_of(raw@).skip(i as int);
            assert(rest.drop_first() =~= raw_of(raw@).skip(i + 1));
            assert(rest[0] == meaning::written(raw@[i as int]));
        }
        match &raw[i] {
            Raw::Name(name) => {
                let field = match &current {
                    Some(Found::Message(m)) => field_of(m, name),
                    _ => None,
                };
                mapped = false;
                let repeated = match field {
                    Some((found, repeated)) => {
                        current = Some(found);
                        repeated
                    }
                    None => {
                        current = None;
                        false
                    }
                };
                steps.push(Step::Field {
                    name: name.clone(),
                    repeated,
                });
                proof! { assert(steps_of(steps@) =~= done.push(meaning::Step::Field(name@, repeated))); }
            }
            Raw::Key(key) => {
                proof! {
                    reveal_strlit("key");
                    reveal_strlit("value");
                }
                let label = match &current {
                    Some(Found::Message(m))
                        if last_repeated(&steps) && field_of(m, "key").is_some() =>
                    {
                        field_of(m, "value")
                    }
                    _ => None,
                };
                proof! { assert(label is Some <==> meaning::labels(at, done)); }
                // A map access gives the first value of its key in all the
                // entries, so no list above it is unnested.
                steps = unrepeated(steps);
                if let Some((value, _)) = label {
                    current = Some(value);
                    steps.push(Step::Label(key.clone()));
                    proof! { assert(steps_of(steps@) =~= meaning::unrepeated(done).push(meaning::Step::Label(key@))); }
                } else {
                    current = None;
                    steps.push(Step::Key(key.clone()));
                    proof! { assert(steps_of(steps@) =~= meaning::unrepeated(done).push(meaning::Step::Key(key@))); }
                }
                mapped = true;
            }
            Raw::Number(n) => {
                consume(&mut steps);
                proof_decl! { let ghost consumed = steps_of(steps@); }
                steps.push(Step::Index(*n));
                proof! { assert(steps_of(steps@) =~= consumed.push(meaning::Step::Index(*n as int))); }
            }
        }
        i += 1;
    }
    proof! { assert(raw_of(raw@).skip(i as int) =~= Seq::<meaning::Written>::empty()); }
    let list = last_repeated(&steps);
    let zero = zero_at(current, mapped);
    Path { steps, zero, list }
}

/// The zero of what a path has come to.
#[verus_spec(r =>
    ensures
        zero_of(r, if mapped { meaning::Type::Text } else { type_at(current) }),
)]
fn zero_at(current: Option<Found>, mapped: bool) -> Zero {
    match current {
        _ if mapped => Zero::Text,
        Some(Found::Bool) => Zero::Bool,
        Some(Found::Real) => Zero::Real,
        Some(Found::Text) => Zero::Text,
        Some(Found::Int) => Zero::Int,
        Some(Found::Enum(values, true)) if !values.is_empty() => Zero::Enum(values),
        Some(Found::Enum(values, _)) => Zero::EnumOpen(values),
        Some(Found::Message(_)) => Zero::Message,
        Some(Found::Free) | None => Zero::Open,
    }
}

/// Whether the last step is a field that repeats.
#[verus_spec(r =>
    ensures
        r == ends_repeated(steps_of(steps@)),
)]
fn last_repeated(steps: &[Step]) -> bool {
    if steps.is_empty() {
        return false;
    }
    match &steps[steps.len() - 1] {
        Step::Field { repeated, .. } => *repeated,
        _ => false,
    }
}

/// The same steps with no list to unnest.
#[verus_spec(r =>
    ensures
        steps_of(r@) == meaning::unrepeated(steps_of(steps@)),
)]
fn unrepeated(steps: Vec<Step>) -> Vec<Step> {
    proof_decl! { let ghost given = steps@; }
    let mut out: Vec<Step> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == given,
            out@.len() == it.index(),
            forall|k: int|
                0 <= k < out@.len() ==> step_of(#[trigger] out@[k]) == meaning::unrepeated(
                    steps_of(given),
                )[k],
    ))]
    for step in steps {
        out.push(match step {
            Step::Field { name, .. } => Step::Field {
                name,
                repeated: false,
            },
            other => other,
        });
    }
    proof! { assert(steps_of(out@) =~= meaning::unrepeated(steps_of(given))); }
    out
}

/// The last field's elements are picked one of: it is no longer unnested.
#[verus_spec(
    ensures
        steps_of(final(steps)@) == meaning::last_unrepeated(steps_of(old(steps)@)),
)]
fn consume(steps: &mut Vec<Step>) {
    proof_decl! { let ghost given = steps@; }
    match steps.pop() {
        Some(Step::Field { name, .. }) => steps.push(Step::Field {
            name,
            repeated: false,
        }),
        Some(other) => steps.push(other),
        None => {}
    }
    proof! { assert(steps_of(steps@) =~= meaning::last_unrepeated(steps_of(given))); }
}

verus! {

/// A step as a query would write it again: what of it a column's name says.
pub(super) open spec fn shape(step: Step) -> meaning::Written {
    match step {
        Step::Field { name, .. } => meaning::Written::Name(name@),
        Step::Index(n) => meaning::Written::Number(n as int),
        Step::Label(key) => meaning::Written::Key(key@),
        Step::Key(key) => meaning::Written::Key(key@),
    }
}

pub(super) open spec fn shapes(steps: Seq<Step>) -> Seq<meaning::Written> {
    steps.map_values(|s: Step| shape(s))
}

/// A key with a backslash before each `"` and `\`.
pub open spec fn escaped(key: Seq<char>) -> Seq<char>
    decreases key.len(),
{
    if key.len() == 0 {
        Seq::empty()
    } else {
        escape(key[0]) + escaped(key.drop_first())
    }
}

pub open spec fn escape(c: char) -> Seq<char> {
    if c == '"' || c == '\\' {
        seq!['\\', c]
    } else {
        seq![c]
    }
}

/// What a step adds to a name; `first` where it starts it.
pub open spec fn piece(step: meaning::Written, first: bool) -> Seq<char> {
    match step {
        meaning::Written::Name(n) => if first {
            n
        } else {
            seq!['.'] + n
        },
        meaning::Written::Number(n) => seq!['['] + int_text(n) + seq![']'],
        meaning::Written::Key(k) => seq!['[', '"'] + escaped(k) + seq!['"', ']'],
    }
}

/// The name of a column for a path.
pub open spec fn spelled_path(steps: Seq<meaning::Written>) -> Seq<char>
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        let before = spelled_path(steps.drop_last());
        before + piece(steps.last(), before.len() == 0)
    }
}

/// What the steps behind a first one add.
pub open spec fn rest(steps: Seq<meaning::Written>) -> Seq<char>
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        piece(steps[0], false) + rest(steps.drop_first())
    }
}

/// Field names are names: not empty, and with no `.` and no `[`.
pub open spec fn plain_names(steps: Seq<meaning::Written>) -> bool {
    forall|i: int|
        0 <= i < steps.len() ==> (#[trigger] steps[i] matches meaning::Written::Name(n) ==> n.len()
            > 0 && !n.contains('.') && !n.contains('['))
}

/// A name, read from its front.
proof fn lemma_from_the_front(steps: Seq<meaning::Written>)
    requires
        steps.len() > 0,
        plain_names(steps),
    ensures
        spelled_path(steps) == piece(steps[0], true) + rest(steps.drop_first()),
        spelled_path(steps).len() > 0,
    decreases steps.len(),
{
    let before = steps.drop_last();
    if steps.len() == 1 {
        assert(spelled_path(before) =~= Seq::<char>::empty());
        assert(rest(steps.drop_first()) =~= Seq::<char>::empty());
        assert(spelled_path(steps) =~= piece(steps[0], true) + rest(steps.drop_first()));
        assert(steps[0] == steps[0]);
    } else {
        assert(plain_names(before)) by {
            assert forall|i: int| 0 <= i < before.len() implies (
            #[trigger] before[i] matches meaning::Written::Name(n) ==> n.len() > 0 && !n.contains(
                '.',
            ) && !n.contains('[')) by {
                assert(before[i] == steps[i]);
            }
        }
        lemma_from_the_front(before);
        lemma_rest_end(steps.drop_first());
        assert(steps.drop_first().drop_last() =~= before.drop_first());
        assert(spelled_path(steps) =~= piece(steps[0], true) + rest(steps.drop_first()));
    }
}

/// What the last step adds is at the end.
proof fn lemma_rest_end(steps: Seq<meaning::Written>)
    requires
        steps.len() > 0,
    ensures
        rest(steps) == rest(steps.drop_last()) + piece(steps.last(), false),
    decreases steps.len(),
{
    if steps.len() == 1 {
        assert(rest(steps.drop_first()) =~= Seq::<char>::empty());
        assert(rest(steps.drop_last()) =~= Seq::<char>::empty());
        assert(rest(steps) =~= piece(steps.last(), false));
    } else {
        lemma_rest_end(steps.drop_first());
        assert(steps.drop_first().drop_last() =~= steps.drop_last().drop_first());
        assert(rest(steps) =~= rest(steps.drop_last()) + piece(steps.last(), false));
    }
}

/// Whether a text is empty or starts a further step.
pub open spec fn at_a_step(t: Seq<char>) -> bool {
    t.len() == 0 || t[0] == '.' || t[0] == '['
}

/// An escaped key ends where its `"]` stands: two keys with what follows them
/// read alike only where they are one.
proof fn lemma_key_end(a: Seq<char>, x: Seq<char>, b: Seq<char>, y: Seq<char>)
    requires
        escaped(a) + seq!['"', ']'] + x == escaped(b) + seq!['"', ']'] + y,
    ensures
        a == b,
        x == y,
    decreases a.len(),
{
    let l = escaped(a) + seq!['"', ']'] + x;
    let r = escaped(b) + seq!['"', ']'] + y;
    if a.len() > 0 {
        assert(l[0] == escape(a[0])[0]);
    } else {
        assert(l[0] == '"');
    }
    if b.len() > 0 {
        assert(r[0] == escape(b[0])[0]);
    } else {
        assert(r[0] == '"');
    }
    if a.len() == 0 {
        assert(b.len() == 0);
        assert(x =~= l.skip(2));
        assert(y =~= r.skip(2));
        assert(a =~= b);
    } else {
        assert(b.len() > 0);
        let n = escape(a[0]).len() as int;
        if n == 2 {
            assert(l[1] == a[0]);
            assert(r[1] == escape(b[0])[1]);
        }
        assert(a[0] == b[0]);
        assert(escaped(a.drop_first()) + seq!['"', ']'] + x =~= l.skip(n));
        assert(escaped(b.drop_first()) + seq!['"', ']'] + y =~= r.skip(n));
        lemma_key_end(a.drop_first(), x, b.drop_first(), y);
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    }
}

/// A name ends where a further step starts.
proof fn lemma_name_end(a: Seq<char>, x: Seq<char>, b: Seq<char>, y: Seq<char>)
    requires
        a + x == b + y,
        !a.contains('.') && !a.contains('['),
        !b.contains('.') && !b.contains('['),
        at_a_step(x),
        at_a_step(y),
    ensures
        a == b,
        x == y,
{
    if a.len() < b.len() {
        assert((a + x)[a.len() as int] == b[a.len() as int]);
        assert(x[0] == b[a.len() as int]);
        assert(b.contains(b[a.len() as int]));
    } else if b.len() < a.len() {
        assert((b + y)[b.len() as int] == a[b.len() as int]);
        assert(y[0] == a[b.len() as int]);
        assert(a.contains(a[b.len() as int]));
    }
    assert(a =~= (a + x).take(a.len() as int));
    assert(b =~= (b + y).take(b.len() as int));
    assert(x =~= (a + x).skip(a.len() as int));
    assert(y =~= (b + y).skip(b.len() as int));
}

/// A number's digits, with its sign, are its own and hold no `]`.
proof fn lemma_int(a: int, x: Seq<char>, b: int, y: Seq<char>)
    requires
        int_text(a) + seq![']'] + x == int_text(b) + seq![']'] + y,
    ensures
        a == b,
        x == y,
{
    lemma_sign(a);
    lemma_sign(b);
    let (s, t) = (int_text(a), int_text(b));
    let l = s + seq![']'] + x;
    let r = t + seq![']'] + y;
    if s.len() < t.len() {
        assert(l[s.len() as int] == ']');
        assert(r[s.len() as int] == t[s.len() as int]);
    } else if t.len() < s.len() {
        assert(r[t.len() as int] == ']');
        assert(l[t.len() as int] == s[t.len() as int]);
    }
    assert(s =~= l.take(s.len() as int));
    assert(t =~= r.take(t.len() as int));
    assert(x =~= l.skip(s.len() + 1int));
    assert(y =~= r.skip(t.len() + 1int));
    let (p, q) = (
        if a < 0 {
            -a
        } else {
            a
        },
        if b < 0 {
            -b
        } else {
            b
        },
    );
    lemma_decimal(p as nat);
    lemma_decimal(q as nat);
    assert(s[0] == if a < 0 {
        '-'
    } else {
        decimal(p as nat)[0]
    });
    assert(t[0] == if b < 0 {
        '-'
    } else {
        decimal(q as nat)[0]
    });
    assert((a < 0) == (b < 0));
    if a < 0 {
        assert(decimal(p as nat) =~= s.skip(1));
        assert(decimal(q as nat) =~= t.skip(1));
    }
}

proof fn lemma_sign(a: int)
    ensures
        int_text(a).len() > 0,
        !int_text(a).contains(']'),
        int_text(a)[0] != '"',
        forall|i: int| 0 <= i < int_text(a).len() ==> #[trigger] int_text(a)[i] != ']',
{
    let p = if a < 0 {
        -a
    } else {
        a
    };
    lemma_decimal(p as nat);
    let t = int_text(a);
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] t[i] != ']' && t[i] != '"' by {
        if a < 0 && i > 0 {
            assert(t[i] == decimal(p as nat)[i - 1]);
        }
    }
}

/// What steps add reads back as those steps.
proof fn lemma_rest_one(a: Seq<meaning::Written>, b: Seq<meaning::Written>)
    requires
        rest(a) == rest(b),
        plain_names(a),
        plain_names(b),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 {
        assert(rest(a)[0] == piece(a[0], false)[0]);
    }
    if b.len() > 0 {
        assert(rest(b)[0] == piece(b[0], false)[0]);
    }
    if a.len() == 0 {
        assert(b.len() == 0);
        assert(a =~= b);
    } else {
        assert(b.len() > 0);
        let (x, y) = (rest(a.drop_first()), rest(b.drop_first()));
        lemma_piece(a, b);
        assert(plain_names(a.drop_first())) by {
            assert forall|i: int| 0 <= i < a.len() - 1 implies (
            #[trigger] a.drop_first()[i] matches meaning::Written::Name(n) ==> n.len() > 0
                && !n.contains('.') && !n.contains('[')) by {
                assert(a.drop_first()[i] == a[i + 1]);
            }
        }
        assert(plain_names(b.drop_first())) by {
            assert forall|i: int| 0 <= i < b.len() - 1 implies (
            #[trigger] b.drop_first()[i] matches meaning::Written::Name(n) ==> n.len() > 0
                && !n.contains('.') && !n.contains('[')) by {
                assert(b.drop_first()[i] == b[i + 1]);
            }
        }
        lemma_rest_one(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    }
}

/// The first of them reads alike only where it is one.
#[verifier::spinoff_prover]
proof fn lemma_piece(a: Seq<meaning::Written>, b: Seq<meaning::Written>)
    requires
        a.len() > 0,
        b.len() > 0,
        rest(a) == rest(b),
        plain_names(a),
        plain_names(b),
    ensures
        a[0] == b[0],
        rest(a.drop_first()) == rest(b.drop_first()),
{
    let (x, y) = (rest(a.drop_first()), rest(b.drop_first()));
    let (l, r) = (rest(a), rest(b));
    assert(l == piece(a[0], false) + x);
    assert(r == piece(b[0], false) + y);
    assert(at_a_step(x)) by {
        if a.len() > 1 {
            assert(x[0] == piece(a.drop_first()[0], false)[0]);
        }
    }
    assert(at_a_step(y)) by {
        if b.len() > 1 {
            assert(y[0] == piece(b.drop_first()[0], false)[0]);
        }
    }
    assert(l[0] == piece(a[0], false)[0]);
    assert(r[0] == piece(b[0], false)[0]);
    match a[0] {
        meaning::Written::Name(n) => {
            let m = b[0]->Name_0;
            assert(b[0] is Name);
            assert(n + x =~= l.skip(1));
            assert(m + y =~= r.skip(1));
            lemma_name_end(n, x, m, y);
        },
        meaning::Written::Number(n) => {
            lemma_sign(n);
            assert(l[1] == int_text(n)[0]);
            if let meaning::Written::Key(_) = b[0] {
                assert(r[1] == '"');
            }
            assert(b[0] is Number);
            let m = b[0]->Number_0;
            assert(int_text(n) + seq![']'] + x =~= l.skip(1));
            assert(int_text(m) + seq![']'] + y =~= r.skip(1));
            lemma_int(n, x, m, y);
        },
        meaning::Written::Key(k) => {
            assert(l[1] == '"');
            if let meaning::Written::Number(m) = b[0] {
                lemma_sign(m);
                assert(r[1] == int_text(m)[0]);
            }
            assert(b[0] is Key);
            let m = b[0]->Key_0;
            assert(escaped(k) + seq!['"', ']'] + x =~= l.skip(2));
            assert(escaped(m) + seq!['"', ']'] + y =~= r.skip(2));
            lemma_key_end(k, x, m, y);
        },
    }
}

/// Two paths of names that are written with one column's name are one path.
pub proof fn lemma_one_name(a: Seq<meaning::Written>, b: Seq<meaning::Written>)
    requires
        spelled_path(a) == spelled_path(b),
        plain_names(a),
        plain_names(b),
        a.len() > 0 ==> a[0] is Name,
        b.len() > 0 ==> b[0] is Name,
    ensures
        a == b,
{
    if a.len() > 0 {
        lemma_from_the_front(a);
    }
    if b.len() > 0 {
        lemma_from_the_front(b);
    }
    if a.len() == 0 || b.len() == 0 {
        assert(a =~= b);
    } else {
        let (n, m) = (a[0]->Name_0, b[0]->Name_0);
        let (x, y) = (rest(a.drop_first()), rest(b.drop_first()));
        assert(at_a_step(x)) by {
            if a.len() > 1 {
                assert(x[0] == piece(a.drop_first()[0], false)[0]);
            }
        }
        assert(at_a_step(y)) by {
            if b.len() > 1 {
                assert(y[0] == piece(b.drop_first()[0], false)[0]);
            }
        }
        lemma_name_end(n, x, m, y);
        assert(plain_names(a.drop_first())) by {
            assert forall|i: int| 0 <= i < a.len() - 1 implies (
            #[trigger] a.drop_first()[i] matches meaning::Written::Name(n) ==> n.len() > 0
                && !n.contains('.') && !n.contains('[')) by {
                assert(a.drop_first()[i] == a[i + 1]);
            }
        }
        assert(plain_names(b.drop_first())) by {
            assert forall|i: int| 0 <= i < b.len() - 1 implies (
            #[trigger] b.drop_first()[i] matches meaning::Written::Name(n) ==> n.len() > 0
                && !n.contains('.') && !n.contains('[')) by {
                assert(b.drop_first()[i] == b[i + 1]);
            }
        }
        lemma_rest_one(a.drop_first(), b.drop_first());
        assert(a =~= seq![a[0]] + a.drop_first());
        assert(b =~= seq![b[0]] + b.drop_first());
    }
}

/// The semantics' digits are `opentide-core`'s.
proof fn lemma_digits(n: nat)
    ensures
        opentide_core::duration::decimal_text(n) == decimal(n),
    decreases n,
{
    if n < 10 {
        assert(opentide_core::duration::decimal_text(n) =~= decimal(n));
    } else {
        lemma_digits(n / 10);
        assert(opentide_core::duration::decimal_text(n) =~= decimal(n));
    }
}

/// An escaped key, one character longer.
proof fn lemma_escaped_push(key: Seq<char>, c: char)
    ensures
        escaped(key.push(c)) == escaped(key) + escape(c),
    decreases key.len(),
{
    if key.len() == 0 {
        assert(key.push(c).drop_first() =~= Seq::<char>::empty());
        assert(escaped(Seq::<char>::empty()) =~= Seq::<char>::empty());
        assert(escaped(key.push(c)) =~= escape(c));
    } else {
        assert(key.push(c).drop_first() =~= key.drop_first().push(c));
        lemma_escaped_push(key.drop_first(), c);
        assert(escaped(key.push(c)) =~= escaped(key) + escape(c));
    }
}

} // verus!
/// The path as a column's name, a different one for each path: a key's `"` and
/// `\` are escaped.
#[verus_spec(r =>
    ensures
        r@ == spelled_path(shapes(steps@)),
)]
pub(super) fn written(steps: &[Step]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(shapes(steps@).take(0) =~= Seq::<meaning::Written>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= steps@.len(),
            out@ == spelled_path(shapes(steps@).take(i as int)),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        proof_decl! { let ghost before = out@; }
        proof! {
            let done = shapes(steps@).take(i + 1);
            assert(done.drop_last() =~= shapes(steps@).take(i as int));
            assert(done.last() == shape(steps@[i as int]));
        }
        match &steps[i] {
            Step::Field { name, .. } => {
                proof! { reveal_strlit("."); }
                if !out.is_empty() {
                    out.push('.');
                }
                out.push_str(name);
                proof! { assert(out@ =~= before + piece(shape(steps@[i as int]), before.len() == 0)); }
            }
            Step::Index(n) => {
                out.push('[');
                if *n < 0 {
                    out.push('-');
                }
                // Its size, which for the least number no `i64` holds.
                let size = match u64::try_from(if *n < 0 { -(*n + 1) } else { *n }) {
                    Ok(size) if *n < 0 => size + 1,
                    Ok(size) => size,
                    // Not reached: the number is not negative.
                    Err(_) => 0,
                };
                let digits = decimal_of(size);
                out.push_str(digits.as_str());
                out.push(']');
                proof! {
                    lemma_digits((if *n < 0 { -*n } else { *n as int }) as nat);
                    assert(out@ =~= before + piece(shape(steps@[i as int]), before.len() == 0));
                }
            }
            Step::Label(key) | Step::Key(key) => {
                out.push('[');
                out.push('"');
                proof_decl! { let ghost opened = out@; }
                #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                    invariant
                        it.seq() == key@,
                        out@ == opened + escaped(key@.take(it.index() as int)),
                ))]
                for c in key.chars() {
                    proof! {
                        let n = it.index() as int;
                        assert(key@.take(n + 1) =~= key@.take(n).push(c));
                        lemma_escaped_push(key@.take(n), c);
                    }
                    if c == '"' || c == '\\' {
                        out.push('\\');
                    }
                    out.push(c);
                }
                proof! { assert(key@.take(key@.len() as int) =~= key@); }
                out.push('"');
                out.push(']');
                proof! { assert(out@ =~= before + piece(shape(steps@[i as int]), before.len() == 0)); }
            }
        }
        i += 1;
    }
    proof! { assert(shapes(steps@).take(i as int) =~= shapes(steps@)); }
    out
}

#[verus_spec]
fn call(name: &str, args: Vec<Term>) -> Term {
    Term::call(name, args)
}

#[verus_spec]
fn empty_list() -> Term {
    call("list", Vec::new())
}

verus! {

/// What `get` gives, which is `missing` where an argument is.
pub(super) open spec fn got_from(v: Value, key: Value) -> Value {
    if v is Missing || key is Missing {
        Value::Missing
    } else {
        get(v, key)
    }
}

/// A field of nothing is nothing.
proof fn lemma_nothing(name: Seq<char>)
    ensures
        get(Value::Missing, Value::Str(name)) == Value::Missing,
{
    let found = listed(Value::Missing).map_values(
        |x: Value|
            if one(x) is Map {
                value_at(one(x)->Map_0, name)
            } else {
                Value::Missing
            },
    );
    assert(found =~= seq![Value::Missing]);
    let each = found.map_values(|v: Value| listed(v));
    assert(each =~= seq![seq![Value::Missing]]);
    each.lemma_flatten_one_element();
    reveal_with_fuel(Seq::filter, 2);
    assert(each.flatten().filter(|v: Value| !(v is Missing)) =~= Seq::<Value>::empty());
}

/// The elements of one value, those that are `missing` left out, as one list.
proof fn lemma_one_list(v: Value)
    ensures
        together(seq![v]) == Value::List(present(listed(v))),
{
    let each = seq![v].map_values(|v: Value| listed(v));
    assert(each =~= seq![listed(v)]);
    each.lemma_flatten_one_element();
}

/// `get` as it is written.
proof fn lemma_got(r: Term, base: Term, key: Term)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![base, key]),
                xs,
            ) && says_function(call_json("get"@, each(seq![base, key])), f)),
    ensures
        forall|w: World, at: Scope, v: Value, k: Value|
            #![trigger worth(w, base, at, v), worth(w, key, at, k)]
            worth(w, base, at, v) && worth(w, key, at, k) ==> worth(w, r, at, got_from(v, k)),
{
    assert forall|w: World, at: Scope, v: Value, k: Value|
        #![trigger worth(w, base, at, v), worth(w, key, at, k)]
        worth(w, base, at, v) && worth(w, key, at, k) implies worth(w, r, at, got_from(v, k)) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            at,
            got_from(v, k),
        ) by {
            let (f, xs) = (x->Call_0, x->Call_1);
            lemma_get_named(each(seq![base, key]), f);
            assert(f == means::Function::Get);
            lemma_arguments_give(w, seq![base, key], xs, at, seq![v, k]);
            let args = seq![v, k];
            assert forall|here: Scope| #[trigger] alike(here, at) implies applies(
                w.env,
                f,
                args,
                false,
                inner_of(w, f, here),
            ) == Ok::<Value, Stop>(got_from(v, k)) by {
                reveal(applies);
                reveal(function);
                assert(args[0] == v && args[1] == k);
                assert(some_missing(args) <==> v is Missing || k is Missing);
            }
            lemma_call_gives(w, f, xs, at, seq![v, k], got_from(v, k));
        }
    }
}

/// `list_concat` of one term is its elements.
proof fn lemma_as_list(r: Term, of: Term)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of]),
                xs,
            ) && says_function(call_json("list_concat"@, each(seq![of])), f)),
    ensures
        forall|w: World, at: Scope, v: Value|
            #[trigger] worth(w, of, at, v) ==> worth(w, r, at, Value::List(present(listed(v)))),
{
    assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(
        w,
        r,
        at,
        Value::List(present(listed(v))),
    ) by {
        let made = Value::List(present(listed(v)));
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            at,
            made,
        ) by {
            let (f, xs) = (x->Call_0, x->Call_1);
            lemma_plain_names("list_concat"@, each(seq![of]), f);
            assert(f == means::Function::ListConcat);
            lemma_arguments_give(w, seq![of], xs, at, seq![v]);
            lemma_together(w.env, seq![v]);
            lemma_one_list(v);
            lemma_call_gives(w, f, xs, at, seq![v], made);
        }
    }
}

/// Saying where a term is changes none of its worth.
pub(super) proof fn lemma_placed(r: Term, of: Term)
    requires
        dressed(r.formal(), of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, of, at, v) ==> worth(w, r, at, v),
{
    assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) implies worth(
        w,
        r,
        at,
        v,
    ) by {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            at,
            v,
        ) by {
            lemma_dressed_term(r.formal(), of.formal(), x);
        }
    }
}

/// A value that is one value is it once more.
proof fn lemma_one_again(v: Value)
    ensures
        one(one(v)) == one(v),
        one(v) matches Value::List(items) ==> items.len() != 1,
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_again(items[0]);
        }
    }
}

/// Equal to a text with no case ignored is that text.
proof fn lemma_same_text(e: Env, own: Map<Seq<char>, Seq<char>>, p: means::Test, a: Value, name: Seq<char>)
    requires
        p.op == means::Op::Eq,
        p.convert is None,
        taken(e, p.case) == opentide_semantics::words::Case::Exact,
    ensures
        compare(e, own, p, a, Value::Str(name)) is True <==> one(a) == Value::Str(name),
{
    let b = Value::Str(name);
    let x = one(a);
    assert(one(b) == b);
    lemma_one_again(a);
    assert(conversion(p.op, taken_if(e, p.convert)) is None);
    assert(converted(None, x, b) == Some((x, b)));
    assert(folded(opentide_semantics::words::Case::Exact, x) == x);
    assert(folded(opentide_semantics::words::Case::Exact, b) == b);
    assert(key(b) == Key::Str(name));
    assert(key(x) == Key::Str(name) <==> x == b);
}

/// Whether an entry's `key` is the one asked for, as the test says it.
proof fn lemma_keyed(w: World, p: means::Predicate, of: Term, key: Term, at: Scope, v: Value, name: Seq<char>)
    requires
        tests(p, of, Op::Eq(None), seq![key]),
        worth(w, of, at, v),
        worth(w, key, at, Value::Str(name)),
    ensures
        tells(
            w,
            p,
            at,
            exists|i: int| 0 <= i < listed(one(v)).len() && one(#[trigger] listed(one(v))[i])
                == Value::Str(name),
        ),
{
    let values = seq![Value::Str(name)];
    assert forall|i: int| 0 <= i < 1 implies worth(w, #[trigger] seq![key][i], at, values[i]) && !(
    values[i] is List) by {}
    lemma_tests_tell(w, p, of, Op::Eq(None), seq![key], at, v, values);
    let t = p->Test_0;
    Case::Exact.lemma_reads();
    let case = taken(w.env, t.case);
    let all = listed(one(v));
    assert(t.op == means::Op::Eq);
    assert(case == opentide_semantics::words::Case::Exact);
    assert forall|a: Value| #[trigger]
        compare(w.env, w.module.tokenizers, plain(t.op, case), a, Value::Str(name)) is True <==> one(
            a,
        ) == Value::Str(name) by {
        lemma_same_text(w.env, w.module.tokenizers, plain(t.op, case), a, name);
    }
    assert((exists|i: int, j: int|
        0 <= i < all.len() && 0 <= j < values.len() && #[trigger] compare(
            w.env,
            w.module.tokenizers,
            plain(t.op, case),
            all[i],
            values[j],
        ) is True) <==> (exists|i: int| 0 <= i < all.len() && one(#[trigger] all[i]) == Value::Str(
        name,
    ))) by {
        if exists|i: int| 0 <= i < all.len() && one(#[trigger] all[i]) == Value::Str(name) {
            let i = choose|i: int| 0 <= i < all.len() && one(#[trigger] all[i]) == Value::Str(name);
            assert(compare(w.env, w.module.tokenizers, plain(t.op, case), all[i], values[0]) is True);
        }
    }
}

/// What `list_filter` keeps is what its test holds for.
proof fn lemma_chosen_are(items: Seq<Value>, keep: spec_fn(Value) -> bool)
    ensures
        chosen(items, Seq::new(items.len(), |i: int| Value::Bool(keep(items[i])))) == items.filter(
            keep,
        ),
    decreases items.len(),
{
    let said = Seq::new(items.len(), |i: int| Value::Bool(keep(items[i])));
    reveal_with_fuel(Seq::filter, 2);
    reveal_with_fuel(chosen, 2);
    if items.len() > 0 {
        let before = items.drop_last();
        assert(said.drop_last() =~= Seq::new(
            before.len(),
            |i: int| Value::Bool(keep(before[i])),
        ));
        lemma_chosen_are(before, keep);
    }
}

/// A list's elements for which a test holds: `missing` of a `missing` list.
proof fn lemma_kept(
    w: World,
    r: Term,
    of: Term,
    name: Seq<char>,
    holds: Predicate,
    at: Scope,
    v: Value,
    keep: spec_fn(Value) -> bool,
)
    requires
        is_filtered(r, of, name, holds),
        worth(w, of, at, v),
        forall|i: int|
            0 <= i < listed(v).len() ==> true_when(
                w,
                holds,
                at.element(0, name, #[trigger] listed(v)[i]),
                keep(listed(v)[i]),
            ),
    ensures
        worth(
            w,
            r,
            at,
            if v is Missing {
                Value::Missing
            } else {
                Value::List(listed(v).filter(keep))
            },
        ),
{
    let items = listed(v);
    let made = if v is Missing {
        Value::Missing
    } else {
        Value::List(items.filter(keep))
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        made,
    ) by {
        let (g, xs) = (x->Call_0, x->Call_1);
        let p = g->condition;
        lemma_arguments_give(w, seq![of], xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies applies(
            w.env,
            g,
            seq![v],
            false,
            inner_of(w, g, here),
        ) == Ok::<Value, Stop>(made) by {
            let inner = inner_of(w, g, here);
            reveal(applies);
            reveal(function);
            assert(seq![v][0] == v);
            if v is Missing {
                assert(some_missing(seq![v]));
            } else {
                let each_item = |i: int| inner(i, listed(v)[i]);
                assert forall|i: int| 0 <= i < items.len() implies #[trigger] each_item(i) == Ok::<
                    Value,
                    Stop,
                >(Value::Bool(keep(items[i]))) by {
                    let there = at.element(0, name, items[i]);
                    assert(true_when(w, holds, there, keep(items[i])));
                    assert(tells(w, *p, there, keep(items[i])));
                    reveal(tells);
                    assert(alike(here.element(i as nat, name, items[i]), there));
                }
                lemma_each(items.len(), each_item);
                if let Ok(of) = each_fate(items.len(), each_item) {
                    assert forall|i: int| 0 <= i < of.len() implies of[i] == Value::Bool(
                        keep(items[i]),
                    ) by {
                        assert(each_item(i) == Ok::<Value, Stop>(of[i]));
                    }
                    assert(of =~= Seq::new(items.len(), |i: int| Value::Bool(keep(items[i]))));
                }
                lemma_chosen_are(items, keep);
                assert(!some_missing(seq![v]));
            }
        }
        lemma_call_gives(w, g, xs, at, seq![v], made);
    }
}

/// The entries of a list of labels with this key, of which `get` takes the
/// first value: the meaning's `labelled`.
proof fn lemma_label_value(v: Value, keep: spec_fn(Value) -> bool, key: Seq<char>)
    requires
        forall|e: Value| #[trigger] keep(e) == meaning::keyed_by(e, key),
    ensures
        ({
            let kept = if v is Missing {
                Value::Missing
            } else {
                Value::List(listed(v).filter(keep))
            };
            got_from(got_from(kept, Value::Str("value"@)), Value::Int(0)) == meaning::labelled(
                v,
                key,
            )
        }),
{
    reveal_strlit("value");
    let by_key = |e: Value| meaning::keyed_by(e, key);
    assert(keep =~= by_key);
    let value = Value::Str("value"@);
    if v is Missing {
        assert(listed(v) =~= seq![Value::Missing]);
        assert(!meaning::keyed_by(Value::Missing, key)) by {
            lemma_nothing("key"@);
            let keys = listed(one(get(Value::Missing, Value::Str("key"@))));
            assert(keys =~= seq![Value::Missing]);
        }
        reveal_with_fuel(Seq::filter, 2);
        assert(listed(v).filter(by_key) =~= Seq::<Value>::empty());
        lemma_empty_get();
        lemma_first_of(Value::Missing);
    } else {
        let found = listed(v).filter(keep);
        lemma_gathers(Value::List(found), "value"@);
        lemma_first_of(get(Value::List(found), value));
    }
}

/// A field of no elements is nothing.
proof fn lemma_empty_get()
    ensures
        get(Value::List(Seq::empty()), Value::Str("value"@)) == Value::Missing,
{
    let found = listed(Value::List(Seq::empty())).map_values(
        |x: Value|
            if one(x) is Map {
                value_at(one(x)->Map_0, "value"@)
            } else {
                Value::Missing
            },
    );
    assert(found =~= Seq::<Value>::empty());
    let each = found.map_values(|v: Value| listed(v));
    assert(each =~= Seq::<Seq<Value>>::empty());
    reveal_with_fuel(Seq::filter, 2);
    assert(each.flatten() =~= Seq::<Value>::empty());
}

/// What a field of a list gives is a list with nothing `missing` in it, or
/// `missing`.
proof fn lemma_gathers(of: Value, name: Seq<char>)
    requires
        of is List,
    ensures
        ({
            let got = get(of, Value::Str(name));
            got is Missing || (got is List && present(listed(got)) == got->List_0
                && got->List_0.len() > 0)
        }),
{
    let got = get(of, Value::Str(name));
    if got is List {
        let all = listed(of).map_values(
            |x: Value|
                if one(x) is Map {
                    value_at(one(x)->Map_0, name)
                } else {
                    Value::Missing
                },
        ).map_values(|v: Value| listed(v)).flatten();
        let keep = |v: Value| !(v is Missing);
        assert(got->List_0 == all.filter(keep));
        lemma_filtered_again(all, keep);
        assert(present(got->List_0) =~= got->List_0);
    }
}

proof fn lemma_filtered_again(of: Seq<Value>, keep: spec_fn(Value) -> bool)
    ensures
        of.filter(keep).filter(keep) == of.filter(keep),
    decreases of.len(),
{
    reveal_with_fuel(Seq::filter, 2);
    if of.len() > 0 {
        lemma_filtered_again(of.drop_last(), keep);
        let before = of.drop_last().filter(keep);
        if keep(of.last()) {
            assert(before.push(of.last()).drop_last() =~= before);
        }
    }
}

/// `get` of the number 0 takes the first of a gathered list.
proof fn lemma_first_of(v: Value)
    requires
        v is Missing || (v is List && present(listed(v)) == v->List_0 && v->List_0.len() > 0),
    ensures
        got_from(v, Value::Int(0)) == meaning::first(v),
{
    assert(one(Value::Int(0)) == Value::Int(0));
    if v is Missing {
        assert(listed(v) =~= seq![Value::Missing]);
        reveal_with_fuel(Seq::filter, 2);
        assert(present(listed(v)) =~= Seq::<Value>::empty());
    }
}

/// The first of some values, taken as `map access` takes it.
proof fn lemma_first_is(v: Value)
    ensures
        got_from(Value::List(present(listed(v))), Value::Int(0)) == meaning::first(v),
{
    assert(one(Value::Int(0)) == Value::Int(0));
}

} // verus!
/// `get` of two terms, placed.
#[verus_spec(r =>
    ensures
        forall|w: World, x: Scope, v: Value, k: Value|
            #![trigger worth(w, base, x, v), worth(w, key, x, k)]
            worth(w, base, x, v) && worth(w, key, x, k) ==> worth(w, r, x, got_from(v, k)),
)]
fn got(base: Term, key: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost (b, k) = (base, key); }
    let args = vec![base, key];
    proof! { assert(args@ =~= seq![b, k]); }
    let made = Term::call("get", args);
    proof_decl! { let ghost unplaced = made; }
    proof! { lemma_got(unplaced, b, k); }
    let r = made.at(at, &[]);
    proof! { lemma_placed(r, unplaced); }
    r
}

/// The elements of a term's value as a list: one that is no list is one
/// element.
#[verus_spec(r =>
    ensures
        forall|w: World, x: Scope, v: Value| #[trigger]
            worth(w, of, x, v) ==> worth(w, r, x, Value::List(present(listed(v)))),
)]
fn as_list(of: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = of; }
    let args = vec![of];
    proof! { assert(args@ =~= seq![given]); }
    let made = Term::call("list_concat", args);
    proof_decl! { let ghost unplaced = made; }
    proof! { lemma_as_list(unplaced, given); }
    let r = made.at(at, &[]);
    proof! { lemma_placed(r, unplaced); }
    r
}

/// The entries of a list of labels whose `key` is this one.
#[verus_spec(r =>
    ensures
        forall|w: World, x: Scope, v: Value| #[trigger]
            worth(w, base, x, v) ==> worth(
                w,
                r,
                x,
                if v is Missing {
                    Value::Missing
                } else {
                    Value::List(listed(v).filter(|e: Value| meaning::keyed_by(e, key@)))
                },
            ),
)]
fn entries_of(base: Term, key: &str, at: ByteSpan) -> Term {
    let entry = Term::element("$label");
    proof_decl! { let ghost element = entry; }
    let word = Term::text("key");
    proof_decl! { let ghost word_is = word; }
    let of_key = got(entry, word, at);
    let asked = Term::text(key);
    proof_decl! { let ghost (of, asked_is) = (of_key, asked); }
    let values = vec![asked];
    proof! { assert(values@ =~= seq![asked_is]); }
    let test = crate::index::test(of_key, Op::Eq(None), values);
    proof_decl! { let ghost unplaced = test; }
    let is_key = test.at(at, &[]);
    proof_decl! { let ghost (holds, given) = (is_key, base); }
    let args = vec![base];
    proof! { assert(args@ =~= seq![given]); }
    let first = Term::call("list_filter", args);
    proof_decl! { let ghost first_is = first; }
    let second = first.with("as", "$label");
    proof_decl! { let ghost second_is = second; }
    let third = second.with("where", is_key);
    proof_decl! { let ghost third_is = third; }
    let r = third.at(at, &[]);
    proof! {
        reveal_strlit("$label");
        lemma_filtered_made(first_is, second_is, third_is, given, "$label"@, holds);
        lemma_placed(r, third_is);
        assert forall|w: World, x: Scope, v: Value| #[trigger] worth(w, given, x, v) implies worth(
            w,
            r,
            x,
            if v is Missing {
                Value::Missing
            } else {
                Value::List(listed(v).filter(|e: Value| meaning::keyed_by(e, key@)))
            },
        ) by {
            let keep = |e: Value| meaning::keyed_by(e, key@);
            assert forall|i: int| 0 <= i < listed(v).len() implies true_when(
                w,
                holds,
                x.element(0, "$label"@, #[trigger] listed(v)[i]),
                keep(listed(v)[i]),
            ) by {
                let item = listed(v)[i];
                let there = x.element(0, "$label"@, item);
                assert(worth(w, element, there, item)) by {
                    assert forall|t: means::Term| #[trigger] says_term(element.formal(), t) implies gives(
                        w,
                        t,
                        there,
                        item,
                    ) by {
                        lemma_plain_gives(w, t, there, item);
                    }
                }
                reveal_strlit("key");
                lemma_text_worth(w, word_is, there, "key"@);
                lemma_text_worth(w, asked_is, there, key@);
                let found = got_from(item, Value::Str("key"@));
                assert(worth(w, of, there, found));
                assert(found == get(item, Value::Str("key"@))) by {
                    lemma_nothing("key"@);
                }
                assert forall|p: means::Predicate| #[trigger] says(holds.formal(), p) implies tells(
                    w,
                    p,
                    there,
                    keep(item),
                ) by {
                    lemma_dressed(holds.formal(), unplaced.formal(), p);
                    lemma_keyed(w, p, of, asked_is, there, found, key@);
                }
            }
            lemma_kept(w, third_is, given, "$label"@, holds, x, v, keep);
        }
    }
    r
}

/// `get`, one step at a time.
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
#[verus_spec(r =>
    ensures
        forall|w: World, x: Scope, v: Value| #[trigger]
            worth(w, base, x, v) ==> worth(w, r, x, meaning::stepped(v, step_of(*step))),
)]
fn step_into(base: Term, step: &Step, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = base; }
    match step {
        Step::Field { name, .. } => {
            let word = Term::text(name);
            proof_decl! { let ghost word_is = word; }
            let r = got(base, word, at);
            proof! {
                assert forall|w: World, x: Scope, v: Value| #[trigger] worth(w, given, x, v) implies worth(
                    w,
                    r,
                    x,
                    meaning::stepped(v, step_of(*step)),
                ) by {
                    lemma_text_worth(w, word_is, x, name@);
                    lemma_nothing(name@);
                    assert(got_from(v, Value::Str(name@)) == get(v, Value::Str(name@)));
                }
            }
            r
        }
        // As a list: a column with one message is that message, of which `get`
        // of a number would read a key.
        Step::Index(n) => {
            let number = Constant::Int(*n);
            proof_decl! { let ghost of = number; }
            let place = Term::constant(number);
            proof_decl! { let ghost place_is = place; }
            let all = as_list(base, at);
            proof_decl! { let ghost all_is = all; }
            let r = got(all, place, at);
            proof! {
                assert forall|w: World, x: Scope, v: Value| #[trigger] worth(w, given, x, v) implies worth(
                    w,
                    r,
                    x,
                    meaning::stepped(v, step_of(*step)),
                ) by {
                    lemma_constant_worth(w, of, place_is, x);
                    assert(worth(w, all_is, x, Value::List(present(listed(v)))));
                }
            }
            r
        }
        // "Map access refers to multiple values" under a repeated field, and
        // "will deterministic return the first value".
        Step::Key(key) => {
            let word = Term::text(key);
            proof_decl! { let ghost word_is = word; }
            let found = got(base, word, at);
            proof_decl! { let ghost found_is = found; }
            let all = as_list(found, at);
            proof_decl! { let ghost all_is = all; }
            let number = Constant::Int(0);
            proof_decl! { let ghost of = number; }
            let place = Term::constant(number);
            proof_decl! { let ghost place_is = place; }
            let r = got(all, place, at);
            proof! {
                assert forall|w: World, x: Scope, v: Value| #[trigger] worth(w, given, x, v) implies worth(
                    w,
                    r,
                    x,
                    meaning::stepped(v, step_of(*step)),
                ) by {
                    let value = get(v, Value::Str(key@));
                    lemma_text_worth(w, word_is, x, key@);
                    lemma_nothing(key@);
                    assert(got_from(v, Value::Str(key@)) == value);
                    assert(worth(w, found_is, x, value));
                    assert(worth(w, all_is, x, Value::List(present(listed(value)))));
                    lemma_constant_worth(w, of, place_is, x);
                    lemma_first_is(value);
                }
            }
            r
        }
        Step::Label(key) => {
            let entries = entries_of(base, key, at);
            proof_decl! { let ghost entries_is = entries; }
            let word = Term::text("value");
            proof_decl! { let ghost word_is = word; }
            let values = got(entries, word, at);
            proof_decl! { let ghost values_is = values; }
            let number = Constant::Int(0);
            proof_decl! { let ghost of = number; }
            let place = Term::constant(number);
            proof_decl! { let ghost place_is = place; }
            let r = got(values, place, at);
            proof! {
                assert forall|w: World, x: Scope, v: Value| #[trigger] worth(w, given, x, v) implies worth(
                    w,
                    r,
                    x,
                    meaning::stepped(v, step_of(*step)),
                ) by {
                    let keep = |e: Value| meaning::keyed_by(e, key@);
                    let kept = if v is Missing {
                        Value::Missing
                    } else {
                        Value::List(listed(v).filter(keep))
                    };
                    assert(worth(w, entries_is, x, kept));
                    reveal_strlit("value");
                    lemma_text_worth(w, word_is, x, "value"@);
                    assert(worth(w, values_is, x, got_from(kept, Value::Str("value"@))));
                    lemma_constant_worth(w, of, place_is, x);
                    lemma_label_value(v, keep, key@);
                }
            }
            r
        }
    }
}

verus! {

/// How many steps of a path are fields before the first that is none.
pub(super) open spec fn plain_len(steps: Seq<meaning::Step>) -> nat
    decreases steps.len(),
{
    if steps.len() > 0 && steps[0] is Field {
        1 + plain_len(steps.drop_first())
    } else {
        0
    }
}

/// The names of fields, gathered with `.` between them.
pub(super) open spec fn gathered_names(steps: Seq<meaning::Step>) -> Seq<char>
    decreases steps.len(),
{
    if steps.len() == 0 {
        Seq::empty()
    } else {
        meaning::dotted(gathered_names(steps.drop_last()), steps.last()->Field_0)
    }
}

/// The column that has what stands under these names: of an element, or of the
/// event.
pub(super) open spec fn column_of(element: Option<Seq<char>>, names: Seq<char>) -> Seq<char> {
    match element {
        Some(element) => if names.len() == 0 {
            element
        } else {
            element + seq!['.'] + names
        },
        None => names,
    }
}

/// Whether the row's column for the fields a path starts with has what the
/// meaning reads under those names in `v`.
pub(super) open spec fn holds_column(
    at: Scope,
    element: Option<Seq<char>>,
    steps: Seq<meaning::Step>,
    v: Value,
) -> bool {
    let names = gathered_names(steps.take(plain_len(steps) as int));
    one(column(Value::Map(at.row), column_of(element, names))) == meaning::at_name(v, names)
}

/// A value after each of these steps.
pub(super) open spec fn reached(v: Value, steps: Seq<meaning::Step>) -> Value
    decreases steps.len(),
{
    if steps.len() == 0 {
        v
    } else {
        meaning::stepped(reached(v, steps.drop_last()), steps.last())
    }
}

/// The text of an element's name, where the path reads one.
pub(super) open spec fn name_of(element: Option<&str>) -> Option<Seq<char>> {
    match element {
        Some(element) => Some(element@),
        None => None,
    }
}

proof fn lemma_plain_len(steps: Seq<meaning::Step>, n: nat)
    requires
        n <= steps.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] steps[i] is Field,
        n < steps.len() ==> !(steps[n as int] is Field),
    ensures
        plain_len(steps) == n,
    decreases n,
{
    if n > 0 {
        assert forall|i: int| 0 <= i < n - 1 implies #[trigger] steps.drop_first()[i] is Field by {
            assert(steps.drop_first()[i] == steps[i + 1]);
        }
        assert(steps[0] is Field);
        lemma_plain_len(steps.drop_first(), (n - 1) as nat);
    }
}

/// The names of fields are what the column is named by.
proof fn lemma_names(steps: Seq<Step>)
    requires
        forall|i: int| 0 <= i < steps.len() ==> #[trigger] steps[i] is Field,
    ensures
        spelled_path(shapes(steps)) == gathered_names(steps_of(steps)),
    decreases steps.len(),
{
    if steps.len() == 0 {
        assert(shapes(steps) =~= Seq::<meaning::Written>::empty());
        assert(steps_of(steps) =~= Seq::<meaning::Step>::empty());
    } else {
        let before = steps.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies #[trigger] before[i] is Field by {
            assert(before[i] == steps[i]);
        }
        lemma_names(before);
        assert(shapes(steps).drop_last() =~= shapes(before));
        assert(steps_of(steps).drop_last() =~= steps_of(before));
        let last = steps.last();
        assert(steps[steps.len() - 1] is Field);
        assert(shapes(steps).last() == shape(last));
        assert(steps_of(steps).last() == step_of(last));
        assert(spelled_path(shapes(steps)) =~= gathered_names(steps_of(steps)));
    }
}

/// Behind the first step that is no field, the meaning takes each step from the
/// value before it.
proof fn lemma_walked_tail(steps: Seq<meaning::Step>, v: Value, from: nat, i: nat)
    requires
        from <= i <= steps.len(),
        forall|k: int| 0 <= k < steps.len() ==> !(#[trigger] steps[k] matches meaning::Step::Field(_, true)),
    ensures
        meaning::walked(v, Map::empty(), steps, i, Seq::empty(), true) == reached(
            v,
            steps.subrange(i as int, steps.len() as int),
        ),
    decreases steps.len() - i,
{
    let tail = steps.subrange(i as int, steps.len() as int);
    if i == steps.len() {
        assert(tail =~= Seq::<meaning::Step>::empty());
    } else {
        let next = meaning::stepped(v, steps[i as int]);
        assert(!(steps[i as int] matches meaning::Step::Field(_, true)));
        assert(meaning::walked(v, Map::empty(), steps, i, Seq::empty(), true) == meaning::walked(
            next,
            Map::empty(),
            steps,
            i + 1,
            Seq::empty(),
            true,
        ));
        lemma_walked_tail(steps, next, from, i + 1);
        lemma_reached_front(v, tail);
        assert(tail.drop_first() =~= steps.subrange(i + 1int, steps.len() as int));
    }
}

/// The steps can be taken from the front as well.
proof fn lemma_reached_front(v: Value, steps: Seq<meaning::Step>)
    requires
        steps.len() > 0,
    ensures
        reached(v, steps) == reached(meaning::stepped(v, steps[0]), steps.drop_first()),
    decreases steps.len(),
{
    let next = meaning::stepped(v, steps[0]);
    if steps.len() == 1 {
        assert(steps.drop_last() =~= Seq::<meaning::Step>::empty());
        assert(steps.drop_first() =~= Seq::<meaning::Step>::empty());
    } else {
        lemma_reached_front(v, steps.drop_last());
        assert(steps.drop_last().drop_first() =~= steps.drop_first().drop_last());
        assert(steps.drop_last()[0] == steps[0]);
        assert(steps.drop_first().last() == steps.last());
    }
}

/// A path with no list to unnest, whatever a copy picks: its fields are read by
/// their gathered names, and every step behind them from the value before it.
proof fn lemma_walked_head(steps: Seq<meaning::Step>, v: Value, n: nat, i: nat)
    requires
        i <= n <= steps.len(),
        forall|k: int| 0 <= k < steps.len() ==> !(#[trigger] steps[k] matches meaning::Step::Field(_, true)),
        forall|k: int| 0 <= k < n ==> #[trigger] steps[k] is Field,
        n < steps.len() ==> !(steps[n as int] is Field),
    ensures
        meaning::walked(v, Map::empty(), steps, i, gathered_names(steps.take(i as int)), false)
            == reached(
            meaning::at_name(v, gathered_names(steps.take(n as int))),
            steps.subrange(n as int, steps.len() as int),
        ),
    decreases n - i,
{
    let name = gathered_names(steps.take(i as int));
    let tail = steps.subrange(n as int, steps.len() as int);
    if i < n {
        assert(steps[i as int] is Field);
        assert(!(steps[i as int] matches meaning::Step::Field(_, true)));
        assert(steps.take(i + 1int).drop_last() =~= steps.take(i as int));
        assert(steps.take(i + 1int).last() == steps[i as int]);
        lemma_walked_head(steps, v, n, i + 1);
    } else if n == steps.len() {
        assert(tail =~= Seq::<meaning::Step>::empty());
    } else {
        let next = meaning::stepped(meaning::at_name(v, name), steps[n as int]);
        lemma_walked_tail(steps, next, n + 1, n + 1);
        lemma_reached_front(meaning::at_name(v, name), tail);
        assert(tail.drop_first() =~= steps.subrange(n + 1int, steps.len() as int));
    }
}

} // verus!
/// The value of `steps` read from a column that holds an element, or from the
/// event's own columns.
#[expect(clippy::too_many_lines, reason = "most of it is the proof")]
#[verus_spec(r =>
    ensures
        forall|w: World, x: Scope, v: Value|
            holds_column(x, name_of(element), steps_of(steps@), v) ==> #[trigger] worth(
                w,
                r,
                x,
                meaning::walked(
                    v,
                    Map::empty(),
                    meaning::unrepeated(steps_of(steps@)),
                    0,
                    Seq::empty(),
                    false,
                ),
            ),
)]
fn value_of(element: Option<&str>, steps: &[Step], at: ByteSpan) -> Term {
    let mut plain = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            plain <= steps@.len(),
            forall|k: int| 0 <= k < plain ==> #[trigger] steps@[k] is Field,
        ensures
            plain <= steps@.len(),
            forall|k: int| 0 <= k < plain ==> #[trigger] steps@[k] is Field,
            plain < steps@.len() ==> !(steps@[plain as int] is Field),
        decreases steps@.len() - plain,
    ))]
    while plain < steps.len() {
        if !matches!(steps[plain], Step::Field { .. }) {
            break;
        }
        plain += 1;
    }
    let (head, tail) = steps.split_at(plain);
    let name = written(head);
    let column = match element {
        Some(element) if name.is_empty() => element.to_owned(),
        Some(element) => {
            let mut column = element.to_owned();
            column.push('.');
            column.push_str(&name);
            column
        }
        None => name,
    };
    proof_decl! {
        let ghost all = steps_of(steps@);
        let ghost n = plain as int;
        let ghost names = gathered_names(all.take(n));
    }
    proof! {
        assert forall|k: int| 0 <= k < head@.len() implies #[trigger] head@[k] is Field by {
            assert(head@[k] == steps@[k]);
        }
        lemma_names(head@);
        assert(steps_of(head@) =~= all.take(n));
        assert forall|k: int| 0 <= k < n implies #[trigger] all[k] is Field by {
            assert(steps@[k] is Field);
        }
        lemma_plain_len(all, plain as nat);
        reveal_strlit(".");
        assert(column@ =~= column_of(name_of(element), names));
        assert(all.subrange(n, n) =~= Seq::<meaning::Step>::empty());
    }
    let field = Term::field(&column, None);
    proof_decl! { let ghost unplaced = field; }
    let mut value = field.at(at, &[]);
    proof! {
        assert forall|w: World, x: Scope, v: Value|
            holds_column(x, name_of(element), all, v) implies #[trigger] worth(
            w,
            value,
            x,
            reached(meaning::at_name(v, names), all.subrange(n, n)),
        ) by {
            assert(worth(w, unplaced, x, meaning::at_name(v, names))) by {
                assert forall|t: means::Term| #[trigger] says_term(unplaced.formal(), t) implies gives(
                    w,
                    t,
                    x,
                    meaning::at_name(v, names),
                ) by {
                    lemma_plain_gives(w, t, x, meaning::at_name(v, names));
                }
            }
            lemma_placed(value, unplaced);
        }
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tail@.len(),
            all == steps_of(steps@),
            n + tail@.len() == steps@.len(),
            0 <= n,
            tail@ == steps@.subrange(n, steps@.len() as int),
            forall|w: World, x: Scope, v: Value|
                holds_column(x, name_of(element), all, v) ==> #[trigger] worth(
                    w,
                    value,
                    x,
                    reached(meaning::at_name(v, names), all.subrange(n, n + i)),
                ),
        decreases tail@.len() - i,
    ))]
    while i < tail.len() {
        proof_decl! { let ghost before = value; }
        value = step_into(value, &tail[i], at);
        proof! {
            let taken_so = all.subrange(n, n + i + 1);
            assert(taken_so.drop_last() =~= all.subrange(n, n + i));
            assert(taken_so.last() == step_of(tail@[i as int]));
            assert forall|w: World, x: Scope, v: Value|
                holds_column(x, name_of(element), all, v) implies #[trigger] worth(
                w,
                value,
                x,
                reached(meaning::at_name(v, names), all.subrange(n, n + i + 1)),
            ) by {
                assert(worth(w, before, x, reached(meaning::at_name(v, names), all.subrange(n, n + i))));
            }
        }
        i += 1;
    }
    proof! {
        let flat = meaning::unrepeated(all);
        assert(flat.len() == all.len());
        assert forall|k: int| 0 <= k < flat.len() implies !(#[trigger] flat[k] matches meaning::Step::Field(_, true)) by {}
        assert forall|k: int| 0 <= k < n implies #[trigger] flat[k] is Field by {
            assert(all[k] is Field);
        }
        assert(n < flat.len() ==> !(flat[n] is Field)) by {
            if n < flat.len() {
                assert(!(steps@[n] is Field));
            }
        }
        assert(gathered_names(flat.take(n)) == names) by {
            lemma_unrepeated_names(all.take(n));
            assert(flat.take(n) =~= meaning::unrepeated(all.take(n)));
        }
        assert(flat.take(0) =~= Seq::<meaning::Step>::empty());
        assert forall|w: World, x: Scope, v: Value|
            holds_column(x, name_of(element), all, v) implies #[trigger] worth(
            w,
            value,
            x,
            meaning::walked(v, Map::empty(), flat, 0, Seq::empty(), false),
        ) by {
            let start = meaning::at_name(v, names);
            lemma_walked_head(flat, v, n as nat, 0);
            lemma_reached_unrepeated(start, all.subrange(n, all.len() as int));
            assert(flat.subrange(n, flat.len() as int) =~= meaning::unrepeated(
                all.subrange(n, all.len() as int),
            ));
            assert(all.subrange(n, n + i) =~= all.subrange(n, all.len() as int));
        }
    }
    value
}

verus! {

/// Whether a field repeats is no part of its name.
proof fn lemma_unrepeated_names(steps: Seq<meaning::Step>)
    requires
        forall|k: int| 0 <= k < steps.len() ==> #[trigger] steps[k] is Field,
    ensures
        gathered_names(meaning::unrepeated(steps)) == gathered_names(steps),
    decreases steps.len(),
{
    let flat = meaning::unrepeated(steps);
    if steps.len() > 0 {
        let before = steps.drop_last();
        assert forall|k: int| 0 <= k < before.len() implies #[trigger] before[k] is Field by {
            assert(before[k] == steps[k]);
        }
        lemma_unrepeated_names(before);
        assert(flat.drop_last() =~= meaning::unrepeated(before));
        assert(steps[steps.len() - 1] is Field);
        assert(flat.last()->Field_0 == steps.last()->Field_0);
    }
}

/// Nor of what a step gives.
proof fn lemma_reached_unrepeated(v: Value, steps: Seq<meaning::Step>)
    ensures
        reached(v, meaning::unrepeated(steps)) == reached(v, steps),
    decreases steps.len(),
{
    let flat = meaning::unrepeated(steps);
    if steps.len() > 0 {
        assert(flat.drop_last() =~= meaning::unrepeated(steps.drop_last()));
        lemma_reached_unrepeated(v, steps.drop_last());
        let at = reached(v, steps.drop_last());
        assert(meaning::stepped(at, flat.last()) == meaning::stepped(at, steps.last()));
    } else {
        assert(flat =~= steps);
    }
}

} // verus!
/// Where an input's rows come from.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Source {
    Events,
    /// The entity graph, a table whose rows hold for an interval.
    Graph,
    Detections,
    /// A data table, by its name.
    Table(String),
    /// A named stage of a multi-stage query.
    Stage(String),
}

/// The columns set before the unnesting at one depth, and the list columns
/// unnested after them.
#[verus_verify]
type Level = (Vec<(String, Term)>, Vec<(String, String)>);

/// The columns of one event variable, and how its source gets them.
#[verus_verify]
pub(super) struct Input {
    pub var: String,
    /// What its columns are named by above a join. A bare field has no variable.
    pub shown: String,
    pub source: Source,
    /// Where the query first names it.
    pub at: ByteSpan,
    /// What is set and unnested at each depth.
    pub(super) depths: Vec<Level>,
    /// The paths the reference has to carry.
    pub table: BTreeSet<String>,
    /// The columns with a zero value, and that value.
    pub zeros: Vec<(String, Term)>,
}

verus! {

/// Whether an input has a column of this name: one it sets, or one that an
/// unnesting of its makes.
pub(super) open spec fn has(input: Input, name: Seq<char>) -> bool {
    exists|d: int|
        0 <= d < input.depths@.len() && (sets(#[trigger] input.depths@[d], name) || unnests(
            input.depths@[d],
            name,
        ))
}

pub(super) open spec fn sets(level: Level, name: Seq<char>) -> bool {
    exists|k: int| 0 <= k < level.0@.len() && (#[trigger] level.0@[k]).0@ == name
}

pub(super) open spec fn unnests(level: Level, name: Seq<char>) -> bool {
    exists|k: int| 0 <= k < level.1@.len() && (#[trigger] level.1@[k]).1@ == name
}

/// Whether all that one level has, another has in the same place.
pub(super) open spec fn level_extends(old: Level, new: Level) -> bool {
    &&& old.0@.len() <= new.0@.len() && new.0@.take(old.0@.len() as int) == old.0@
    &&& old.1@.len() <= new.1@.len() && new.1@.take(old.1@.len() as int) == old.1@
}

/// Whether an input is another with more columns: the same variable and source,
/// and every column where it was.
pub(super) open spec fn input_extends(old: Input, new: Input) -> bool {
    &&& new.var == old.var && new.shown == old.shown && new.source == old.source && new.at == old.at
    &&& old.depths@.len() <= new.depths@.len()
    &&& forall|d: int|
        0 <= d < old.depths@.len() ==> level_extends(#[trigger] old.depths@[d], new.depths@[d])
}

pub(super) proof fn lemma_extends_refl(of: Input)
    ensures
        input_extends(of, of),
{
    assert forall|d: int| 0 <= d < of.depths@.len() implies level_extends(
        #[trigger] of.depths@[d],
        of.depths@[d],
    ) by {
        let level = of.depths@[d];
        assert(level.0@.take(level.0@.len() as int) =~= level.0@);
        assert(level.1@.take(level.1@.len() as int) =~= level.1@);
    }
}

pub(super) proof fn lemma_extends_trans(a: Input, b: Input, c: Input)
    requires
        input_extends(a, b),
        input_extends(b, c),
    ensures
        input_extends(a, c),
{
    assert forall|d: int| 0 <= d < a.depths@.len() implies level_extends(
        #[trigger] a.depths@[d],
        c.depths@[d],
    ) by {
        let (x, y, z) = (a.depths@[d], b.depths@[d], c.depths@[d]);
        assert(level_extends(x, y));
        assert(level_extends(b.depths@[d], c.depths@[d]));
        assert(z.0@.take(x.0@.len() as int) =~= z.0@.take(y.0@.len() as int).take(x.0@.len() as int));
        assert(z.1@.take(x.1@.len() as int) =~= z.1@.take(y.1@.len() as int).take(x.1@.len() as int));
    }
}

/// An input with the same columns is one with no fewer.
pub(super) proof fn lemma_other_columns(old: Input, new: Input)
    requires
        new.depths == old.depths,
        new.var == old.var,
        new.shown == old.shown,
        new.source == old.source,
        new.at == old.at,
    ensures
        input_extends(old, new),
{
    lemma_extends_refl(old);
    assert forall|d: int| 0 <= d < old.depths@.len() implies level_extends(
        #[trigger] old.depths@[d],
        new.depths@[d],
    ) by {
        assert(level_extends(old.depths@[d], old.depths@[d]));
    }
}

/// An input keeps every name it has.
pub(super) proof fn lemma_has_kept(old: Input, new: Input, name: Seq<char>)
    requires
        input_extends(old, new),
        has(old, name),
    ensures
        has(new, name),
{
    let d = choose|d: int|
        0 <= d < old.depths@.len() && (sets(#[trigger] old.depths@[d], name) || unnests(
            old.depths@[d],
            name,
        ));
    let (x, y) = (old.depths@[d], new.depths@[d]);
    assert(level_extends(x, y));
    if sets(x, name) {
        let k = choose|k: int| 0 <= k < x.0@.len() && (#[trigger] x.0@[k]).0@ == name;
        assert(y.0@.take(x.0@.len() as int)[k] == y.0@[k]);
        assert(y.0@[k].0@ == name);
        assert(sets(y, name));
    } else {
        let k = choose|k: int| 0 <= k < x.1@.len() && (#[trigger] x.1@[k]).1@ == name;
        assert(y.1@.take(x.1@.len() as int)[k] == y.1@[k]);
        assert(y.1@[k].1@ == name);
        assert(unnests(y, name));
    }
}

/// The name of the column of a path: what the query writes, and, where the
/// path ends in a list that is unnested, the element of it.
pub(super) open spec fn column_name(steps: Seq<meaning::Step>, whole: bool) -> Seq<char> {
    let name = spelled_path(as_written(steps));
    if ends_repeated(steps) && !whole {
        "$element."@ + name
    } else {
        name
    }
}

/// The steps of a typed path as the query wrote them.
pub(super) open spec fn as_written(steps: Seq<meaning::Step>) -> Seq<meaning::Written> {
    steps.map_values(|s: meaning::Step| typed_as_written(s))
}

/// Whether a path begins with a field's name, and its names are names, which
/// have no `$`: as the parser gives them.
pub(super) open spec fn a_path(steps: Seq<meaning::Step>) -> bool {
    &&& steps.len() > 0 && (steps[0] matches meaning::Step::Field(name, _) && !name.contains('$'))
    &&& plain_names(as_written(steps))
}

/// Typing a path changes nothing of what is written: a step for each, by the
/// same name, number or key.
pub(super) proof fn lemma_typed_written(
    at: meaning::Type,
    raw: Seq<meaning::Written>,
    done: Seq<meaning::Step>,
    keyed: bool,
)
    ensures
        as_written(meaning::typed_from(at, raw, done, keyed).0) == as_written(done) + raw,
    decreases raw.len(),
{
    if raw.len() == 0 {
        assert(as_written(done) + raw =~= as_written(done));
    } else {
        let rest = raw.drop_first();
        let once = meaning::unrepeated(done);
        let last = meaning::last_unrepeated(done);
        assert(as_written(once) =~= as_written(done));
        assert(as_written(last) =~= as_written(done));
        let (next, step, again) = match raw[0] {
            meaning::Written::Name(n) => match meaning::under(at, n) {
                Some((ty, repeated)) => (ty, meaning::Step::Field(n, repeated), false),
                None => (meaning::Type::Unknown, meaning::Step::Field(n, false), false),
            },
            meaning::Written::Number(n) => (at, meaning::Step::Index(n), keyed),
            meaning::Written::Key(k) => if meaning::labels(at, done) {
                (meaning::under(at, "value"@)->Some_0.0, meaning::Step::Label(k), true)
            } else {
                (meaning::Type::Unknown, meaning::Step::Key(k), true)
            },
        };
        let base = match raw[0] {
            meaning::Written::Name(_) => done,
            meaning::Written::Number(_) => last,
            meaning::Written::Key(_) => once,
        };
        lemma_typed_written(next, rest, base.push(step), again);
        assert(as_written(base.push(step)) =~= as_written(base).push(raw[0]));
        assert(as_written(done).push(raw[0]) + rest =~= as_written(done) + raw);
    }
}

/// A path's name is that of its steps as they are written.
pub(super) proof fn lemma_spelled_steps(steps: Seq<Step>)
    ensures
        spelled_path(shapes(steps)) == column_name(steps_of(steps), true),
{
    assert(as_written(steps_of(steps)) =~= shapes(steps));
}

/// The column of a path of one field that does not repeat is its name.
pub(super) proof fn lemma_one_field(name: Seq<char>, whole: bool)
    ensures
        column_name(seq![meaning::Step::Field(name, false)], whole) == name,
{
    let steps = seq![meaning::Step::Field(name, false)];
    assert(as_written(steps) =~= seq![meaning::Written::Name(name)]);
    let written = as_written(steps);
    assert(written.drop_last() =~= Seq::<meaning::Written>::empty());
    assert(spelled_path(written.drop_last()) =~= Seq::<char>::empty());
    assert(spelled_path(written) =~= name);
}

/// Two reads that give one name are of one path as the query writes it, and
/// unnest its end alike: no two columns that hold different values share a name.
pub(super) proof fn lemma_one_column(
    a: Seq<meaning::Step>,
    a_whole: bool,
    b: Seq<meaning::Step>,
    b_whole: bool,
)
    requires
        a_path(a),
        a_path(b),
        column_name(a, a_whole) == column_name(b, b_whole),
    ensures
        as_written(a) == as_written(b),
        (ends_repeated(a) && !a_whole) == (ends_repeated(b) && !b_whole),
{
    reveal_strlit("$element.");
    let (x, y) = (as_written(a), as_written(b));
    assert(column_name(a, a_whole) == if ends_repeated(a) && !a_whole {
        "$element."@ + spelled_path(x)
    } else {
        spelled_path(x)
    });
    assert(column_name(b, b_whole) == if ends_repeated(b) && !b_whole {
        "$element."@ + spelled_path(y)
    } else {
        spelled_path(y)
    });
    let element = "$element."@;
    assert(element.len() == 9 && element[0] == '$');
    // A path's own name begins with its first field, which has no `$`.
    lemma_no_dollar(a);
    lemma_no_dollar(b);
    if (ends_repeated(a) && !a_whole) != (ends_repeated(b) && !b_whole) {
        if ends_repeated(a) && !a_whole {
            assert((element + spelled_path(x))[0] == '$');
        } else {
            assert((element + spelled_path(y))[0] == '$');
        }
        assert(false);
    }
    if ends_repeated(a) && !a_whole {
        assert(spelled_path(x) =~= (element + spelled_path(x)).skip(9));
        assert(spelled_path(y) =~= (element + spelled_path(y)).skip(9));
    }
    assert(x[0] is Name && y[0] is Name);
    lemma_one_name(x, y);
}

/// The name of a path does not begin with `$`.
proof fn lemma_no_dollar(steps: Seq<meaning::Step>)
    requires
        a_path(steps),
    ensures
        spelled_path(as_written(steps)).len() > 0,
        spelled_path(as_written(steps))[0] != '$',
{
    let written = as_written(steps);
    let name = steps[0]->Field_0;
    assert(written[0] == meaning::Written::Name(name));
    assert(name.len() > 0);
    lemma_from_the_front(written);
    assert(spelled_path(written)[0] == name[0]);
    assert(name.contains(name[0]));
}

/// A typed step as the query wrote it.
pub(super) open spec fn typed_as_written(step: meaning::Step) -> meaning::Written {
    match step {
        meaning::Step::Field(name, _) => meaning::Written::Name(name),
        meaning::Step::Index(n) => meaning::Written::Number(n),
        meaning::Step::Label(key) | meaning::Step::Key(key) => meaning::Written::Key(key),
    }
}

} // verus!
/// The repeated levels of a path read under `any` or `all`.
#[verus_verify]
pub(super) struct Quantified {
    /// Each level's list, and the name of its element.
    pub levels: Vec<(Term, String)>,
    pub leaf: Term,
    pub zero: Zero,
}

#[verus_verify]
impl Input {
    pub(super) fn new(var: &str, source: Source, at: ByteSpan) -> Self {
        Self {
            var: var.to_owned(),
            shown: if var.is_empty() { "events" } else { var }.to_owned(),
            source,
            at,
            depths: vec![(Vec::new(), Vec::new())],
            table: BTreeSet::new(),
            zeros: Vec::new(),
        }
    }

    /// Sets a column at a depth, unless one of that name is set there.
    #[verus_spec(
        ensures
            input_extends(*old(self), *final(self)),
            final(self).depths@.len() > depth,
            sets(final(self).depths@[depth as int], name@),
    )]
    fn set(&mut self, depth: usize, name: &str, term: Term) {
        self.reach(depth);
        proof_decl! { let ghost reached = *self; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == reached,
                input_extends(*old(self), *self),
                depth < self.depths@.len(),
                i <= self.depths@[depth as int].0@.len(),
            decreases self.depths@[depth as int].0@.len() - i,
        ))]
        while i < self.depths[depth].0.len() {
            if self.depths[depth].0[i].0.as_str() == name {
                return;
            }
            i += 1;
        }
        let column = (name.to_owned(), term);
        proof_decl! { let ghost before = *self; }
        self.depths[depth].0.push(column);
        proof! {
            let (x, y) = (before.depths@[depth as int], self.depths@[depth as int]);
            assert(y.0@.last().0@ == name@);
            assert(sets(y, name@));
            assert(y.0@.take(x.0@.len() as int) =~= x.0@);
            assert(y.1@.take(x.1@.len() as int) =~= x.1@);
            assert(level_extends(x, y));
            assert(input_extends(before, *self)) by {
                assert forall|d: int| 0 <= d < before.depths@.len() implies level_extends(
                    #[trigger] before.depths@[d],
                    self.depths@[d],
                ) by {
                    if d != depth {
                        let level = before.depths@[d];
                        assert(level.0@.take(level.0@.len() as int) =~= level.0@);
                        assert(level.1@.take(level.1@.len() as int) =~= level.1@);
                    }
                }
            }
            lemma_extends_trans(*old(self), before, *self);
        }
    }

    /// Makes the levels up to a depth.
    #[verus_spec(
        ensures
            input_extends(*old(self), *final(self)),
            final(self).depths@.len() > depth,
    )]
    fn reach(&mut self, depth: usize) {
        proof! { lemma_extends_refl(*self); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                input_extends(*old(self), *self),
            decreases
                depth + 1 - self.depths@.len(),
        ))]
        while self.depths.len() <= depth {
            proof_decl! { let ghost before = *self; }
            self.depths.push((Vec::new(), Vec::new()));
            proof! {
                assert(input_extends(before, *self)) by {
                    assert forall|d: int| 0 <= d < before.depths@.len() implies level_extends(
                        #[trigger] before.depths@[d],
                        self.depths@[d],
                    ) by {
                        let level = before.depths@[d];
                        assert(level.0@.take(level.0@.len() as int) =~= level.0@);
                        assert(level.1@.take(level.1@.len() as int) =~= level.1@);
                    }
                }
                lemma_extends_trans(*old(self), before, *self);
            }
        }
    }

    /// Unnests a list at a depth, as the elements of this name, unless it is
    /// unnested there.
    #[verus_spec(
        ensures
            input_extends(*old(self), *final(self)),
    )]
    fn unnest(&mut self, depth: usize, list: &str, element: &str) {
        self.reach(depth);
        proof_decl! { let ghost reached = *self; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == reached,
                input_extends(*old(self), *self),
                depth < self.depths@.len(),
                i <= self.depths@[depth as int].1@.len(),
            decreases self.depths@[depth as int].1@.len() - i,
        ))]
        while i < self.depths[depth].1.len() {
            if self.depths[depth].1[i].0.as_str() == list {
                return;
            }
            i += 1;
        }
        let made = (list.to_owned(), element.to_owned());
        proof_decl! { let ghost before = *self; }
        self.depths[depth].1.push(made);
        proof! {
            assert(input_extends(before, *self)) by {
                assert forall|d: int| 0 <= d < before.depths@.len() implies level_extends(
                    #[trigger] before.depths@[d],
                    self.depths@[d],
                ) by {
                    let (x, y) = (before.depths@[d], self.depths@[d]);
                    assert(y.0@.take(x.0@.len() as int) =~= x.0@);
                    assert(y.1@.take(x.1@.len() as int) =~= x.1@);
                }
            }
            lemma_extends_trans(*old(self), before, *self);
        }
    }

    /// A column of this input, once the zero values and the unnesting of
    /// `path` are in place. `whole` keeps the last field's list as one value.
    #[verus_spec(r =>
        ensures
            input_extends(*old(self), *final(self)),
            r@ == column_name(steps_of(path.steps@), whole),
            has(*final(self), r@),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is its proof")]
    pub(super) fn read(
        &mut self,
        profile: &Profile,
        path: &Path,
        whole: bool,
        at: ByteSpan,
    ) -> String {
        let mut element: Option<String> = None;
        let (mut depth, mut from) = (0, 0);
        let mut i = 0;
        proof! { lemma_extends_refl(*self); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant_except_break
                i <= path.steps@.len(),
                depth <= i,
                from <= i,
                input_extends(*old(self), *self),
                element matches Some(made) ==> from > 0 && ends_repeated(
                    steps_of(path.steps@.take(from as int)),
                ) && made@ == "$element."@ + spelled_path(shapes(path.steps@.take(from as int))),
                element is None ==> from == 0,
                from == 0 || element is Some,
                whole && from > 0 ==> from < path.steps@.len(),
                forall|k: int| from <= k < i ==> !#[trigger] unnested(path.steps@, k, whole),
            ensures
                from <= path.steps@.len(),
                input_extends(*old(self), *self),
                element matches Some(made) ==> from > 0 && ends_repeated(
                    steps_of(path.steps@.take(from as int)),
                ) && made@ == "$element."@ + spelled_path(shapes(path.steps@.take(from as int))),
                element is None ==> from == 0,
                whole && from > 0 ==> from < path.steps@.len(),
                forall|k: int| from <= k < path.steps@.len() ==> !#[trigger] unnested(
                    path.steps@,
                    k,
                    whole,
                ),
            decreases path.steps@.len() - i,
        ))]
        while i < path.steps.len() {
            if !matches!(path.steps[i], Step::Field { repeated: true, .. }) {
                i += 1;
                continue;
            }
            if whole && i + 1 == path.steps.len() {
                break;
            }
            let shown = written(path.steps.split_at(i + 1).0);
            let column = if element.is_none() {
                shown.clone()
            } else {
                joined("$list.", shown.as_str())
            };
            let part = path.steps.split_at(i + 1).0.split_at(from).1;
            let value = match &element {
                Some(element) => value_of(Some(element.as_str()), part, at),
                None => value_of(None, part, at),
            };
            let value = call("coalesce", vec![value, empty_list()]).at(at, &[]);
            proof_decl! { let ghost before = *self; }
            self.set(depth, column.as_str(), value);
            let made = joined("$element.", shown.as_str());
            proof_decl! { let ghost middle = *self; }
            self.unnest(depth, column.as_str(), made.as_str());
            proof! {
                lemma_extends_trans(*old(self), before, middle);
                lemma_extends_trans(*old(self), middle, *self);
                let head = path.steps@.take(i + 1);
                assert(steps_of(head).last() == step_of(path.steps@[i as int]));
                assert(ends_repeated(steps_of(head)));
            }
            element = Some(made);
            depth += 1;
            from = i + 1;
            i += 1;
        }
        let rest = path.steps.split_at(from).1;
        proof! {
            let all = steps_of(path.steps@);
            assert(as_written(all) =~= shapes(path.steps@));
            assert(path.steps@.take(path.steps@.len() as int) =~= path.steps@);
            // The path ends in an unnested list exactly where nothing is left.
            if ends_repeated(all) && !whole {
                let last = path.steps@.len() - 1;
                assert(all.last() == step_of(path.steps@[last]));
                assert(unnested(path.steps@, last, whole));
                assert(from == path.steps@.len());
            }
            if from == path.steps@.len() && from > 0 {
                assert(steps_of(path.steps@.take(from as int)) == all);
            }
        }
        let (name, value) = match &element {
            Some(element) if rest.is_empty() => (
                element.clone(),
                Term::field(element.as_str(), None).at(at, &[]),
            ),
            Some(element) => (
                written(path.steps.as_slice()),
                value_of(Some(element.as_str()), rest, at),
            ),
            None => (written(path.steps.as_slice()), value_of(None, rest, at)),
        };
        proof! {
            let all = steps_of(path.steps@);
            if element is Some && rest@.len() == 0 {
                assert(from == path.steps@.len());
                assert(ends_repeated(all));
                // A whole read stops before the last list.
                assert(!whole);
            }
            assert(name@ == column_name(all, whole));
        }
        // A data table is not the UDM schema: its rows have their columns, so
        // nothing is filled in.
        let zero = if matches!(self.source, Source::Table(_)) {
            None
        } else if whole && path.list {
            Some(empty_list())
        } else {
            path.zero.term(profile)
        };
        let value = match zero {
            Some(zero) => {
                let filled = (name.clone(), zero.again());
                proof_decl! { let ghost before = *self; }
                self.zeros.push(filled);
                proof! {
                    lemma_other_columns(before, *self);
                    lemma_extends_trans(*old(self), before, *self);
                }
                call("coalesce", vec![value, zero]).at(at, &[])
            }
            None => value,
        };
        proof_decl! { let ghost before = *self; }
        self.set(depth, name.as_str(), value);
        proof! {
            lemma_extends_trans(*old(self), before, *self);
            assert(sets(self.depths@[depth as int], name@));
            assert(has(*self, name@));
        }
        name
    }
}

/// A prefix and a name.
#[verus_spec(r =>
    ensures
        r@ == prefix@ + name@,
)]
pub(super) fn joined(prefix: &str, name: &str) -> String {
    let mut out = prefix.to_owned();
    out.push_str(name);
    out
}

verus! {

/// Whether the step at `k` is a list that a read unnests.
spec fn unnested(steps: Seq<Step>, k: int, whole: bool) -> bool {
    &&& steps[k] matches Step::Field { repeated: true, .. }
    &&& !(whole && k + 1 == steps.len())
}

} // verus!
impl Input {
    /// The column that has each value of several fields in a copy of the event
    /// of its own: `group(principal.ip, target.ip)`.
    pub(super) fn gathered(&mut self, profile: &Profile, of: &[Path], at: ByteSpan) -> String {
        let lists = of
            .iter()
            .map(|path| {
                let value = value_of(None, &path.steps, at);
                let many = |s: &Step| matches!(s, Step::Field { repeated: true, .. });
                if path.steps.iter().any(many) {
                    return call("coalesce", vec![value, empty_list()]).at(at, &[]);
                }
                let value = match path.zero.term(profile) {
                    Some(zero) => call("coalesce", vec![value, zero]).at(at, &[]),
                    None => value,
                };
                call("list", vec![value]).at(at, &[])
            })
            .collect();
        let shown: Vec<String> = of.iter().map(|path| written(&path.steps)).collect();
        let shown = format!("group({})", shown.join(", "));
        let (list, element) = (format!("$list.{shown}"), format!("$element.{shown}"));
        let all = call("list_concat", lists).at(at, &[]);
        let once = call("list_distinct", vec![all.again()]).at(at, &[]);
        let all = Term::open(&profile.unknown("group_twice"), all, once).at(at, &[]);
        self.set(0, &list, all);
        self.unnest(0, &list, &element);
        let value = Term::field(&element, None).at(at, &[]);
        let zero = of.first().and_then(|path| path.zero.term(profile));
        if let Some(zero) = zero {
            self.zeros.push((element.clone(), zero.again()));
            self.set(1, &element, call("coalesce", vec![value, zero]).at(at, &[]));
        }
        element
    }

    /// The lists and the value that `any` or `all` of a path looks at, over
    /// the event's own lists.
    pub(super) fn quantified(
        &mut self,
        profile: &Profile,
        path: &Path,
        at: ByteSpan,
    ) -> Quantified {
        let mut parts: Vec<&[Step]> = Vec::new();
        let mut from = 0;
        for (i, step) in path.steps.iter().enumerate() {
            if let Step::Field { repeated: true, .. } = step {
                parts.push(path.steps.get(from..=i).unwrap_or_default());
                from = i + 1;
            }
        }
        let rest = path.steps.get(from..).unwrap_or_default();
        let mut levels: Vec<(Term, String)> = Vec::new();
        for (n, part) in parts.iter().enumerate() {
            let list = if n == 0 {
                let shown = written(part);
                let value = call("coalesce", vec![value_of(None, part, at), empty_list()]);
                self.zeros.push((shown.clone(), empty_list()));
                self.set(0, &shown, value.at(at, &[]));
                Term::field(&shown, None)
            } else {
                let mut value = Term::element(&format!("$m{n}"));
                for step in *part {
                    value = step_into(value, step, at);
                }
                call("coalesce", vec![value, empty_list()])
            };
            levels.push((list.at(at, &[]), format!("$m{}", n + 1)));
        }
        let mut leaf = match levels.last() {
            Some((_, name)) => Term::element(name),
            None => Term::field(&written(&path.steps), None),
        }
        .at(at, &[]);
        for step in rest {
            leaf = step_into(leaf, step, at);
        }
        if let (false, Some(zero)) = (rest.is_empty(), path.zero.term(profile)) {
            leaf = call("coalesce", vec![leaf, zero]).at(at, &[]);
        }
        Quantified {
            levels,
            leaf,
            zero: path.zero.clone(),
        }
    }

    /// The source with its zero values and its unnesting, over `from`.
    ///
    /// An event with no element stays: the page's copies of an event include
    /// the one whose second `about` has no `ip`, with "" for it.
    pub(super) fn plan(&self, from: Plan, at: ByteSpan) -> Plan {
        let mut plan = from;
        for (set, lists) in &self.depths {
            if !set.is_empty() {
                let set = set.iter().map(|(n, t)| (n.clone(), t.again())).collect();
                plan = plan.map(set).at(at, &[]);
            }
            for (list, element) in lists {
                plan = plan
                    .expand(
                        vec![(list.clone(), element.clone())],
                        DropKeep::Keep,
                        DropKeep::Keep,
                        Maps::One,
                    )
                    .at(at, &[]);
            }
        }
        plan
    }

    /// The columns this input made, which a join has to carry.
    pub(super) fn columns(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (set, _) in &self.depths {
            for (name, _) in set {
                if !out.contains(name) {
                    out.push(name.clone());
                }
            }
        }
        out
    }

    /// Whether any repeated field is unnested, so that one event may give
    /// several rows.
    pub(super) fn unnests(&self) -> bool {
        self.depths.iter().any(|(_, lists)| !lists.is_empty())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_field_is_the_catalogues() {
        let event = root_message(Root::Event);
        let under = |of: &Held, name: &str| field_of(of, name);
        let Some((Found::Message(principal), false)) = under(&event, "principal") else {
            panic!("`principal` is one message");
        };
        assert!(matches!(under(&principal, "ip"), Some((Found::Text, true))));
        assert!(matches!(
            under(&event, "about"),
            Some((Found::Message(_), true))
        ));
        assert!(under(&event, "no_such_field").is_none());
        assert_eq!(walk(Root::Entity, &[]).zero, Zero::Message);
        let kind = |path: &[&str]| {
            let raw: Vec<Raw> = path.iter().map(|n| Raw::Name((*n).to_owned())).collect();
            walk(Root::Event, &raw).zero
        };
        assert!(matches!(kind(&["metadata", "event_type"]), Zero::Enum(_)));
        assert_eq!(kind(&["principal", "port"]), Zero::Int);
        assert_eq!(kind(&["no_such_field"]), Zero::Open);
    }
}
