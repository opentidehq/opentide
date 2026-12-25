//! The JSON form of a module, made in Rust: a type for each kind of part, whose
//! constructors ask for every key the specification requires, so a lowering that
//! forgets one does not compile.
//!
//! What is made here is a draft. It is a module only once `crate::seal` has
//! checked it.
//!
//! What is proved: if the definition reads the JSON of a constructor at all, it
//! reads what the constructor's name says, in the words of [`crate::made`]: a test
//! compares what it was given, a filter keeps what its predicate says. The constructors in an `impl` block without
//! `verus_verify` are not proved yet (#5238); `opentide_mir::check`, which is
//! proved, refuses what is not well formed.

use std::marker::PhantomData;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Kind as Is, Value as Known, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{duration_text, time_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as MeansValue;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

pub use opentide_mir::Json;

#[cfg(verus_keep_ghost)]
use crate::made::*;

use crate::words::{
    As, BoxRows, Case, Clash, Clock, Depends, Dialect, Dir, DropKeep, Edge, Elements, JoinKind,
    KeepTies, ListKey, Maps, Method, MissingKey, OfOne, OnEmpty, OnFailure, Over, PastApply,
    PastGroups, PastKeep, PickKind, Place, Quantor, Repeats, Span, StepTies, Truth, Wildcards,
    WordPart,
};

/// Something a key can hold.
#[verus_verify]
pub trait Value: Sized {
    #[rustfmt::skip]
    verus! {

/// What it is in the formal definition.
spec fn formal(self) -> formal::Json;

} // verus!
    /// Its JSON.
    #[verus_spec(r =>
        ensures
            json(r) == self.formal(),
    )]
    fn json(self) -> Json;
}

#[verus_spec(r =>
    ensures
        r.kind == kind,
)]
const fn made(kind: Is) -> Json {
    Json { at: 0, kind }
}

/// A text.
#[must_use]
#[verus_spec(r =>
    ensures
        json(r) == formal::Json::Str(of@),
)]
pub fn text(of: &str) -> Json {
    made(Is::Str(of.to_owned()))
}

/// A whole number.
#[must_use]
#[verus_spec(r =>
    ensures
        json(r) == formal::Json::Int(of as int),
)]
pub const fn int(of: i64) -> Json {
    made(Is::Int(of))
}

/// `true` or `false`.
#[must_use]
#[verus_spec(r =>
    ensures
        json(r) == formal::Json::Bool(of),
)]
pub const fn boolean(of: bool) -> Json {
    made(Is::Bool(of))
}

/// A list.
#[must_use]
#[verus_spec(r =>
    ensures
        json(r) == listed(of@),
)]
pub const fn list(of: Vec<Json>) -> Json {
    let r = made(Is::List(of));
    proof! { assert(json(r)->List_0 =~= listed(of@)->List_0); }
    r
}

/// An object.
#[must_use]
#[verus_spec(r =>
    ensures
        json(r) == with_members(of@),
)]
pub fn object(of: Vec<(&str, Json)>) -> Json {
    let mut all: Vec<(String, Json)> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).0@ == of@[i].0@
                && all@[i].1 == of@[i].1,
    ))]
    for (key, value) in of {
        all.push((key.to_owned(), value));
    }
    let r = made(Is::Object(all));
    proof! { assert(json(r)->Object_0 =~= with_members(of@)->Object_0); }
    r
}

/// The same value once more.
#[must_use]
#[verus_spec(r =>
    ensures
        json(r) == json(*of),
    decreases json(*of),
)]
pub fn copy(of: &Json) -> Json {
    proof! { lemma_json(*of); }
    let kind = match &of.kind {
        Is::Null => Is::Null,
        Is::Bool(b) => Is::Bool(*b),
        Is::Int(n) => Is::Int(*n),
        Is::Huge(minus, digits) => Is::Huge(*minus, digits.clone()),
        Is::Real(bits) => Is::Real(*bits),
        Is::Str(s) => Is::Str(s.clone()),
        Is::List(items) => {
            let mut all: Vec<Json> = Vec::with_capacity(items.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == listed(items@),
                    i <= items@.len(),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> json(#[trigger] all@[k]) == json(items@[k]),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof! { assert(json(*of)->List_0[i as int] == json(items@[i as int])); }
                all.push(copy(&items[i]));
                i += 1;
            }
            Is::List(all)
        }
        Is::Object(members) => {
            let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == formal::Json::Object(members_of(members@)),
                    i <= members@.len(),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ == members@[k].0@
                        && json(all@[k].1) == json(members@[k].1),
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                proof! { assert(json(*of)->Object_0[i as int].1 == json(members@[i as int].1)); }
                all.push((members[i].0.clone(), copy(&members[i].1)));
                i += 1;
            }
            Is::Object(all)
        }
    };
    let r = Json { at: of.at, kind };
    proof! {
        assert(json(r) is List ==> json(r)->List_0 =~= json(*of)->List_0);
        assert(json(r) is Object ==> json(r)->Object_0 =~= json(*of)->Object_0);
    }
    r
}

/// What is under a key of an object: the last there, as the definition has it.
#[must_use]
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> get(json(*of), key@) == Some(json(*v)),
        r is None ==> get(json(*of), key@) is None,
)]
pub fn under<'j>(of: &'j Json, key: &str) -> Option<&'j Json> {
    let Is::Object(members) = &of.kind else {
        return None;
    };
    let mut i = members.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of.kind == Is::Object(*members),
            i <= members@.len(),
            forall|k: int| i <= k < members@.len() ==> (#[trigger] members@[k]).0@ != key@,
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        if members[i].0.as_str() == key {
            proof! { lemma_under(json(*of)->Object_0, key@, i as int); }
            return Some(&members[i].1);
        }
    }
    proof! { lemma_under(json(*of)->Object_0, key@, -1); }
    None
}

/// Writes a key of an object, over what is there under it.
#[verus_spec(
    ensures
        put_in(json(*old(of)), key@, json(value), json(*final(of))),
)]
fn put(of: &mut Json, key: &str, value: Json) {
    proof! { lemma_json(*of); }
    if let Is::Object(members) = &mut of.kind {
        proof_decl! { let ghost before = members@; }
        let mut i = members.len();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                members@ == before,
                i <= members@.len(),
                forall|k: int| i <= k < members@.len() ==> (#[trigger] members@[k]).0@ != key@,
            decreases i,
        ))]
        while i > 0 && members[i - 1].0.as_str() != key {
            i -= 1;
        }
        if i > 0 {
            members[i - 1].1 = value;
            proof! { lemma_put(before, members@, key@, i - 1); }
        } else {
            members.push((key.to_owned(), value));
            proof! { lemma_put(before, members@, key@, before.len() as int); }
        }
    }
    proof! { lemma_json(*of); }
}

#[verus_verify]
impl Value for Json {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    json(self)
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        self
    }
}
#[verus_verify]
impl Value for bool {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Bool(self)
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        boolean(self)
    }
}
#[verus_verify]
impl Value for String {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Str(self@)
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        text(&self)
    }
}
#[verus_verify]
impl Value for &str {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Str(self@)
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        text(self)
    }
}
/// A count.
#[verus_verify]
impl Value for u32 {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Int(self as int)
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        #[expect(clippy::cast_lossless, reason = "a proof reads a cast")]
        int(self as i64)
    }
}

/// A length of time, in nanoseconds.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Duration(pub i64);

impl Duration {
    /// So many seconds; as many as fit where that is too many.
    #[must_use]
    pub const fn seconds(of: i64) -> Self {
        Self(of.saturating_mul(1_000_000_000))
    }
}

#[verus_verify]
impl Duration {
    /// As a module writes it: `1h30m`.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@ == duration_text(self.0 as int),
    )]
    pub fn text(self) -> String {
        shown(&Known::Duration(self.0))
    }
}
#[verus_verify]
impl Value for Duration {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Str(duration_text(self.0 as int))
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        text(&self.text())
    }
}

/// Who set a value that the query does not write.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum From {
    /// A key of the rule's platform block.
    Rule,
    /// "The author could have stated another."
    Default,
    /// "No text can change it."
    Engine,
}
#[verus_verify]
impl Value for From {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Str(
        match self {
            Self::Rule => "rule"@,
            Self::Default => "default"@,
            Self::Engine => "engine"@,
        },
    )
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        text(match self {
            Self::Rule => "rule",
            Self::Default => "default",
            Self::Engine => "engine",
        })
    }
}

/// Why a value is open, and the name that all values with the same answer
/// share. A query's come from its profile ([`crate::profile::Profile::unknown`]), so
/// that the `id` is the name of a row; a rule's, from who reads its block.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unknown {
    pub(crate) id: String,
    pub(crate) reason: String,
}

#[verus_verify]
impl Unknown {
    #[rustfmt::skip]
    verus! {

/// Its name.
pub open(crate) spec fn name(self) -> Seq<char> {
    self.id@
}

/// Why nobody states it.
pub open(crate) spec fn because(self) -> Seq<char> {
    self.reason@
}

} // verus!
    /// One that a platform's documentation leaves open: `sentinel::alert_cap`.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.name() == id@,
            r.because() == reason@,
    )]
    pub fn new(id: &str, reason: &str) -> Self {
        Self {
            id: id.to_owned(),
            reason: reason.to_owned(),
        }
    }
}

/// A value nobody states: what it may be, or anything.
#[verus_spec(r =>
    ensures
        json(r) == open_json(*why, match candidates {
            Some(of) => listed(of@),
            None => formal::Json::Str("any"@),
        }),
)]
fn open(why: &Unknown, candidates: Option<Vec<Json>>) -> Json {
    let of = match candidates {
        Some(of) => list(of),
        None => text("any"),
    };
    let r = object(vec![
        ("open", of),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ]);
    proof! { assert(json(r)->Object_0 =~= open_json(*why, json(of))->Object_0); }
    r
}

/// An option, an order or a name: the one it is, or several of which nobody
/// says which.
#[verus_verify]
pub struct Choice<T> {
    json: Json,
    of: PhantomData<T>,
}

#[verus_verify]
impl<T: Value> Choice<T> {
    /// The value it has.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == value.formal(),
    )]
    pub fn of(value: T) -> Self {
        Self {
            json: value.json(),
            of: PhantomData,
        }
    }

    /// One of two.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == open_json(*why, formal::Json::List(seq![one.formal(), other.formal()])),
    )]
    pub fn open(why: &Unknown, one: T, other: T) -> Self {
        let of = vec![one.json(), other.json()];
        proof! { assert(listed(of@)->List_0 =~= seq![one.formal(), other.formal()]); }
        Self {
            json: open(why, Some(of)),
            of: PhantomData,
        }
    }

    /// Any value the key takes.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == open_json(*why, formal::Json::Str("any"@)),
    )]
    pub fn any(why: &Unknown) -> Self {
        Self {
            json: open(why, None),
            of: PhantomData,
        }
    }
}
impl<T: Value> std::convert::From<T> for Choice<T> {
    fn from(value: T) -> Self {
        Self::of(value)
    }
}
#[verus_verify]
impl<T> Value for Choice<T> {
    #[rustfmt::skip]
    verus! {

closed spec fn formal(self) -> formal::Json {
    json(self.json)
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        self.json
    }
}

/// What an option is given as: its value, or a [`Choice`].
#[verus_verify]
pub trait Chosen<T>: Sized {
    #[rustfmt::skip]
    verus! {

/// What it is in the formal definition.
spec fn chosen(self) -> formal::Json;

} // verus!
    /// It as a choice.
    #[verus_spec(r =>
        ensures
            r.formal() == self.chosen(),
    )]
    fn choice(self) -> Choice<T>;
}
#[verus_verify]
impl<T: Value> Chosen<T> for T {
    #[rustfmt::skip]
    verus! {

open spec fn chosen(self) -> formal::Json {
    self.formal()
}

} // verus!
    #[verus_spec]
    fn choice(self) -> Choice<T> {
        Choice::of(self)
    }
}
#[verus_verify]
impl<T> Chosen<T> for Choice<T> {
    #[rustfmt::skip]
    verus! {

open spec fn chosen(self) -> formal::Json {
    self.formal()
}

} // verus!
    #[verus_spec]
    fn choice(self) -> Self {
        self
    }
}

/// A count or a length of time a node takes, with who set it.
#[verus_verify]
pub struct Limit<T> {
    json: Json,
    of: PhantomData<T>,
}

#[verus_verify]
impl<T: Value> Limit<T> {
    /// The query states it.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == value.formal(),
    )]
    pub fn stated(value: T) -> Self {
        Self {
            json: value.json(),
            of: PhantomData,
        }
    }

    /// Something else does.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == formal::Json::Object(
                seq![("value"@, value.formal()), ("from"@, from.formal())],
            ),
    )]
    pub fn by(from: From, value: T) -> Self {
        let of = object(vec![("value", value.json()), ("from", from.json())]);
        proof! {
            assert(json(of)->Object_0 =~= seq![("value"@, value.formal()), ("from"@, from.formal())]);
        }
        Self {
            json: of,
            of: PhantomData,
        }
    }

    /// Nobody says what it is; `example`, what the vendor shows.
    #[must_use]
    #[verus_spec(r =>
        ensures
            example is None ==> r.formal() == open_json(*why, formal::Json::Str("any"@)),
            example matches Some(shown) ==> put_in(
                open_json(*why, formal::Json::Str("any"@)),
                "example"@,
                shown.formal(),
                r.formal(),
            ),
    )]
    pub fn any(why: &Unknown, example: Option<T>) -> Self {
        let mut json = open(why, None);
        if let Some(example) = example {
            put(&mut json, "example", example.json());
        }
        Self {
            json,
            of: PhantomData,
        }
    }
}
#[verus_verify]
impl<T> Value for Limit<T> {
    #[rustfmt::skip]
    verus! {

closed spec fn formal(self) -> formal::Json {
    json(self.json)
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        self.json
    }
}

/// An expansion a part comes from.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Via {
    /// The name of what was expanded.
    pub name: String,
    /// Where the query's text calls it.
    pub at: Option<ByteSpan>,
    /// Where its definition is from: `query`, or what the context calls it.
    pub definition: String,
}

#[verus_spec]
fn span(at: ByteSpan) -> Json {
    list(vec![place(at.start), place(at.end)])
}

#[verus_spec]
fn place(at: usize) -> Json {
    int(i64::try_from(at).unwrap_or(i64::MAX))
}

#[verus_spec]
fn step(via: &Via) -> Json {
    let mut of = vec![("name", text(&via.name))];
    if let Some(at) = via.at {
        of.push(("at", span(at)));
    }
    of.push(("definition", text(&via.definition)));
    object(of)
}

#[verus_spec]
fn steps(via: &[Via]) -> Json {
    let mut all = Vec::with_capacity(via.len());
    #[cfg_attr(verus_keep_ghost, verus_spec())]
    for one in via {
        all.push(step(one));
    }
    list(all)
}

/// A part of a module.
macro_rules! parts {
    ($($(#[$doc:meta])* $name:ident),+) => {
        $(
            $(#[$doc])*
            #[verus_verify]
            pub struct $name(Json);

            #[verus_verify]
            impl Value for $name {
                verus! {
                closed spec fn formal(self) -> formal::Json {
                    json(self.0)
                }
                }
                #[verus_spec]
                fn json(self) -> Json { self.0 }
            }

            #[verus_verify]
            impl $name {
                /// What it is so far.
                #[must_use]
                #[verus_spec(r =>
                    ensures
                        json(*r) == self.formal(),
                )]
                pub const fn draft(&self) -> &Json { &self.0 }

                /// The same part once more.
                #[must_use]
                #[verus_spec(r =>
                    ensures
                        r.formal() == self.formal(),
                )]
                pub fn again(&self) -> Self { Self(copy(&self.0)) }

                /// With a key it need not have.
                #[must_use]
                #[verus_spec(r =>
                    ensures
                        put_in(self.formal(), key@, value.formal(), r.formal()),
                )]
                pub fn with(self, key: &str, value: impl Value) -> Self {
                    let mut of = self.0;
                    put(&mut of, key, value.json());
                    Self(of)
                }

                /// Where the query writes it, and the expansions around it. A
                /// part that has its place already keeps it.
                #[must_use]
                #[verus_spec(r =>
                    ensures
                        dressed(r.formal(), self.formal()),
                        !plainly(self.formal()) || plainly(r.formal()),
                )]
                pub fn at(self, at: ByteSpan, via: &[Via]) -> Self {
                    let mut of = self.0;
                    if under(&of, "at").is_none() {
                        dress(&mut of, "at", span(at));
                        if !via.is_empty() {
                            dress(&mut of, "via", steps(via));
                        }
                    }
                    Self(of)
                }

                /// The operator as the query writes it. A part that has one keeps it.
                #[must_use]
                #[verus_spec(r =>
                    ensures
                        dressed(r.formal(), self.formal()),
                        !plainly(self.formal()) || plainly(r.formal()),
                )]
                pub fn written(self, operator: &str) -> Self {
                    let mut of = self.0;
                    dress(&mut of, "written", text(operator));
                    Self(of)
                }
            }
        )+
    };
}

/// Writes where a part is or how it is written, if nothing says so yet.
#[verus_spec(
    requires
        key@ == "at"@ || key@ == "via"@ || key@ == "written"@,
    ensures
        dressed(json(*final(of)), json(*old(of))),
        plainly(json(*old(of))) ==> plainly(json(*final(of))),
)]
fn dress(of: &mut Json, key: &str, value: Json) {
    proof_decl! { let ghost before = *of; }
    if under(of, key).is_none() {
        put(of, key, value);
        proof! {
            lemma_dress(json(*of), json(before), key@);
            lemma_dressed_plainly(json(*of), json(before));
        }
    }
}

parts! {
    /// A value computed from a row.
    Term,
    /// A test on a row: true, false or unknown.
    Predicate,
    /// A table.
    Plan,
    /// A value of many rows.
    Aggregate,
    /// A step of a sequence.
    Step
}

/// Which side of a join, or which step, a column is read from.
pub type Side<'s> = Option<&'s str>;

/// A constant.
#[verus_verify]
pub enum Constant {
    /// No value.
    Missing,
    /// `true` or `false`.
    Bool(bool),
    /// A whole number.
    Int(i64),
    /// Any other number.
    Real(f64),
    /// A text.
    Text(String),
    /// A time, in nanoseconds since the epoch.
    Time(i64),
    /// A length of time.
    Duration(Duration),
    /// An address, as it is written.
    Ip(String),
    /// A list or a map, in JSON.
    Json(Json),
}

#[verus_verify]
impl Constant {
    #[rustfmt::skip]
    verus! {

/// What it is in the formal definition, and the type it is written with.
pub open spec fn says(self) -> (formal::Json, Option<Seq<char>>) {
    match self {
        Self::Missing => (formal::Json::Null, None),
        Self::Bool(b) => (formal::Json::Bool(b), None),
        Self::Int(n) => (formal::Json::Int(n as int), None),
        Self::Real(x) => (formal::Json::Real(x.to_bits_spec()), Some("real"@)),
        Self::Text(s) => (formal::Json::Str(s@), None),
        Self::Time(at) => (formal::Json::Str(time_text(at as int)), Some("time"@)),
        Self::Duration(d) => (d.formal(), Some("duration"@)),
        Self::Ip(a) => (formal::Json::Str(a@), Some("ip"@)),
        Self::Json(j) => (json(j), None),
    }
}

} // verus!
    #[verus_spec(r =>
        ensures
            json(r.0) == self.says().0,
            r.1 matches Some(kind) ==> self.says().1 == Some(kind@),
            r.1 is None ==> self.says().1 is None,
    )]
    fn json(self) -> (Json, Option<&'static str>) {
        match self {
            Self::Missing => (made(Is::Null), None),
            Self::Bool(b) => (boolean(b), None),
            Self::Int(n) => (int(n), None),
            Self::Real(x) => (made(Is::Real(x.to_bits())), Some("real")),
            Self::Text(s) => (text(&s), None),
            Self::Time(at) => (text(&shown(&Known::Time(at))), Some("time")),
            Self::Duration(d) => (d.json(), Some("duration")),
            Self::Ip(a) => (text(&a), Some("ip")),
            Self::Json(j) => (j, None),
        }
    }
}

/// A time or a length of time as a module writes it.
#[verus_spec(r =>
    ensures
        *of matches Known::Time(at) ==> r@ == time_text(at as int),
        *of matches Known::Duration(n) ==> r@ == duration_text(n as int),
)]
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "Verus has no specification of `Option::unwrap_or_default`"
)]
fn shown(of: &Known) -> String {
    match as_text(of) {
        Some(text) => text,
        None => String::new(),
    }
}

/// A list of things that are all of one kind.
#[verus_spec(r =>
    ensures
        json(r) == each(of@),
)]
fn all<T: Value>(of: Vec<T>) -> Json {
    let mut out: Vec<Json> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < out@.len() ==> json(#[trigger] out@[i]) == of@[i].formal(),
    ))]
    for one in of {
        out.push(one.json());
    }
    proof! { assert(listed(out@)->List_0 =~= each(of@)->List_0); }
    list(out)
}

#[verus_spec(r =>
    ensures
        json(r) == each(of@),
)]
fn terms(of: Vec<Term>) -> Json {
    all(of)
}

#[verus_spec(r =>
    ensures
        json(r) == each(of@),
)]
fn names(of: Vec<String>) -> Json {
    all(of)
}

/// Names, each with its term.
#[verus_spec(r =>
    ensures
        json(r) == each_pair(of@),
)]
fn pairs(of: Vec<(String, Term)>) -> Json {
    let mut out: Vec<Json> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < out@.len() ==> json(#[trigger] out@[i]) == pair(of@[i]),
    ))]
    for (name, term) in of {
        let one = vec![text(&name), term.0];
        proof! { assert(listed(one@)->List_0 =~= pair((name, term))->List_0); }
        out.push(list(one));
    }
    proof! { assert(listed(out@)->List_0 =~= each_pair(of@)->List_0); }
    list(out)
}

#[verus_verify]
impl Term {
    /// A column of the row.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Field(
                name@,
                match side {
                    Some(side) => Some(side@),
                    None => None,
                },
            ),
    )]
    pub fn field(name: &str, side: Side<'_>) -> Self {
        let mut of = vec![("field", text(name))];
        if let Some(side) = side {
            of.push(("of", text(side)));
        }
        let r = object(of);
        proof! {
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x
                == means::Term::Field(
                name@,
                match side {
                    Some(side) => Some(side@),
                    None => None,
                },
            ) by {
                let column = ("field"@, formal::Json::Str(name@));
                match side {
                    Some(side) => {
                        assert(json(r)->Object_0 =~= seq![column, ("of"@, formal::Json::Str(side@))]);
                        lemma_field_of(name@, side@, x);
                    },
                    None => {
                        assert(json(r)->Object_0 =~= seq![column]);
                        lemma_field(name@, x);
                    },
                }
            }
        }
        Self(r)
    }

    /// A constant the query writes.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Const(v) && constant_says(of.says(), v)),
    )]
    pub fn constant(of: Constant) -> Self {
        proof_decl! { let ghost says = of.says(); }
        let (value, kind) = of.json();
        let mut members = vec![("const", value)];
        if let Some(kind) = kind {
            members.push(("type", text(kind)));
        }
        let r = object(members);
        proof! {
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Const(v) && constant_says(says, v)) by {
                match says.1 {
                    Some(kind) => {
                        assert(json(r)->Object_0 =~= seq![
                            ("const"@, says.0),
                            ("type"@, formal::Json::Str(kind)),
                        ]);
                        lemma_typed(says.0, kind, x);
                    },
                    None => {
                        assert(json(r)->Object_0 =~= seq![("const"@, says.0)]);
                        lemma_constant(says.0, x);
                    },
                }
            }
        }
        Self(r)
    }

    /// A text the query writes.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x
                == means::Term::Const(MeansValue::Str(of@)),
    )]
    pub fn text(of: &str) -> Self {
        Self::constant(Constant::Text(of.to_owned()))
    }

    /// A core function of its arguments. Its options go in with [`Self::with`].
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == call_json(function@, each(args@)),
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Call(f, xs, false) && terms_say(each(args@), xs)
                    && says_function(call_json(function@, each(args@)), f)),
    )]
    pub fn call(function: &str, args: Vec<Self>) -> Self {
        let r = object(vec![("call", text(function)), ("args", terms(args))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("call"@, formal::Json::Str(function@)), ("args"@, each(args@))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Call(f, xs, false) && terms_say(each(args@), xs)
                    && says_function(call_json(function@, each(args@)), f)) by {
                lemma_call(function@, each(args@), x);
            }
        }
        Self(r)
    }

    /// The first term whose predicate is true.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Choose(ps, other) && cases_say(cases@, ps) && match (otherwise, other) {
                    (Some(of), Some(x)) => says_term(of.formal(), *x),
                    (None, None) => true,
                    _ => false,
                }),
    )]
    pub fn choose(cases: Vec<(Predicate, Self)>, otherwise: Option<Self>) -> Self {
        let mut all: Vec<Json> = Vec::with_capacity(cases.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == cases@,
                all@.len() == iter.index(),
                forall|i: int| 0 <= i < all@.len() ==> json(#[trigger] all@[i]) == case(cases@[i]),
        ))]
        for (when, then) in cases {
            let one = vec![when.0, then.0];
            proof! { assert(listed(one@)->List_0 =~= case((when, then))->List_0); }
            all.push(list(one));
        }
        proof! { assert(listed(all@)->List_0 =~= each_case(cases@)->List_0); }
        let mut of = vec![("choose", list(all))];
        if let Some(otherwise) = otherwise {
            of.push(("else", otherwise.0));
        }
        let r = object(of);
        proof! {
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Choose(ps, other) && cases_say(cases@, ps) && match (otherwise, other) {
                    (Some(of), Some(x)) => says_term(of.formal(), *x),
                    (None, None) => true,
                    _ => false,
                }) by {
                match otherwise {
                    Some(of) => {
                        assert(json(r)->Object_0 =~= seq![("choose"@, each_case(cases@)), ("else"@, of.formal())]);
                        lemma_choose_else(cases@, of.formal(), x);
                    },
                    None => {
                        assert(json(r)->Object_0 =~= seq![("choose"@, each_case(cases@))]);
                        lemma_choose(cases@, x);
                    },
                }
            }
        }
        Self(r)
    }

    /// A predicate as a value.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Bool(p) && says(of.formal(), *p)),
    )]
    pub fn bool(of: Predicate) -> Self {
        let r = object(vec![("bool", of.0)]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("bool"@, of.formal())]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Bool(p) && says(of.formal(), *p)) by {
                lemma_bool(of.formal(), x);
            }
        }
        Self(r)
    }

    /// A column of a plan's one row.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Scalar(p, c, params) && says_plan(plan.formal(), *p) && c == column@
                    && params.len() == 0),
    )]
    pub fn scalar(plan: Plan, column: &str) -> Self {
        let r = object(vec![("scalar", plan.0), ("column", text(column))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("scalar"@, plan.formal()), ("column"@, formal::Json::Str(column@))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Scalar(p, c, params) && says_plan(plan.formal(), *p) && c == column@
                    && params.len() == 0) by {
                lemma_scalar(plan.formal(), column@, x);
            }
        }
        Self(r)
    }

    /// The run's time.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Now,
    )]
    pub fn now() -> Self {
        let r = object(vec![("run", text("now"))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("run"@, formal::Json::Str("now"@))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x == means::Term::Now by {
                lemma_now(x);
            }
        }
        Self(r)
    }

    /// The start of the window the run reads, or its end.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == (if start {
                means::Term::Start
            } else {
                means::Term::End
            }),
    )]
    pub fn edge(start: bool) -> Self {
        let r = object(vec![("run", text(if start { "start" } else { "end" }))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("run"@, formal::Json::Str(if start { "start"@ } else { "end"@ }))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x == (if start {
                means::Term::Start
            } else {
                means::Term::End
            }) by {
                if start { lemma_start(x); } else { lemma_end(x); }
            }
        }
        Self(r)
    }

    /// A value `apply` or `scalar` passes in.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Param(name@),
    )]
    pub fn param(name: &str) -> Self {
        let r = object(vec![("param", text(name))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("param"@, formal::Json::Str(name@))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x == means::Term::Param(name@) by {
                lemma_param(name@, x);
            }
        }
        Self(r)
    }

    /// The element a list function, `some` or `every` looks at.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Element(name@),
    )]
    pub fn element(name: &str) -> Self {
        let r = object(vec![("element", text(name))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("element"@, formal::Json::Str(name@))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x == means::Term::Element(name@) by {
                lemma_element(name@, x);
            }
        }
        Self(r)
    }

    /// Every value of the row.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Row,
    )]
    pub fn row() -> Self {
        let r = object(vec![("row", text("values"))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("row"@, formal::Json::Str("values"@))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x == means::Term::Row by {
                lemma_row(x);
            }
        }
        Self(r)
    }

    /// A call nobody can compute.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            r.formal() == formal::Json::Object(of.says()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Opaque(call) && box_says(of, call)),
    )]
    pub fn boxed(of: Boxed) -> Self {
        let r = object(of.members());
        proof! {
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Opaque(call) && box_says(of, call)) by {
                lemma_boxed(of, x);
            }
        }
        Self(r)
    }

    /// One of two terms.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Open(of) && term_opens(of, *why, one.formal(), other.formal())),
    )]
    pub fn open(why: &Unknown, one: Self, other: Self) -> Self {
        let of = vec![one.0, other.0];
        let r = open(why, Some(of));
        proof! {
            assert(listed(of@)->List_0 =~= seq![one.formal(), other.formal()]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Open(of) && term_opens(of, *why, one.formal(), other.formal())) by {
                lemma_open_term(*why, one.formal(), other.formal(), x);
            }
        }
        Self(r)
    }

    /// Any value.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Open(of) && of.id == why.name() && of.candidates is None),
    )]
    pub fn any(why: &Unknown) -> Self {
        let r = open(why, None);
        proof! {
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Open(of) && of.id == why.name() && of.candidates is None) by {
                lemma_any_term(*why, x);
            }
        }
        Self(r)
    }

    /// A term that JSON already writes: a profile's.
    #[verus_spec(r =>
        ensures
            r.formal() == json(of),
    )]
    pub const fn from_json(of: Json) -> Self {
        Self(of)
    }
}

impl Term {
    /// The constant it is, where it is one.
    #[must_use]
    pub fn as_constant(&self) -> Option<(&Json, Option<&str>)> {
        let kind = match under(&self.0, "type").map(|t| &t.kind) {
            Some(Is::Str(kind)) => Some(kind.as_str()),
            _ => None,
        };
        under(&self.0, "const").map(|value| (value, kind))
    }
}

/// How a test compares.
#[verus_verify]
pub enum Op {
    /// Equal; the letter case is exact when left out.
    Eq(Option<Choice<Case>>),
    /// Less.
    Lt,
    /// Less or equal.
    Le,
    /// Greater.
    Gt,
    /// Greater or equal.
    Ge,
    /// Starts with.
    Prefix(Choice<Case>),
    /// Ends with.
    Suffix(Choice<Case>),
    /// Contains.
    Contains(Choice<Case>),
    /// The whole text matches a pattern.
    Glob(Choice<Case>, Wildcards),
    /// Matches a regular expression, with these flags.
    Regex(Choice<Case>, Dialect, &'static str, Span),
    /// Has the value between words, as this tokenizer cuts them.
    Word(Choice<Case>, Choice<&'static str>, WordPart),
    /// Is in the network.
    Cidr,
}

#[verus_verify]
impl Op {
    #[rustfmt::skip]
    verus! {

/// Its word in the formal definition.
pub open spec fn name(self) -> Seq<char> {
    match self {
        Self::Eq(_) => "eq"@,
        Self::Lt => "lt"@,
        Self::Le => "le"@,
        Self::Gt => "gt"@,
        Self::Ge => "ge"@,
        Self::Prefix(_) => "prefix"@,
        Self::Suffix(_) => "suffix"@,
        Self::Contains(_) => "contains"@,
        Self::Glob(..) => "glob"@,
        Self::Regex(..) => "regex"@,
        Self::Word(..) => "word"@,
        Self::Cidr => "cidr"@,
    }
}

/// The options that are its own.
pub open spec fn says(self) -> Seq<(Seq<char>, formal::Json)> {
    match self {
        Self::Eq(Some(case))
        | Self::Prefix(case)
        | Self::Suffix(case)
        | Self::Contains(case) => seq![("case"@, case.formal())],
        Self::Glob(case, wildcards) => seq![
            ("case"@, case.formal()),
            ("wildcards"@, wildcards.formal()),
        ],
        Self::Regex(case, dialect, flags, span) => seq![
            ("case"@, case.formal()),
            ("dialect"@, dialect.formal()),
        ] + (if flags@.len() == 0 {
            seq![]
        } else {
            seq![("flags"@, formal::Json::Str(flags@))]
        }) + seq![("span"@, span.formal())],
        Self::Word(case, tokenizer, part) => seq![
            ("case"@, case.formal()),
            ("tokenizer"@, tokenizer.formal()),
            ("part"@, part.formal()),
        ],
        _ => seq![],
    }
}

} // verus!
    #[verus_spec(r =>
        ensures
            r@ == self.name(),
    )]
    const fn word(&self) -> &'static str {
        match self {
            Self::Eq(_) => "eq",
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Gt => "gt",
            Self::Ge => "ge",
            Self::Prefix(_) => "prefix",
            Self::Suffix(_) => "suffix",
            Self::Contains(_) => "contains",
            Self::Glob(..) => "glob",
            Self::Regex(..) => "regex",
            Self::Word(..) => "word",
            Self::Cidr => "cidr",
        }
    }

    /// Adds its options to the members of a test.
    #[verus_spec(
        ensures
            written(final(to)@) == written(old(to)@) + self.says(),
    )]
    fn options(self, to: &mut Vec<(&str, Json)>) {
        proof_decl! { let ghost before = written(to@); }
        match self {
            Self::Eq(Some(case))
            | Self::Prefix(case)
            | Self::Suffix(case)
            | Self::Contains(case) => to.push(("case", case.json())),
            Self::Glob(case, wildcards) => {
                to.push(("case", case.json()));
                to.push(("wildcards", wildcards.json()));
            }
            Self::Regex(case, dialect, flags, span) => {
                to.push(("case", case.json()));
                to.push(("dialect", dialect.json()));
                if !flags.is_empty() {
                    to.push(("flags", text(flags)));
                }
                to.push(("span", span.json()));
            }
            Self::Word(case, tokenizer, part) => {
                to.push(("case", case.json()));
                to.push(("tokenizer", tokenizer.json()));
                to.push(("part", part.json()));
            }
            Self::Eq(None) | Self::Lt | Self::Le | Self::Gt | Self::Ge | Self::Cidr => {}
        }
        proof! { assert(written(to@) =~= before + self.says()); }
    }
}

#[verus_verify]
impl Predicate {
    /// Every one of them. A chain of one connective is one list.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(of@, ps)),
    )]
    pub fn all(of: Vec<Self>) -> Self {
        let r = object(vec![("all", all(of))]);
        proof! {
            let written = seq![("all"@, each(of@))];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (p matches means::Predicate::All(ps) && each_says(of@, ps)) by {
                let parts = each(of@)->List_0;
                lemma_all(parts, p);
                let ps = p->All_0;
                assert forall|i: int| 0 <= i < of@.len() implies says(
                    (#[trigger] of@[i]).formal(),
                    ps[i],
                ) by {
                    assert(parts[i] == of@[i].formal());
                }
            }
        }
        Self(r)
    }

    /// One of them, or more.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(of@, ps)),
    )]
    pub fn some_of(of: Vec<Self>) -> Self {
        let r = object(vec![("any", all(of))]);
        proof! {
            let written = seq![("any"@, each(of@))];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (p matches means::Predicate::Any(ps) && each_says(of@, ps)) by {
                let parts = each(of@)->List_0;
                lemma_any(parts, p);
                let ps = p->Any_0;
                assert forall|i: int| 0 <= i < of@.len() implies says(
                    (#[trigger] of@[i]).formal(),
                    ps[i],
                ) by {
                    assert(parts[i] == of@[i].formal());
                }
            }
        }
        Self(r)
    }

    /// Not it. An unknown stays unknown.
    #[must_use]
    #[expect(
        clippy::should_implement_trait,
        reason = "named after the node, as every constructor here"
    )]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
    )]
    pub fn not(of: Self) -> Self {
        let r = object(vec![("not", of.0)]);
        proof! {
            let written = seq![("not"@, of.formal())];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (p matches means::Predicate::Not(q) && says(of.formal(), *q)) by {
                lemma_not(of.formal(), p);
            }
        }
        Self(r)
    }

    /// False when it is unknown.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(of.formal(), *q)),
    )]
    pub fn settle(of: Self) -> Self {
        let r = object(vec![("settle", of.0)]);
        proof! {
            let written = seq![("settle"@, of.formal())];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (p matches means::Predicate::Settle(q) && says(of.formal(), *q)) by {
                lemma_settle(of.formal(), p);
            }
        }
        Self(r)
    }

    /// Always the same.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> p == means::Predicate::Lit(of),
    )]
    pub fn literal(of: Truth) -> Self {
        let r = object(vec![("lit", of.json())]);
        proof! {
            let written = seq![("lit"@, of.formal())];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies p == means::Predicate::Lit(of) by {
                lemma_literal(of, p);
            }
        }
        Self(r)
    }

    /// Whether a term has a value.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == one("present"@, of.formal()),
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(of.formal(), x) && empty == means::Choice::Set(false)),
    )]
    pub fn present(of: Term) -> Self {
        let r = object(vec![("present", of.0)]);
        proof! {
            let written = seq![("present"@, of.formal())];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (p matches means::Predicate::Present(x, empty) && says_term(of.formal(), x) && empty == means::Choice::Set(false)) by {
                lemma_present(of.formal(), p);
            }
        }
        Self(r)
    }

    /// The value of a boolean term.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(of.formal(), x)),
    )]
    pub fn truth(of: Term) -> Self {
        let r = object(vec![("truth", of.0)]);
        proof! {
            let written = seq![("truth"@, of.formal())];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (p matches means::Predicate::Truth(x) && says_term(of.formal(), x)) by {
                lemma_truth(of.formal(), p);
            }
        }
        Self(r)
    }

    /// Whether an element of a list, called `name` in it, meets a predicate.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Some(x, element, q) && says_term(of.formal(), x) && element == name@ && says(meets.formal(), *q)),
    )]
    pub fn some(of: Term, name: &str, meets: Self) -> Self {
        let r = object(vec![("some", of.0), ("as", text(name)), ("where", meets.0)]);
        proof! {
            let written = seq![("some"@, of.formal()), ("as"@, formal::Json::Str(name@)), ("where"@, meets.formal())];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (p matches means::Predicate::Some(x, element, q) && says_term(of.formal(), x) && element == name@ && says(meets.formal(), *q)) by {
                lemma_some(of.formal(), name@, meets.formal(), p);
            }
        }
        Self(r)
    }

    /// Whether every one does.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Every(x, element, q) && says_term(of.formal(), x) && element == name@ && says(meets.formal(), *q)),
    )]
    pub fn every(of: Term, name: &str, meets: Self) -> Self {
        let r = object(vec![
            ("every", of.0),
            ("as", text(name)),
            ("where", meets.0),
        ]);
        proof! {
            let written = seq![("every"@, of.formal()), ("as"@, formal::Json::Str(name@)), ("where"@, meets.formal())];
            assert(json(r)->Object_0 =~= written);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (p matches means::Predicate::Every(x, element, q) && says_term(of.formal(), x) && element == name@ && says(meets.formal(), *q)) by {
                lemma_every(of.formal(), name@, meets.formal(), p);
            }
        }
        Self(r)
    }

    /// One value compared with others, and what the test gives when the
    /// comparison is undecided. What else it can say goes in with the methods
    /// below.
    #[must_use]
    #[verus_spec(r =>
        ensures
            compares(r.formal(), of.formal(), op, each(values@), missing.chosen()),
    )]
    pub fn test(of: Term, op: Op, values: Vec<Term>, missing: impl Chosen<Truth>) -> Self {
        let mut members = vec![
            ("test", of.0),
            ("op", text(op.word())),
            ("values", terms(values)),
        ];
        proof! {
            assert(written(members@) =~= seq![
                ("test"@, of.formal()),
                ("op"@, formal::Json::Str(op.name())),
                ("values"@, each(values@)),
            ]);
        }
        op.options(&mut members);
        proof_decl! { let ghost before = members@; }
        members.push(("missing", missing.choice().json()));
        let r = object(members);
        proof! {
            assert(written(members@) =~= written(before) + seq![("missing"@, missing.chosen())]);
            assert(written(members@) =~= seq![
                ("test"@, of.formal()),
                ("op"@, formal::Json::Str(op.name())),
                ("values"@, each(values@)),
            ] + op.says() + seq![("missing"@, missing.chosen())]);
            assert(with_members(members@)->Object_0 =~= seq![
                ("test"@, of.formal()),
                ("op"@, formal::Json::Str(op.name())),
                ("values"@, each(values@)),
            ] + op.says() + seq![("missing"@, missing.chosen())]);
        }
        Self(r)
    }

    /// The operator is written negated.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "negated"@, formal::Json::Bool(true), r.formal()),
    )]
    pub fn negated(self) -> Self {
        self.with("negated", true)
    }

    /// What the test gives when both sides are missing.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "both_missing"@, gives.chosen(), r.formal()),
    )]
    pub fn both_missing(self, gives: impl Chosen<Truth>) -> Self {
        self.with("both_missing", gives.choice())
    }

    /// How many of the values must match.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "match"@, how_many.formal(), r.formal()),
    )]
    pub fn matching(self, how_many: Quantor) -> Self {
        self.with("match", how_many)
    }

    /// What both sides are converted to first.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "as"@, to.chosen(), r.formal()),
    )]
    pub fn converted(self, to: impl Chosen<As>) -> Self {
        self.with("as", to.choice())
    }

    /// What a tested list of several values does.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "elements"@, how.chosen(), r.formal()),
    )]
    pub fn elements(self, how: impl Chosen<Elements>) -> Self {
        self.with("elements", how.choice())
    }

    /// The query does not write it: who does.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "from"@, who.formal(), r.formal()),
    )]
    pub fn from(self, who: From) -> Self {
        self.with("from", who)
    }

    /// One of two predicates.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (
                p matches means::Predicate::Open(of) && opens(of, *why, one.formal(), other.formal())),
    )]
    pub fn open(why: &Unknown, one: Self, other: Self) -> Self {
        let of = vec![one.0, other.0];
        let r = open(why, Some(of));
        proof! {
            assert(listed(of@)->List_0 =~= seq![one.formal(), other.formal()]);
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (
                p matches means::Predicate::Open(of) && opens(of, *why, one.formal(), other.formal())) by {
                lemma_open(*why, one.formal(), other.formal(), p);
            }
        }
        Self(r)
    }

    /// A predicate that JSON already writes: a profile's.
    #[verus_spec(r =>
        ensures
            r.formal() == json(of),
    )]
    pub const fn from_json(of: Json) -> Self {
        Self(of)
    }
}

/// Why a call is a box.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Why {
    /// "Known, and not computable."
    Closed,
    /// "No definition found."
    Unresolved,
    /// "This implementation does not lower it."
    Unsupported,
    /// "The text is built at run time."
    Dynamic,
}
#[verus_verify]
impl Value for Why {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Str(
        match self {
            Self::Closed => "closed"@,
            Self::Unresolved => "unresolved"@,
            Self::Unsupported => "unsupported"@,
            Self::Dynamic => "dynamic"@,
        },
    )
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        text(match self {
            Self::Closed => "closed",
            Self::Unresolved => "unresolved",
            Self::Unsupported => "unsupported",
            Self::Dynamic => "dynamic",
        })
    }
}

/// An argument of a box.
#[verus_verify]
pub enum Argument {
    /// The whole row.
    Row,
    /// A term.
    Of(Term),
    /// A term the call names.
    Named(String, Term),
}

/// "A part whose answer nobody can compute from the query": the vendor's name
/// for the call, why, and what is known of its answer. What is left `None` is
/// the worst case.
#[verus_verify]
pub struct Boxed {
    /// The vendor's name for the call.
    pub name: String,
    /// Why it is a box.
    pub why: Why,
    /// Its arguments, in the vendor's order.
    pub args: Vec<Argument>,
    /// What its answer depends on.
    pub reads: Option<Depends>,
    /// Whether equal inputs give equal answers.
    pub same_answer: Option<Repeats>,
    /// What it does when it fails.
    pub on_failure: Option<OnFailure>,
}

#[verus_verify]
impl Boxed {
    /// A call of which nothing is known.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.name@ == name@,
            r.why == why,
            r.args == args,
            r.reads is None,
            r.same_answer is None,
            r.on_failure is None,
    )]
    pub fn new(name: &str, why: Why, args: Vec<Argument>) -> Self {
        Self {
            name: name.to_owned(),
            why,
            args,
            reads: None,
            same_answer: None,
            on_failure: None,
        }
    }

    #[rustfmt::skip]
    verus! {

/// Its members in the formal definition.
pub open spec fn says(self) -> Seq<(Seq<char>, formal::Json)> {
    seq![
        ("box"@, formal::Json::Str(self.name@)),
        ("args"@, each_argument(self.args@)),
        ("why"@, self.why.formal()),
    ] + (match self.reads {
        Some(of) => seq![("reads"@, of.formal())],
        None => seq![],
    }) + (match self.same_answer {
        Some(of) => seq![("same_answer"@, of.formal())],
        None => seq![],
    }) + (match self.on_failure {
        Some(of) => seq![("on_failure"@, of.formal())],
        None => seq![],
    })
}

} // verus!
    #[verus_spec(r =>
        ensures
            written(r@) == self.says(),
    )]
    fn members(self) -> Vec<(&'static str, Json)> {
        let mut args: Vec<Json> = Vec::with_capacity(self.args.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == self.args@,
                args@.len() == iter.index(),
                forall|i: int| 0 <= i < args@.len() ==> json(#[trigger] args@[i]) == argument(self.args@[i]),
        ))]
        for one in self.args {
            args.push(match one {
                Argument::Row => {
                    let all = vec![("row", boolean(true))];
                    proof! { assert(written(all@) =~= seq![("row"@, formal::Json::Bool(true))]); }
                    object(all)
                }
                Argument::Of(term) => term.0,
                Argument::Named(name, term) => {
                    let both = vec![text(&name), term.0];
                    proof! { assert(listed(both@)->List_0 =~= pair((name, term))->List_0); }
                    list(both)
                }
            });
        }
        proof! { assert(listed(args@)->List_0 =~= each_argument(self.args@)->List_0); }
        let mut of = vec![
            ("box", text(&self.name)),
            ("args", list(args)),
            ("why", self.why.json()),
        ];
        if let Some(reads) = self.reads {
            of.push(("reads", reads.json()));
        }
        if let Some(same) = self.same_answer {
            of.push(("same_answer", same.json()));
        }
        if let Some(fails) = self.on_failure {
            of.push(("on_failure", fails.json()));
        }
        proof! { assert(written(of@) =~= self.says()); }
        of
    }
}

/// An order: its keys.
#[derive(Default)]
pub struct Order(pub Vec<(Term, Choice<Dir>, Choice<Place>)>);
impl Value for Order {
    fn json(self) -> Json {
        list(
            self.0
                .into_iter()
                .map(|(by, dir, missing)| {
                    object(vec![
                        ("by", by.0),
                        ("dir", dir.json()),
                        ("missing", missing.json()),
                    ])
                })
                .collect(),
        )
    }
}

/// What puts rows together, and what a row does that lacks a key.
pub enum Keys<T> {
    /// Nothing: every row is with every other.
    None,
    /// These.
    By(Vec<T>, Choice<MissingKey>, Option<Choice<ListKey>>),
}

impl<T> Keys<T> {
    /// These keys, a list being one value.
    pub fn by(of: Vec<T>, missing: impl Chosen<MissingKey>) -> Self {
        if of.is_empty() {
            Self::None
        } else {
            Self::By(of, missing.choice(), None)
        }
    }

    fn put(self, key: &str, node: Plan, json: impl Fn(Vec<T>) -> Json) -> Plan {
        match self {
            Self::None => node.with(key, json(Vec::new())),
            Self::By(of, missing, list) => {
                let node = node.with(key, json(of)).with("missing_key", missing);
                match list {
                    Some(list) => node.with("list_key", list),
                    None => node,
                }
            }
        }
    }
}

/// Which rows of a partition an aggregate of a `window` reads.
pub enum Frame {
    /// All of them.
    All,
    /// From a distance to another; `None` has no limit.
    Rows(Option<i64>, Option<i64>),
}
impl Value for Frame {
    fn json(self) -> Json {
        let edge = |of: Option<i64>| of.map_or_else(|| made(Is::Null), int);
        match self {
            Self::All => text("all"),
            Self::Rows(from, to) => object(vec![("rows", list(vec![edge(from), edge(to)]))]),
        }
    }
}

/// The window a source reads, where the query sets it.
pub enum Reach {
    /// Everything that has arrived.
    All,
    /// From a time, included, to one, excluded.
    Between(Term, Term),
}

/// What a `fill` adds.
pub struct Fill {
    /// The columns whose combinations are filled.
    pub keys: Vec<String>,
    /// The column of the points.
    pub axis: String,
    /// The first point.
    pub from: Term,
    /// The point it ends before.
    pub to: Term,
    /// How far apart the points are, as a bare value.
    pub step: Json,
    /// The columns it sets.
    pub set: Vec<(String, Term)>,
    /// Whether no input still has the points, with no keys.
    pub on_empty: OnEmpty,
}

/// What a `sequence` takes beside its steps.
pub struct Sequence {
    /// The order rows are read in; its first key is a time.
    pub order: Order,
    /// What tied rows do.
    pub ties: Choice<StepTies>,
    /// The longest from the first row to the last, and what one as long does.
    pub within: Option<(Limit<Duration>, Choice<Edge>)>,
    /// Which occurrences are output.
    pub pick: Choice<PickKind>,
    /// What a missing key does, where a step has one.
    pub missing_key: Option<Choice<MissingKey>>,
}

fn plans(of: Vec<Plan>) -> Json {
    list(of.into_iter().map(Value::json).collect())
}

/// A node of a plan with its members.
#[verus_spec(r =>
    ensures
        r.formal() == node_json(name@, written(of@)),
)]
fn node<'n>(name: &str, of: Vec<(&'n str, Json)>) -> Plan {
    let mut members: Vec<(&'n str, Json)> = vec![("node", text(name))];
    proof! { assert(written(members@) =~= seq![("node"@, formal::Json::Str(name@))]); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            written(members@) == seq![("node"@, formal::Json::Str(name@))] + written(of@).take(
                iter.index() as int,
            ),
    ))]
    for one in of {
        proof_decl! { let ghost before = written(members@); }
        proof! {
            let i = iter.index() as int;
            assert(written(of@).take(i + 1) =~= written(of@).take(i).push(written(of@)[i]));
        }
        members.push(one);
        proof! { assert(written(members@) =~= before.push((one.0@, json(one.1)))); }
    }
    proof! { assert(written(of@).take(of@.len() as int) =~= written(of@)); }
    Plan(object(members))
}

#[verus_verify]
impl Plan {
    /// A plan that is a module's already.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == json(of),
    )]
    pub const fn from_json(of: Json) -> Self {
        Self(of)
    }

    /// The events of a source, or of several.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (
                p matches means::Plan::Source { names: of, clock, window }
                    && of == names@.map_values(|n: String| n@)
                    && clock == means::Choice::Set(Clock::Time) && window is Run),
    )]
    pub fn source(names: &[String]) -> Self {
        let name = if names.len() == 1 {
            text(&names[0])
        } else {
            let mut all: Vec<Json> = Vec::with_capacity(names.len());
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == names@.map_values(|n: String| &n),
                    all@.len() == iter.index(),
                    forall|i: int| 0 <= i < all@.len() ==> json(#[trigger] all@[i])
                        == formal::Json::Str(names@[i]@),
            ))]
            for one in names {
                all.push(text(one));
            }
            proof! { assert(listed(all@)->List_0 =~= each(names@)->List_0); }
            list(all)
        };
        proof_decl! { let ghost of = json(name); }
        let members = vec![("name", name)];
        proof! { assert(written(members@) =~= seq![("name"@, of)]); }
        let r = node("source", members);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (
                p matches means::Plan::Source { names: of, clock, window }
                    && of == names@.map_values(|n: String| n@)
                    && clock == means::Choice::Set(Clock::Time) && window is Run) by {
                lemma_source(names@, of, p);
            }
        }
        r
    }

    /// The rows whose predicate is true.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (
                p matches means::Plan::Filter { input, condition }
                    && says_plan(self.formal(), *input) && says(meets.formal(), condition)),
    )]
    pub fn filter(self, meets: Predicate) -> Self {
        let members = vec![("input", self.0), ("where", meets.0)];
        proof! {
            assert(written(members@) =~= seq![("input"@, self.formal()), ("where"@, meets.formal())]);
        }
        let r = node("filter", members);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (
                p matches means::Plan::Filter { input, condition }
                    && says_plan(self.formal(), *input) && says(meets.formal(), condition)) by {
                lemma_filter(self.formal(), meets.formal(), p);
            }
        }
        r
    }
}

impl Plan {
    /// A source reads by another clock.
    #[must_use]
    pub fn clock(self, clock: impl Chosen<Clock>) -> Self {
        self.with("clock", clock.choice())
    }

    /// A source reads another window than the run's.
    #[must_use]
    pub fn window_of(self, reach: Reach) -> Self {
        match reach {
            Reach::All => self.with("window", "all"),
            Reach::Between(from, to) => {
                self.with("window", object(vec![("from", from.0), ("to", to.0)]))
            }
        }
    }

    /// A table of the environment.
    #[must_use]
    pub fn reference(name: &str, columns: Vec<String>) -> Self {
        node(
            "reference",
            vec![("name", text(name)), ("columns", names(columns))],
        )
    }

    /// The alerts a rule raised.
    #[must_use]
    pub fn alerts(rule: &str) -> Self {
        node("alerts", vec![("rule", text(rule))])
    }

    /// The rows the query writes.
    #[must_use]
    pub fn values(columns: Vec<String>, rows: Vec<Vec<Term>>) -> Self {
        node(
            "values",
            vec![
                ("columns", names(columns)),
                ("rows", list(rows.into_iter().map(terms).collect())),
            ],
        )
    }

    /// A plan by its name.
    #[must_use]
    pub fn named(plan: &str) -> Self {
        node("ref", vec![("plan", text(plan))])
    }

    /// Each row with new columns beside its own.
    #[must_use]
    pub fn map(self, set: Vec<(String, Term)>) -> Self {
        node("map", vec![("input", self.0), ("set", pairs(set))])
    }

    /// Each row with new columns and only these of its own.
    #[must_use]
    pub fn project(self, set: Vec<(String, Term)>, keep: Vec<String>) -> Self {
        self.map(set).with("keep", names(keep))
    }

    /// Each row without some of its columns.
    #[must_use]
    pub fn without(self, drop: Vec<String>) -> Self {
        self.map(Vec::new()).with("drop", names(drop))
    }

    /// A row for each element of its list columns, given as column and new name.
    #[must_use]
    pub fn expand(
        self,
        columns: Vec<(String, String)>,
        missing: impl Chosen<DropKeep>,
        empty: impl Chosen<DropKeep>,
        maps: Maps,
    ) -> Self {
        let columns = columns
            .iter()
            .map(|(of, name)| list(vec![text(of), text(name)]))
            .collect();
        node(
            "expand",
            vec![
                ("input", self.0),
                ("columns", list(columns)),
                ("missing", missing.choice().json()),
                ("empty", empty.choice().json()),
                ("maps", maps.json()),
            ],
        )
    }

    /// A row for each window that holds its time.
    #[must_use]
    pub fn hop(
        self,
        time: Term,
        size: Limit<Duration>,
        step: Limit<Duration>,
        start: &str,
        end: &str,
    ) -> Self {
        node(
            "hop",
            vec![
                ("input", self.0),
                ("time", time.0),
                ("size", size.json()),
                ("step", step.json()),
                ("as", list(vec![text(start), text(end)])),
            ],
        )
    }

    /// Every row of every table.
    #[must_use]
    pub fn union(of: Vec<Self>) -> Self {
        node("union", vec![("inputs", plans(of))])
    }

    /// A row for each combination of keys. `on_empty` says whether no rows
    /// still give one when there are no keys.
    #[must_use]
    pub fn group(
        self,
        keys: Keys<(String, Term)>,
        aggs: Vec<Aggregate>,
        on_empty: impl Chosen<OnEmpty>,
    ) -> Self {
        let on_empty = matches!(keys, Keys::None).then(|| on_empty.choice());
        let of = keys.put("keys", node("group", vec![("input", self.0)]), pairs);
        let of = of.with("aggs", list(aggs.into_iter().map(Value::json).collect()));
        match on_empty {
            Some(on_empty) => of.with("on_empty", on_empty),
            None => of,
        }
    }

    /// A `group` with a limit on its groups, and what those past it do.
    #[must_use]
    pub fn at_most(self, groups: Limit<u32>, past: impl Chosen<PastGroups>) -> Self {
        self.with("max_groups", groups).with("past", past.choice())
    }

    /// Each row with aggregates over its frame.
    #[must_use]
    pub fn window(
        self,
        partition: Keys<Term>,
        order: impl Chosen<Order>,
        frame: Frame,
        aggs: Vec<Aggregate>,
    ) -> Self {
        partition
            .put("partition", node("window", vec![("input", self.0)]), terms)
            .with("order", order.choice())
            .with("frame", frame)
            .with("aggs", list(aggs.into_iter().map(Value::json).collect()))
    }

    /// Rows that update a state, those output for which `emit` is true.
    #[must_use]
    pub fn scan(
        self,
        partition: Keys<Term>,
        order: impl Chosen<Order>,
        state: Vec<(String, Term)>,
        steps: Vec<(Predicate, Vec<(String, Term)>)>,
        emit: Predicate,
    ) -> Self {
        let steps = steps
            .into_iter()
            .map(|(when, set)| object(vec![("when", when.0), ("set", pairs(set))]))
            .collect();
        partition
            .put("partition", node("scan", vec![("input", self.0)]), terms)
            .with("order", order.choice())
            .with("state", pairs(state))
            .with("steps", list(steps))
            .with("emit", emit)
    }

    /// The rows, and one for every point that has none.
    #[must_use]
    pub fn fill(self, of: Fill) -> Self {
        let alone = of.keys.is_empty();
        let plan = node(
            "fill",
            vec![
                ("input", self.0),
                ("keys", names(of.keys)),
                ("axis", text(&of.axis)),
                ("from", of.from.0),
                ("to", of.to.0),
                ("step", of.step),
                ("set", pairs(of.set)),
            ],
        );
        if alone {
            plan.with("on_empty", of.on_empty)
        } else {
            plan
        }
    }

    /// The first rows of each group, in an order. With none the engine picks.
    #[must_use]
    pub fn keep(self, n: Limit<u32>, per: Keys<Term>, order: impl Chosen<Order>) -> Self {
        per.put(
            "per",
            node("keep", vec![("input", self.0), ("n", n.json())]),
            terms,
        )
        .with("order", order.choice())
    }

    /// What a `keep` does with the rows past its number.
    #[must_use]
    pub fn past(self, what: impl Chosen<PastKeep>) -> Self {
        self.with("past", what.choice())
    }

    /// A `keep` lets every row stay that is tied with the last.
    #[must_use]
    pub fn ties(self, what: KeepTies) -> Self {
        self.with("ties", what)
    }

    /// Pairs of rows with equal keys.
    #[must_use]
    pub fn join(kind: JoinKind, left: Self, right: Self, on: Keys<(Term, Term)>) -> Self {
        on.put(
            "on",
            node(
                "join",
                vec![("kind", kind.json()), ("left", left.0), ("right", right.0)],
            ),
            |of| {
                list(
                    of.into_iter()
                        .map(|(left, right)| list(vec![left.0, right.0]))
                        .collect(),
                )
            },
        )
    }

    /// New names for columns of a join's right side.
    #[must_use]
    pub fn renamed(self, names: Vec<(String, String)>) -> Self {
        self.with(
            "names",
            object(
                names
                    .iter()
                    .map(|(old, new)| (old.as_str(), text(new)))
                    .collect(),
            ),
        )
    }

    /// Whose value stays when a column is on both sides of a join.
    #[must_use]
    pub fn clash(self, whose: impl Chosen<Clash>) -> Self {
        self.with("clash", whose.choice())
    }

    /// A row for each time the steps happen in their order.
    #[must_use]
    pub fn sequence(steps: Vec<Step>, of: Sequence) -> Self {
        let plan = node(
            "sequence",
            vec![
                ("steps", list(steps.into_iter().map(Value::json).collect())),
                ("order", of.order.json()),
                ("ties", of.ties.json()),
                ("pick", of.pick.json()),
            ],
        );
        let plan = match of.within {
            Some((within, edge)) => plan.with("within", within).with("edge", edge),
            None => plan.with("within", made(Is::Null)),
        };
        match of.missing_key {
            Some(missing) => plan.with("missing_key", missing),
            None => plan,
        }
    }

    /// The inner plan's rows for each row; with `left`, a row without any stays.
    #[must_use]
    pub fn apply(self, params: Vec<(String, Term)>, plan: Self, left: bool) -> Self {
        node(
            "apply",
            vec![
                ("input", self.0),
                ("params", pairs(params)),
                ("plan", plan.0),
                ("kind", text(if left { "left" } else { "inner" })),
            ],
        )
    }

    /// The most rows an `apply` runs for, and what the others do.
    #[must_use]
    pub fn runs(self, max: Limit<u32>, past: impl Chosen<PastApply>) -> Self {
        self.with("max", max).with("past", past.choice())
    }

    /// A stage nobody can compute, over its inputs.
    #[must_use]
    pub fn boxed(of: Boxed, inputs: Vec<Self>, rows: BoxRows) -> Self {
        let mut members = of.members();
        // `explain` prints them in this order: the box, and then what is in it.
        members.insert(0, ("node", text("box")));
        members.insert(2, ("inputs", plans(inputs)));
        Self(object(members)).with("rows", rows)
    }

    /// The columns a box adds or changes.
    #[must_use]
    pub fn sets(self, columns: Vec<String>) -> Self {
        self.with("sets", names(columns))
    }

    /// The rows, which are also sent elsewhere.
    #[must_use]
    pub fn write(self, target: &str) -> Self {
        node("write", vec![("input", self.0), ("target", text(target))])
    }

    /// The query does not write this filter: who does.
    #[must_use]
    pub fn from(self, who: From) -> Self {
        self.with("from", who)
    }
}

/// Which aggregate, with what the specification requires it to say.
pub enum Agg {
    /// How many rows.
    Rows,
    /// How many values.
    Count(Term),
    /// How many different values.
    Distinct(Term),
    /// The sum.
    Sum(Term),
    /// The mean.
    Avg(Term),
    /// The least.
    Min(Term),
    /// The greatest.
    Max(Term),
    /// The standard deviation, and what one value gives.
    Stdev(Term, Over, OfOne),
    /// The variance.
    Variance(Term, Over, OfOne),
    /// The value that so many percent are at most.
    Percentile(Term, Json, Choice<Method>),
    /// The value of the first row in an order.
    First(Term, Choice<Order>),
    /// Of the last.
    Last(Term, Choice<Order>),
    /// A value the engine picks.
    Any(Term),
    /// The values.
    List(Term),
    /// The values without repeats.
    Set(Term),
    /// A row's place in its partition.
    RowNumber,
    /// Its rank.
    Rank,
    /// The value so many rows before.
    Lag(Term, u32),
    /// So many after.
    Lead(Term, u32),
}

impl Aggregate {
    /// An aggregate and the column it gives.
    #[must_use]
    pub fn new(name: &str, agg: Agg) -> Self {
        let (word, of, more): (&str, Option<Term>, Vec<(&str, Json)>) = match agg {
            Agg::Rows => ("count", None, vec![]),
            Agg::Count(of) => ("count", Some(of), vec![]),
            Agg::Distinct(of) => ("distinct", Some(of), vec![]),
            Agg::Sum(of) => ("sum", Some(of), vec![]),
            Agg::Avg(of) => ("avg", Some(of), vec![]),
            Agg::Min(of) => ("min", Some(of), vec![]),
            Agg::Max(of) => ("max", Some(of), vec![]),
            Agg::Stdev(of, over, one) => (
                "stdev",
                Some(of),
                vec![("over", over.json()), ("one", one.json())],
            ),
            Agg::Variance(of, over, one) => (
                "variance",
                Some(of),
                vec![("over", over.json()), ("one", one.json())],
            ),
            Agg::Percentile(of, p, method) => (
                "percentile",
                Some(of),
                vec![("p", p), ("method", method.json())],
            ),
            Agg::First(of, order) => ("first", Some(of), vec![("order", order.json())]),
            Agg::Last(of, order) => ("last", Some(of), vec![("order", order.json())]),
            Agg::Any(of) => ("any", Some(of), vec![]),
            Agg::List(of) => ("list", Some(of), vec![]),
            Agg::Set(of) => ("set", Some(of), vec![]),
            Agg::RowNumber => ("row_number", None, vec![]),
            Agg::Rank => ("rank", None, vec![]),
            Agg::Lag(of, n) => ("lag", Some(of), vec![("offset", n.json())]),
            Agg::Lead(of, n) => ("lead", Some(of), vec![("offset", n.json())]),
        };
        let mut members = vec![("name", text(name)), ("agg", text(word))];
        members.extend(of.map(|t| ("of", t.0)));
        members.extend(more);
        Self(object(members))
    }

    /// It reads only the rows that meet a predicate.
    #[must_use]
    pub fn only(self, meets: Predicate) -> Self {
        self.with("where", meets)
    }

    /// What its vendor says of an estimate: a key of the specification's and its
    /// value, or nothing at all.
    #[must_use]
    pub fn estimate(self, says: Option<(&str, Json)>) -> Self {
        self.with("estimate", object(says.into_iter().collect()))
    }
}

impl Step {
    /// A step: its name, its rows and their key.
    #[must_use]
    pub fn new(name: &str, input: Plan, by: Vec<Term>) -> Self {
        Self(object(vec![
            ("name", text(name)),
            ("input", input.0),
            ("by", terms(by)),
        ]))
    }

    /// What its row must meet.
    #[must_use]
    pub fn only(self, meets: Predicate) -> Self {
        self.with("where", meets)
    }

    /// No such row may be there.
    #[must_use]
    pub fn forbidden(self) -> Self {
        self.with("forbid", true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_part_keeps_the_first_place_it_is_given() {
        let inner = ByteSpan::new(3, 5);
        let term = Term::field("a", None)
            .at(inner, &[])
            .at(ByteSpan::new(0, 9), &[]);
        let at = under(term.draft(), "at").map(|j| &j.kind);
        assert!(
            matches!(at, Some(Is::List(of)) if matches!(of[0].kind, Is::Int(3)) && matches!(of[1].kind, Is::Int(5)))
        );
    }

    #[test]
    fn a_duration_is_written_in_its_units() {
        assert_eq!(Duration::seconds(5400).text(), "1h30m");
    }
}
