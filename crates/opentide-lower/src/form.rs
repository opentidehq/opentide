//! The JSON form of a module, made in Rust: a type for each kind of part, whose
//! constructors ask for every key the specification requires, so a lowering that
//! forgets one does not compile.
//!
//! What is made here is a draft. It is a module only once `crate::seal` has
//! checked it.
//!
//! What is proved: if the definition reads the JSON of a constructor at all, it
//! reads what the constructor's name says, in the words of [`crate::made`]: a test
//! compares what it was given, a filter keeps what its predicate says. Not proved:
//! `Choice`'s `From`.
//! `opentide_mir::check`, which is proved, refuses what is not well formed.

use std::marker::PhantomData;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Kind as Is, Value as Known, as_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key, member};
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
use crate::made::nodes::{
    adds, aggregate_json, by_name, each_equal, each_row, each_two, each_update, edge, equal,
    is_node, lemma_adds_none, lemma_adds_one, lemma_adds_two, order_key, two, update,
};
#[cfg(verus_keep_ghost)]
use crate::made::*;

use crate::words::{
    As, BoxRows, Case, Clash, Clock, Depends, Dialect, Dir, DropKeep, Edge, Elements, JoinKind,
    KeepTies, ListKey, Maps, Method, MissingKey, OfOne, OnEmpty, OnFailure, Over, PastApply,
    PastGroups, PastKeep, PickKind, Place, Quantor, Repeats, Span, StepTies, Truth, Wildcards,
    WordPart,
};

verus! {

broadcast use crate::made::nodes::lemma_adds_one;

/// Something a key can hold.
// The whole trait is in the macro, and so is each `impl` of it: Verus then knows `formal` as a
// method that every one of them has to define.
pub trait Value: Sized {
    /// What it is in the formal definition.
    spec fn formal(self) -> formal::Json;

    /// Its JSON.
    fn json(self) -> (r: Json)
        ensures
            json(r) == self.formal(),
    ;
}

} // verus!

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
        r.kind == Is::Int(of),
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
        r.kind matches Is::Object(all) && all@.len() == of@.len() && forall|i: int|
            0 <= i < all@.len() ==> (#[trigger] all@[i]).0@ == of@[i].0@ && all@[i].1 == of@[i].1,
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
        r.kind is Int == of.kind is Int,
        forall|key: Seq<char>| is_int(#[trigger] last_under(r, key)) == is_int(last_under(*of, key)),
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
                        && json(all@[k].1) == json(members@[k].1)
                        && all@[k].1.kind is Int == members@[k].1.kind is Int,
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
        if let (Is::Object(ours), Is::Object(theirs)) = (&r.kind, &of.kind) {
            lemma_last_copied(theirs@, ours@);
        }
    }
    r
}

verus! {

/// Whether a member is there and is a whole number.
pub open spec fn is_int(of: Option<Json>) -> bool {
    of matches Some(v) && v.kind is Int
}

/// Members that are copied are whole numbers under the same keys.
proof fn lemma_last_copied(of: Seq<(String, Json)>, r: Seq<(String, Json)>)
    requires
        r.len() == of.len(),
        forall|k: int|
            0 <= k < r.len() ==> (#[trigger] r[k]).0@ == of[k].0@ && r[k].1.kind is Int
                == of[k].1.kind is Int,
    ensures
        forall|key: Seq<char>| is_int(#[trigger] last_in(r, key)) == is_int(last_in(of, key)),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_last_copied(of.drop_last(), r.drop_last());
        assert(r.last().0@ == of.last().0@);
        assert forall|key: Seq<char>|
            is_int(#[trigger] last_in(r, key)) == is_int(last_in(of, key)) by {
            assert(is_int(last_in(r.drop_last(), key)) == is_int(last_in(of.drop_last(), key)));
        }
    }
}

/// The last of some members that has a key.
pub open spec fn last_in(of: Seq<(String, Json)>, key: Seq<char>) -> Option<Json>
    decreases of.len(),
{
    if of.len() == 0 {
        None
    } else if of.last().0@ == key {
        Some(of.last().1)
    } else {
        last_in(of.drop_last(), key)
    }
}

/// The member under a key of an object.
pub open spec fn last_under(of: Json, key: Seq<char>) -> Option<Json> {
    match of.kind {
        Is::Object(members) => last_in(members@, key),
        _ => None,
    }
}

/// A key that is written over leaves what is under the others.
proof fn lemma_last_kept(of: Seq<(String, Json)>, r: Seq<(String, Json)>, key: Seq<char>, i: int)
    requires
        0 <= i < r.len(),
        r[i].0@ == key,
        r.len() == of.len() && of[i].0@ == key || r.len() == of.len() + 1 && i == of.len(),
        forall|n: int| 0 <= n < r.len() && n != i ==> #[trigger] r[n] == of[n],
    ensures
        forall|k: Seq<char>| k != key ==> #[trigger] last_in(r, k) == last_in(of, k),
    decreases r.len(),
{
    if r.len() == of.len() + 1 {
        assert(r.drop_last() =~= of);
    } else if i == r.len() - 1 {
        assert(r.drop_last() =~= of.drop_last());
    } else {
        let (had, now) = (of.drop_last(), r.drop_last());
        lemma_last_kept(had, now, key, i);
        assert(r.last() == of.last());
        assert forall|k: Seq<char>| k != key implies #[trigger] last_in(r, k) == last_in(of, k) by {
            assert(last_in(now, k) == last_in(had, k));
        }
    }
}

/// Members without the key after one leave the last with it where it is.
proof fn lemma_last_in(of: Seq<(String, Json)>, key: Seq<char>, n: int)
    requires
        0 <= n <= of.len(),
        forall|k: int| n <= k < of.len() ==> (#[trigger] of[k]).0@ != key,
    ensures
        last_in(of, key) == last_in(of.take(n), key),
    decreases of.len(),
{
    if n == of.len() {
        assert(of.take(n) =~= of);
    } else {
        lemma_last_in(of.drop_last(), key, n);
        assert(of.drop_last().take(n) =~= of.take(n));
    }
}

} // verus!

/// What is under a key of an object: the last there, as the definition has it.
#[must_use]
#[verus_spec(r =>
    ensures
        r matches Some(v) ==> get(json(*of), key@) == Some(json(*v)) && last_under(*of, key@)
            == Some(*v),
        r is None ==> get(json(*of), key@) is None && last_under(*of, key@) is None,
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
            proof! {
                lemma_under(json(*of)->Object_0, key@, i as int);
                lemma_last_in(members@, key@, i as int + 1);
                assert(members@.take(i as int + 1).last() == members@[i as int]);
            }
            return Some(&members[i].1);
        }
    }
    proof! {
        lemma_under(json(*of)->Object_0, key@, -1);
        lemma_last_in(members@, key@, 0);
    }
    None
}

/// Writes a key of an object, over what is there under it.
#[verus_spec(
    ensures
        put_in(json(*old(of)), key@, json(value), json(*final(of))),
        forall|k: Seq<char>| k != key@ ==> #[trigger] last_under(*final(of), k) == last_under(*old(of), k),
)]
pub(crate) fn put(of: &mut Json, key: &str, value: Json) {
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
            proof! { lemma_put(before, members@, key@, i - 1); lemma_last_kept(before, members@, key@, i - 1); }
        } else {
            members.push((key.to_owned(), value));
            proof! { lemma_put(before, members@, key@, before.len() as int); lemma_last_kept(before, members@, key@, before.len() as int); }
        }
    }
    proof! { lemma_json(*of); }
}

verus! {

impl Value for Json {
    open spec fn formal(self) -> formal::Json {
        json(self)
    }

    fn json(self) -> Json {
        self
    }
}

impl Value for bool {
    open spec fn formal(self) -> formal::Json {
        formal::Json::Bool(self)
    }

    fn json(self) -> Json {
        boolean(self)
    }
}

impl Value for String {
    open spec fn formal(self) -> formal::Json {
        formal::Json::Str(self@)
    }

    fn json(self) -> Json {
        text(&self)
    }
}

impl Value for &str {
    open spec fn formal(self) -> formal::Json {
        formal::Json::Str(self@)
    }

    fn json(self) -> Json {
        text(self)
    }
}

/// A count.
impl Value for u32 {
    open spec fn formal(self) -> formal::Json {
        formal::Json::Int(self as int)
    }

    fn json(self) -> Json {
        #[expect(clippy::cast_lossless, reason = "a proof reads a cast")]
        int(self as i64)
    }
}

} // verus!

/// A length of time, in nanoseconds.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Duration(pub i64);

#[verus_verify]
impl Duration {
    /// So many seconds; as many as fit where that is too many.
    #[must_use]
    #[verus_spec(r =>
        ensures
            i64::MIN <= of * 1_000_000_000 <= i64::MAX ==> r.0 == of * 1_000_000_000,
            of * 1_000_000_000 > i64::MAX ==> r.0 == i64::MAX,
            of * 1_000_000_000 < i64::MIN ==> r.0 == i64::MIN,
    )]
    pub const fn seconds(of: i64) -> Self {
        match of.checked_mul(1_000_000_000) {
            Some(n) => Self(n),
            None if of < 0 => Self(i64::MIN),
            None => Self(i64::MAX),
        }
    }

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

verus! {

impl Value for Duration {
    open spec fn formal(self) -> formal::Json {
        formal::Json::Str(duration_text(self.0 as int))
    }

    fn json(self) -> Json {
        text(&self.text())
    }
}

} // verus!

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

verus! {

impl Value for From {
    open spec fn formal(self) -> formal::Json {
        formal::Json::Str(
            match self {
                Self::Rule => "rule"@,
                Self::Default => "default"@,
                Self::Engine => "engine"@,
            },
        )
    }

    fn json(self) -> Json {
        text(
            match self {
                Self::Rule => "rule",
                Self::Default => "default",
                Self::Engine => "engine",
            },
        )
    }
}

} // verus!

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

/// The same, of any parts.
#[verus_spec(r =>
    ensures
        json(r) == open_json(*why, each(of@)),
)]
fn open_all<T: Value>(why: &Unknown, of: Vec<T>) -> Json {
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
    open(why, Some(out))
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

    /// One of these, two or more. How it is read is `crate::made::several`.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == open_json(*why, each(of@)),
    )]
    pub fn one_of(why: &Unknown, of: Vec<T>) -> Self {
        Self {
            json: open_all(why, of),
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
    // A contract of `from` is the trait's to give, so what is proved writes
    // `Choice::of`, which this is.
    fn from(value: T) -> Self {
        Self::of(value)
    }
}

verus! {

impl<T> Value for Choice<T> {
    closed spec fn formal(self) -> formal::Json {
        json(self.json)
    }

    fn json(self) -> Json {
        self.json
    }
}

/// What an option is given as: its value, or a [`Choice`].
pub trait Chosen<T>: Sized {
    /// What it is in the formal definition.
    spec fn chosen(self) -> formal::Json;

    /// It as a choice.
    fn choice(self) -> (r: Choice<T>)
        ensures
            r.formal() == self.chosen(),
    ;
}

impl<T: Value> Chosen<T> for T {
    open spec fn chosen(self) -> formal::Json {
        self.formal()
    }

    fn choice(self) -> Choice<T> {
        Choice::of(self)
    }
}

impl<T> Chosen<T> for Choice<T> {
    open spec fn chosen(self) -> formal::Json {
        self.formal()
    }

    fn choice(self) -> Self {
        self
    }
}

} // verus!

/// A count or a length of time a node takes, with who set it.
#[verus_verify]
pub struct Limit<T> {
    json: Json,
    of: PhantomData<T>,
}

#[verus_verify]
impl<T: Value> Limit<T> {
    /// One of two, which the product decides.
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

verus! {

impl<T> Value for Limit<T> {
    closed spec fn formal(self) -> formal::Json {
        json(self.json)
    }

    fn json(self) -> Json {
        self.json
    }
}

} // verus!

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

            verus! {
            impl Value for $name {
                closed spec fn formal(self) -> formal::Json {
                    json(self.0)
                }

                fn json(self) -> Json { self.0 }
            }
            }

            verus! {
            impl $name {
                /// What is written under `const`.
                pub closed spec fn const_member(self) -> Option<Json> {
                    last_under(self.0, "const"@)
                }
            }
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

                /// The part itself.
                #[must_use]
                #[verus_spec(r =>
                    ensures
                        json(r) == self.formal(),
                )]
                pub fn into_draft(self) -> Json { self.0 }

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
                        r.const_member() == self.const_member(),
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
        last_under(*final(of), "const"@) == last_under(*old(of), "const"@),
)]
fn dress(of: &mut Json, key: &str, value: Json) {
    proof_decl! { let ghost before = *of; }
    if under(of, key).is_none() {
        put(of, key, value);
        proof! {
            letters!["const" "at" "via" "written"];
            assert("at"@.len() == 2 && "via"@.len() == 3 && "written"@.len() == 7);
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
    /// The same value once more.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.says() == self.says(),
            self is Int ==> r is Int,
    )]
    pub(crate) fn again(&self) -> Self {
        match self {
            Self::Missing => Self::Missing,
            Self::Bool(b) => Self::Bool(*b),
            Self::Int(n) => Self::Int(*n),
            Self::Real(x) => Self::Real(*x),
            Self::Text(s) => Self::Text(s.clone()),
            Self::Time(at) => Self::Time(*at),
            Self::Duration(d) => Self::Duration(*d),
            Self::Ip(a) => Self::Ip(a.clone()),
            Self::Json(j) => Self::Json(copy(j)),
        }
    }

    #[verus_spec(r =>
        ensures
            json(r.0) == self.says().0,
            r.1 matches Some(kind) ==> self.says().1 == Some(kind@),
            r.1 is None ==> self.says().1 is None,
            self is Int ==> r.0.kind is Int,
    )]
    pub(crate) fn json(self) -> (Json, Option<&'static str>) {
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
    /// A column of the row as the row has it: a list of one is a list.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            get(r.formal(), "const"@) is None,
            get(r.formal(), "bool"@) is None,
            get(r.formal(), "field"@) is None,
            get(r.formal(), "held"@) == Some(formal::Json::Str(name@)),
            get(r.formal(), "row"@) is None,
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Held(
                name@,
                match side {
                    Some(side) => Some(side@),
                    None => None,
                },
            ),
            side is None ==> r.formal() == formal::Json::Object(
                seq![("held"@, formal::Json::Str(name@))],
            ),
    )]
    pub fn held(name: &str, side: Side<'_>) -> Self {
        let mut of = vec![("held", text(name))];
        if let Some(side) = side {
            of.push(("of", text(side)));
        }
        let r = object(of);
        proof! {
            lemma_plainly(json(r));
            letters!["held" "field" "const" "of" "bool" "row"];
            let column = ("held"@, formal::Json::Str(name@));
            let all = match side {
                Some(side) => seq![column, ("of"@, formal::Json::Str(side@))],
                None => seq![column],
            };
            assert(json(r)->Object_0 =~= all);
            lemma_there(all, 0);
            lemma_under(all, "field"@, -1);
            lemma_under(all, "const"@, -1);
            lemma_under(all, "bool"@, -1);
            lemma_under(all, "row"@, -1);
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x
                == means::Term::Held(
                name@,
                match side {
                    Some(side) => Some(side@),
                    None => None,
                },
            ) by {
                match side {
                    Some(side) => lemma_held_of(name@, side@, x),
                    None => lemma_held(name@, x),
                }
            }
        }
        Self(r)
    }

    /// A column of the row.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            get(r.formal(), "const"@) is None,
            get(r.formal(), "bool"@) is None,
            get(r.formal(), "field"@) == Some(formal::Json::Str(name@)),
            get(r.formal(), "row"@) is None,
            side is None ==> r.formal() == formal::Json::Object(seq![("field"@, formal::Json::Str(name@))]),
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
            letters!["field" "const" "of" "bool" "row"];
            let column = ("field"@, formal::Json::Str(name@));
            match side {
                Some(side) => {
                    let all = seq![column, ("of"@, formal::Json::Str(side@))];
                    assert(json(r)->Object_0 =~= all);
                    lemma_there(all, 0);
                    lemma_under(all, "const"@, -1);
                    lemma_under(all, "bool"@, -1);
                    lemma_under(all, "row"@, -1);
                },
                None => {
                    assert(json(r)->Object_0 =~= seq![column]);
                    lemma_there(seq![column], 0);
                    lemma_under(seq![column], "const"@, -1);
                    lemma_under(seq![column], "bool"@, -1);
                    lemma_under(seq![column], "row"@, -1);
                },
            }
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
            get(r.formal(), "const"@) == Some(of.says().0),
            get(r.formal(), "field"@) is None,
            get(r.formal(), "bool"@) is None,
            get(r.formal(), "row"@) is None,
            get(r.formal(), "type"@) == match of.says().1 {
                Some(kind) => Some(formal::Json::Str(kind)),
                None => None,
            },
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Const(v) && constant_says(of.says(), v)),
            of is Int ==> (r.const_member() matches Some(v) && v.kind is Int),
    )]
    pub fn constant(of: Constant) -> Self {
        proof_decl! { let ghost says = of.says(); }
        let (value, kind) = of.json();
        proof_decl! { let ghost held = value; }
        let mut members = vec![("const", value)];
        if let Some(kind) = kind {
            members.push(("type", text(kind)));
        }
        let r = object(members);
        proof_decl! { let ghost shape = r.kind; }
        proof! {
            lemma_plainly(json(r));
            letters!["const" "type" "field" "bool" "row"];
            match says.1 {
                Some(kind) => {
                    let all = seq![("const"@, says.0), ("type"@, formal::Json::Str(kind))];
                    assert(json(r)->Object_0 =~= all);
                    lemma_there(all, 0);
                    lemma_under(all, "field"@, -1);
                    lemma_under(all, "bool"@, -1);
                    lemma_under(all, "row"@, -1);
                    lemma_there(all, 1);
                },
                None => {
                    let all = seq![("const"@, says.0)];
                    assert(json(r)->Object_0 =~= all);
                    lemma_there(all, 0);
                    lemma_under(all, "row"@, -1);
                    lemma_under(all, "type"@, -1);
                    lemma_under(all, "field"@, -1);
                    lemma_under(all, "bool"@, -1);
                    if let Is::Object(members) = shape {
                        assert(members@.last() == members@[0] && members@[0].1 == held);
                        assert(last_under(r, "const"@) == Some(held));
                    }
                },
            }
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

    /// A core function with options: what is made says what its JSON is, and a
    /// lemma of who calls it how that is read.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == formal::Json::Object(seq![
                ("call"@, formal::Json::Str(function@)),
                ("args"@, each(args@)),
            ] + written(options@)),
    )]
    pub fn call_with(function: &str, args: Vec<Self>, options: Vec<(&str, Json)>) -> Self {
        let mut of = vec![("call", text(function)), ("args", terms(args))];
        proof_decl! { let ghost (first, more) = (of@, options@); }
        let mut options = options;
        of.append(&mut options);
        let r = object(of);
        proof! {
            assert(written(first + more) =~= written(first) + written(more));
            assert(json(r)->Object_0 =~= seq![
                ("call"@, formal::Json::Str(function@)),
                ("args"@, each(args@)),
            ] + written(more));
        }
        Self(r)
    }

    /// The first term whose predicate is true.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            get(r.formal(), "const"@) is None,
            get(r.formal(), "field"@) is None,
            get(r.formal(), "bool"@) is None,
            get(r.formal(), "row"@) is None,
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
            letters!["choose" "else" "const" "field" "bool" "row"];
            if otherwise is Some {
                let all = seq![
                    ("choose"@, each_case(cases@)),
                    ("else"@, otherwise->Some_0.formal()),
                ];
                assert(json(r)->Object_0 =~= all);
                lemma_under(all, "const"@, -1);
                lemma_under(all, "field"@, -1);
                lemma_under(all, "bool"@, -1);
                lemma_under(all, "row"@, -1);
            } else {
                let all = seq![("choose"@, each_case(cases@))];
                assert(json(r)->Object_0 =~= all);
                lemma_under(all, "const"@, -1);
                lemma_under(all, "field"@, -1);
                lemma_under(all, "bool"@, -1);
                lemma_under(all, "row"@, -1);
            }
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
            r.formal() == one("bool"@, of.formal()),
            plainly(r.formal()),
            get(r.formal(), "const"@) is None,
            get(r.formal(), "field"@) is None,
            get(r.formal(), "row"@) is None,
            get(r.formal(), "bool"@) == Some(of.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Bool(p) && says(of.formal(), *p)),
    )]
    pub fn bool(of: Predicate) -> Self {
        let r = object(vec![("bool", of.0)]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("bool"@, of.formal())]);
            reveal_strlit("bool");
            reveal_strlit("const");
            reveal_strlit("field");
            reveal_strlit("row");
            lemma_under(seq![("bool"@, of.formal())], "row"@, -1);
            lemma_under(seq![("bool"@, of.formal())], "const"@, -1);
            lemma_under(seq![("bool"@, of.formal())], "field"@, -1);
            lemma_under(seq![("bool"@, of.formal())], "bool"@, 0);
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
            get(r.formal(), "const"@) is None,
            get(r.formal(), "row"@) is None,
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Scalar(p, c, params) && says_plan(plan.formal(), *p) && c == column@
                    && params.len() == 0),
    )]
    pub fn scalar(plan: Plan, column: &str) -> Self {
        let r = object(vec![("scalar", plan.0), ("column", text(column))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("scalar"@, plan.formal()), ("column"@, formal::Json::Str(column@))]);
            lemma_plainly(json(r));
            let written = seq![("scalar"@, plan.formal()), ("column"@, formal::Json::Str(column@))];
            reveal_strlit("scalar");
            reveal_strlit("column");
            reveal_strlit("const");
            reveal_strlit("row");
            lemma_under(written, "const"@, -1);
            lemma_under(written, "row"@, -1);
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Scalar(p, c, params) && says_plan(plan.formal(), *p) && c == column@
                    && params.len() == 0) by {
                lemma_scalar(plan.formal(), column@, x);
            }
        }
        Self(r)
    }

    /// The same of a plan that is passed values.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Scalar(p, c, passed) && says_plan(plan.formal(), *p) && c == column@
                    && passed.len() == params@.len() && forall|i: int| 0 <= i < passed.len()
                    ==> (#[trigger] passed[i]).0 == params@[i].0@ && says_term(params@[i].1.formal(), passed[i].1)),
    )]
    pub fn scalar_with(plan: Plan, column: &str, params: Vec<(String, Self)>) -> Self {
        proof_decl! { let ghost given = params@; }
        let passed = pairs(params);
        proof_decl! { let ghost listed = json(passed); }
        let r = object(vec![
            ("scalar", plan.0),
            ("column", text(column)),
            ("params", passed),
        ]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("scalar"@, plan.formal()), ("column"@, formal::Json::Str(column@)), ("params"@, listed)]);
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Scalar(p, c, passed) && says_plan(plan.formal(), *p) && c == column@
                    && passed.len() == given.len() && forall|i: int| 0 <= i < passed.len()
                    ==> (#[trigger] passed[i]).0 == given[i].0@ && says_term(given[i].1.formal(), passed[i].1)) by {
                lemma_scalar_params(plan.formal(), column@, listed, x);
                let ps = x->Scalar_2;
                assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] ps[i]).0 == given[i].0@
                    && says_term(given[i].1.formal(), ps[i].1) by {
                    assert(listed->List_0[i] == pair(given[i]));
                }
            }
        }
        Self(r)
    }

    /// The run's time.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            get(r.formal(), "const"@) is None,
            get(r.formal(), "row"@) is None,
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Now,
    )]
    pub fn now() -> Self {
        let r = object(vec![("run", text("now"))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("run"@, formal::Json::Str("now"@))]);
            reveal_strlit("run");
            reveal_strlit("const");
            reveal_strlit("row");
            reveal_with_fuel(opentide_semantics::canonical::member, 2);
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
            r.formal() == formal::Json::Object(seq![("element"@, formal::Json::Str(name@))]),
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
            get(r.formal(), "row"@) is Some,
    )]
    pub fn row() -> Self {
        let r = object(vec![("row", text("values"))]);
        proof! {
            reveal_strlit("row");
            assert(json(r)->Object_0 =~= seq![("row"@, formal::Json::Str("values"@))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x == means::Term::Row by {
                lemma_row(x);
            }
        }
        Self(r)
    }

    /// The value of each column of the row, a map or a list as one.
    #[must_use]
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Columns,
    )]
    pub fn columns() -> Self {
        let r = object(vec![("row", text("columns"))]);
        proof! {
            assert(json(r)->Object_0 =~= seq![("row"@, formal::Json::Str("columns"@))]);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies x == means::Term::Columns by {
                lemma_columns(x);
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
            get(r.formal(), "const"@) is None,
            get(r.formal(), "field"@) is None,
            get(r.formal(), "bool"@) is None,
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> (
                x matches means::Term::Open(of) && term_opens(of, *why, one.formal(), other.formal())),
    )]
    pub fn open(why: &Unknown, one: Self, other: Self) -> Self {
        let of = vec![one.0, other.0];
        let r = open(why, Some(of));
        proof! {
            assert(listed(of@)->List_0 =~= seq![one.formal(), other.formal()]);
            reveal_strlit("open");
            reveal_strlit("id");
            reveal_strlit("reason");
            reveal_strlit("const");
            reveal_strlit("field");
            reveal_strlit("bool");
            lemma_under(json(r)->Object_0, "const"@, -1);
            lemma_under(json(r)->Object_0, "field"@, -1);
            lemma_under(json(r)->Object_0, "bool"@, -1);
            lemma_plainly(json(r));
            assert forall|x: means::Term| #[trigger] says_term(json(r), x) implies (
                x matches means::Term::Open(of) && term_opens(of, *why, one.formal(), other.formal())) by {
                lemma_open_term(*why, one.formal(), other.formal(), x);
            }
        }
        Self(r)
    }

    /// One of these terms, two or more.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == open_json(*why, each(of@)),
            plainly(r.formal()),
    )]
    pub fn one_of(why: &Unknown, of: Vec<Self>) -> Self {
        let r = open_all(why, of);
        proof! { lemma_plainly(json(r)); }
        Self(r)
    }

    /// Any value.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == open_json(*why, formal::Json::Str("any"@)),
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

#[verus_verify]
impl Term {
    /// The same term once more, as [`Self::again`], with the promise that a whole number stays
    /// one.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == self.formal(),
            is_int(r.const_member()) == is_int(self.const_member()),
    )]
    pub(crate) fn held_again(&self) -> Self {
        Self(copy(&self.0))
    }

    /// The constant it is, where it is one.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r matches Some((v, _)) ==> get(self.formal(), "const"@) == Some(json(*v)),
            r is None ==> get(self.formal(), "const"@) is None,
            r matches Some((v, _)) ==> self.const_member() == Some(*v),
            r is None ==> self.const_member() is None,
            r matches Some((_, kind)) ==> match get(self.formal(), "type"@) {
                Some(formal::Json::Str(name)) => kind matches Some(k) && k@ == name,
                _ => kind is None,
            },
    )]
    pub fn as_constant(&self) -> Option<(&Json, Option<&str>)> {
        let kind = match under(&self.0, "type") {
            Some(Json {
                kind: Is::Str(kind),
                ..
            }) => Some(kind.as_str()),
            _ => None,
        };
        match under(&self.0, "const") {
            Some(value) => Some((value, kind)),
            None => None,
        }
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
            r.formal() == formal::Json::Object(seq![("not"@, of.formal())]),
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
            r.formal() == formal::Json::Object(seq![("lit"@, of.formal())]),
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

    /// One of these predicates, two or more.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (
                p matches means::Predicate::Open(open) && open.id == why.name()
                    && (open.candidates matches Some(ps) && each_says(of@, ps))),
    )]
    pub fn one_of(why: &Unknown, of: Vec<Self>) -> Self {
        let r = open_all(why, of);
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(json(r), p) implies (
                p matches means::Predicate::Open(open) && open.id == why.name()
                    && (open.candidates matches Some(ps) && each_says(of@, ps))) by {
                let parts = each(of@)->List_0;
                lemma_open_all(*why, parts, p);
                let ps = p->Open_0.candidates->0;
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

verus! {

impl Value for Why {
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

    fn json(self) -> Json {
        text(
            match self {
                Self::Closed => "closed",
                Self::Unresolved => "unresolved",
                Self::Unsupported => "unsupported",
                Self::Dynamic => "dynamic",
            },
        )
    }
}

} // verus!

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
#[verus_verify]
#[derive(Default)]
pub struct Order(pub Vec<(Term, Choice<Dir>, Choice<Place>)>);

verus! {

impl Value for Order {
    open spec fn formal(self) -> formal::Json {
        formal::Json::List(self.0@.map_values(|k: (Term, Choice<Dir>, Choice<Place>)| order_key(k)))
    }

    fn json(self) -> Json {
        self.keys()
    }
}

} // verus!

#[verus_verify]
impl Order {
    /// Its JSON, the list of its keys.
    #[verus_spec(r =>
        ensures
            json(r) == self.formal(),
    )]
    fn keys(self) -> Json {
        proof_decl! { let ghost keys = self.0@; }
        let mut out: Vec<Json> = Vec::with_capacity(self.0.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == keys,
                out@.len() == iter.index(),
                forall|i: int| 0 <= i < out@.len() ==> json(#[trigger] out@[i]) == order_key(keys[i]),
        ))]
        for (by, dir, missing) in self.0 {
            let one = vec![
                ("by", by.0),
                ("dir", dir.json()),
                ("missing", missing.json()),
            ];
            proof! { assert(written(one@) =~= order_key((by, dir, missing))->Object_0); }
            out.push(object(one));
        }
        proof! { assert(listed(out@)->List_0 =~= keys.map_values(|k: (Term, Choice<Dir>, Choice<Place>)| order_key(k))); }
        list(out)
    }
}

/// What puts rows together, and what a row does that lacks a key.
#[verus_verify]
pub enum Keys<T> {
    /// Nothing: every row is with every other.
    None,
    /// These.
    By(Vec<T>, Choice<MissingKey>, Option<Choice<ListKey>>),
}

#[verus_verify]
impl<T> Keys<T> {
    #[rustfmt::skip]
    verus! {

/// The keys.
pub open spec fn of(self) -> Seq<T> {
    match self {
        Self::None => Seq::empty(),
        Self::By(of, _, _) => of@,
    }
}

/// What the node says beside them: nothing when there are none.
pub open spec fn options(self) -> Seq<(Seq<char>, formal::Json)> {
    match self {
        Self::None => Seq::empty(),
        Self::By(_, missing, None) => seq![("missing_key"@, missing.formal())],
        Self::By(_, missing, Some(list)) => seq![
            ("missing_key"@, missing.formal()),
            ("list_key"@, list.formal()),
        ],
    }
}

} // verus!
    /// These keys, a list being one value.
    #[verus_spec(r =>
        ensures
            r.of() == of@,
            r.options() == if of@.len() == 0 {
                Seq::<(Seq<char>, formal::Json)>::empty()
            } else {
                seq![("missing_key"@, missing.chosen())]
            },
    )]
    pub fn by(of: Vec<T>, missing: impl Chosen<MissingKey>) -> Self {
        if of.is_empty() {
            proof! { assert(of@ =~= Seq::empty()); }
            Self::None
        } else {
            Self::By(of, missing.choice(), None)
        }
    }

    /// The keys, and what a node says beside them.
    #[verus_spec(r =>
        ensures
            r.0@ =~= self.of(),
            r.1.says() == self.options(),
    )]
    fn apart(self) -> (Vec<T>, KeyOptions) {
        match self {
            Self::None => (Vec::new(), KeyOptions(None)),
            Self::By(of, missing, list) => (of, KeyOptions(Some((missing, list)))),
        }
    }
}

/// What a node with keys says of one that is missing, or is a list.
#[verus_verify]
struct KeyOptions(Option<(Choice<MissingKey>, Option<Choice<ListKey>>)>);

#[verus_verify]
impl KeyOptions {
    #[rustfmt::skip]
    verus! {

spec fn says(self) -> Seq<(Seq<char>, formal::Json)> {
    match self.0 {
        None => Seq::empty(),
        Some((missing, None)) => seq![("missing_key"@, missing.formal())],
        Some((missing, Some(list))) => seq![
            ("missing_key"@, missing.formal()),
            ("list_key"@, list.formal()),
        ],
    }
}

} // verus!
    #[verus_spec(r =>
        ensures
            adds(node.formal(), r.formal(), self.says()),
    )]
    fn put(self, node: Plan) -> Plan {
        match self.0 {
            None => {
                proof! { lemma_adds_none(node.formal()); }
                node
            }
            Some((missing, None)) => node.with("missing_key", missing),
            Some((missing, Some(list))) => {
                proof_decl! { let ghost (m, l) = (missing.formal(), list.formal()); }
                let one = node.with("missing_key", missing);
                let two = one.with("list_key", list);
                proof! { lemma_adds_two(node.formal(), one.formal(), two.formal(), ("missing_key"@, m), ("list_key"@, l)); }
                two
            }
        }
    }
}

/// Which rows of a partition an aggregate of a `window` reads.
#[verus_verify]
pub enum Frame {
    /// All of them.
    All,
    /// From a distance to another; `None` has no limit.
    Rows(Option<i64>, Option<i64>),
}

verus! {

impl Value for Frame {
    open spec fn formal(self) -> formal::Json {
        match self {
            Self::All => formal::Json::Str("all"@),
            Self::Rows(from, to) => formal::Json::Object(
                seq![("rows"@, formal::Json::List(seq![edge(from), edge(to)]))],
            ),
        }
    }

    fn json(self) -> Json {
        match self {
            Self::All => text("all"),
            Self::Rows(from, to) => {
                let ends = vec![far(from), far(to)];
                proof! { assert(listed(ends@)->List_0 =~= seq![edge(from), edge(to)]); }
                let rows = vec![("rows", list(ends))];
                proof! { assert(written(rows@) =~= self.formal()->Object_0); }
                object(rows)
            },
        }
    }
}

} // verus!

/// The end of a frame.
#[verus_spec(r =>
    ensures
        json(r) == edge(of),
)]
fn far(of: Option<i64>) -> Json {
    match of {
        Some(n) => int(n),
        None => made(Is::Null),
    }
}

/// The window a source reads, where the query sets it.
#[verus_verify]
pub enum Reach {
    /// Everything that has arrived.
    All,
    /// From a time, included, to one, excluded.
    Between(Term, Term),
}

#[verus_verify]
impl Reach {
    #[rustfmt::skip]
    verus! {

/// What a source says of it.
pub open spec fn says(self) -> formal::Json {
    match self {
        Self::All => formal::Json::Str("all"@),
        Self::Between(from, to) => formal::Json::Object(
            seq![("from"@, from.formal()), ("to"@, to.formal())],
        ),
    }
}

} // verus!
}

/// What a `fill` adds.
#[verus_verify]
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
#[verus_verify]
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

#[verus_spec(r =>
    ensures
        json(r) == each(of@),
)]
fn plans(of: Vec<Plan>) -> Json {
    all(of)
}

/// Pairs of names.
#[verus_spec(r =>
    ensures
        json(r) == each_two(of@),
)]
fn twos(of: Vec<(String, String)>) -> Json {
    let mut out: Vec<Json> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < out@.len() ==> json(#[trigger] out@[i]) == two(of@[i]),
    ))]
    for (from, to) in of {
        let one = vec![text(&from), text(&to)];
        proof! { assert(listed(one@)->List_0 =~= two((from, to))->List_0); }
        out.push(list(one));
    }
    proof! { assert(listed(out@)->List_0 =~= each_two(of@)->List_0); }
    list(out)
}

/// A node of a plan with its members.
#[verus_spec(r =>
    ensures
        r.formal() == node_json(name@, written(of@)),
        is_node(r.formal(), name@, written(of@)),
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
            is_node(
                r.formal(),
                "source"@,
                seq![("name"@, if names@.len() == 1 { formal::Json::Str(names@[0]@) } else { each(names@) })],
            ),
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
            is_node(r.formal(), "filter"@, seq![("input"@, self.formal()), ("where"@, meets.formal())]),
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

#[verus_verify]
impl Plan {
    /// The rows for which something holds that the rule asks beside its query.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (
                p matches means::Plan::Filter { input, condition }
                    && says_plan(self.formal(), *input) && says(meets.formal(), condition)),
    )]
    pub fn filter_by_rule(self, meets: Predicate) -> Self {
        let members = vec![
            ("input", self.0),
            ("where", meets.0),
            ("from", From::Rule.json()),
        ];
        proof! {
            assert(written(members@) =~= seq![("input"@, self.formal()), ("where"@, meets.formal()), ("from"@, From::Rule.formal())]);
        }
        let r = node("filter", members);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (
                p matches means::Plan::Filter { input, condition }
                    && says_plan(self.formal(), *input) && says(meets.formal(), condition)) by {
                lemma_filter_by_rule(self.formal(), meets.formal(), From::Rule.formal(), p);
            }
        }
        r
    }
}

#[verus_verify]
impl Plan {
    /// A source reads by another clock.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("clock"@, clock.chosen())]),
    )]
    pub fn clock(self, clock: impl Chosen<Clock>) -> Self {
        self.with("clock", clock.choice())
    }

    /// A source reads another window than the run's.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("window"@, reach.says())]),
    )]
    pub fn window_of(self, reach: Reach) -> Self {
        match reach {
            Reach::All => self.with("window", "all"),
            Reach::Between(from, to) => {
                let ends = vec![("from", from.0), ("to", to.0)];
                proof! { assert(written(ends@) =~= reach.says()->Object_0); }
                self.with("window", object(ends))
            }
        }
    }

    /// A table of the environment.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "reference"@, seq![("name"@, formal::Json::Str(name@)), ("columns"@, each(columns@))]),
    )]
    pub fn reference(name: &str, columns: Vec<String>) -> Self {
        let members = vec![("name", text(name)), ("columns", names(columns))];
        proof! { assert(written(members@) =~= seq![("name"@, formal::Json::Str(name@)), ("columns"@, each(columns@))]); }
        node("reference", members)
    }

    /// The alerts a rule raised.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "alerts"@, seq![("rule"@, formal::Json::Str(rule@))]),
    )]
    pub fn alerts(rule: &str) -> Self {
        let members = vec![("rule", text(rule))];
        proof! { assert(written(members@) =~= seq![("rule"@, formal::Json::Str(rule@))]); }
        node("alerts", members)
    }

    /// The rows the query writes.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "values"@, seq![("columns"@, each(columns@)), ("rows"@, each_row(rows@))]),
    )]
    pub fn values(columns: Vec<String>, rows: Vec<Vec<Term>>) -> Self {
        let mut all: Vec<Json> = Vec::with_capacity(rows.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == rows@,
                all@.len() == iter.index(),
                forall|i: int| 0 <= i < all@.len() ==> json(#[trigger] all@[i]) == each(rows@[i]@),
        ))]
        for row in rows {
            all.push(terms(row));
        }
        proof! { assert(listed(all@)->List_0 =~= each_row(rows@)->List_0); }
        let members = vec![("columns", names(columns)), ("rows", list(all))];
        proof! { assert(written(members@) =~= seq![("columns"@, each(columns@)), ("rows"@, each_row(rows@))]); }
        node("values", members)
    }

    /// A plan by its name.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "ref"@, seq![("plan"@, formal::Json::Str(plan@))]),
    )]
    pub fn named(plan: &str) -> Self {
        let members = vec![("plan", text(plan))];
        proof! { assert(written(members@) =~= seq![("plan"@, formal::Json::Str(plan@))]); }
        node("ref", members)
    }

    /// Each row with new columns beside its own.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "map"@, seq![("input"@, self.formal()), ("set"@, each_pair(set@))]),
    )]
    pub fn map(self, set: Vec<(String, Term)>) -> Self {
        let members = vec![("input", self.0), ("set", pairs(set))];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("set"@, each_pair(set@))]); }
        node("map", members)
    }

    /// Each row with new columns and only these of its own.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "map"@, seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("keep"@, each(keep@))]),
    )]
    pub fn project(self, set: Vec<(String, Term)>, keep: Vec<String>) -> Self {
        proof_decl! { let ghost (of, more) = (seq![("input"@, self.formal()), ("set"@, each_pair(set@))], each(keep@)); }
        let map = self.map(set);
        let r = map.with("keep", names(keep));
        proof! { assert(of + seq![("keep"@, more)] =~= seq![of[0], of[1], ("keep"@, more)]); }
        r
    }

    /// Each row with new columns, and without some of those it had.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "map"@, seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("drop"@, each(drop@))]),
    )]
    pub fn remapped(self, set: Vec<(String, Term)>, drop: Vec<String>) -> Self {
        proof_decl! { let ghost (of, more) = (seq![("input"@, self.formal()), ("set"@, each_pair(set@))], each(drop@)); }
        let map = self.map(set);
        let r = map.with("drop", names(drop));
        proof! { assert(of + seq![("drop"@, more)] =~= seq![of[0], of[1], ("drop"@, more)]); }
        r
    }

    /// The same `map`, which also drops these columns.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "drop"@, each(drop@), r.formal()),
    )]
    pub fn also_dropping(self, drop: Vec<String>) -> Self {
        self.with("drop", names(drop))
    }

    /// Each row without some of its columns.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "map"@, seq![("input"@, self.formal()), ("set"@, each_pair(Seq::empty())), ("drop"@, each(drop@))]),
    )]
    pub fn without(self, drop: Vec<String>) -> Self {
        proof_decl! { let ghost (of, more) = (seq![("input"@, self.formal()), ("set"@, each_pair(Seq::empty()))], each(drop@)); }
        let map = self.map(Vec::new());
        let r = map.with("drop", names(drop));
        proof! { assert(of + seq![("drop"@, more)] =~= seq![of[0], of[1], ("drop"@, more)]); }
        r
    }

    /// Each row with new columns and without some of its own.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "map"@, seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("drop"@, each(drop@))]),
    )]
    pub fn replace(self, set: Vec<(String, Term)>, drop: Vec<String>) -> Self {
        proof_decl! { let ghost (of, more) = (seq![("input"@, self.formal()), ("set"@, each_pair(set@))], each(drop@)); }
        let map = self.map(set);
        let r = map.with("drop", names(drop));
        proof! { assert(of + seq![("drop"@, more)] =~= seq![of[0], of[1], ("drop"@, more)]); }
        r
    }

    /// Each row with new columns, and without some of its own, by name and by pattern.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "map"@, if like@.len() == 0 {
                seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("drop"@, each(drop@))]
            } else {
                seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("drop"@, each(drop@)), ("drop_like"@, each(like@))]
            }),
    )]
    pub fn moving_all(
        self,
        set: Vec<(String, Term)>,
        drop: Vec<String>,
        like: Vec<String>,
    ) -> Self {
        proof_decl! { let ghost (of, more) = (seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("drop"@, each(drop@))], each(like@)); }
        let map = self.replace(set, drop);
        if like.is_empty() {
            return map;
        }
        let r = map.with("drop_like", names(like));
        proof! { assert(of + seq![("drop_like"@, more)] =~= seq![of[0], of[1], of[2], ("drop_like"@, more)]); }
        r
    }

    /// Each row with new columns and only these of its own, by name and by pattern.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "map"@, if like@.len() == 0 {
                seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("keep"@, each(keep@))]
            } else {
                seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("keep"@, each(keep@)), ("keep_like"@, each(like@))]
            }),
    )]
    pub fn keeping(self, set: Vec<(String, Term)>, keep: Vec<String>, like: Vec<String>) -> Self {
        proof_decl! { let ghost (of, more) = (seq![("input"@, self.formal()), ("set"@, each_pair(set@)), ("keep"@, each(keep@))], each(like@)); }
        let map = self.project(set, keep);
        if like.is_empty() {
            return map;
        }
        let r = map.with("keep_like", names(like));
        proof! { assert(of + seq![("keep_like"@, more)] =~= seq![of[0], of[1], of[2], ("keep_like"@, more)]); }
        r
    }

    /// Each row without some of its columns, by name and by pattern.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "map"@, if like@.len() == 0 {
                seq![("input"@, self.formal()), ("set"@, each_pair(Seq::empty())), ("drop"@, each(drop@))]
            } else {
                seq![("input"@, self.formal()), ("set"@, each_pair(Seq::empty())), ("drop"@, each(drop@)), ("drop_like"@, each(like@))]
            }),
    )]
    pub fn dropping(self, drop: Vec<String>, like: Vec<String>) -> Self {
        proof_decl! { let ghost (of, more) = (seq![("input"@, self.formal()), ("set"@, each_pair(Seq::empty())), ("drop"@, each(drop@))], each(like@)); }
        let map = self.without(drop);
        if like.is_empty() {
            return map;
        }
        let r = map.with("drop_like", names(like));
        proof! { assert(of + seq![("drop_like"@, more)] =~= seq![of[0], of[1], of[2], ("drop_like"@, more)]); }
        r
    }

    /// A row for each element of its list columns, given as column and new name.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "expand"@, seq![("input"@, self.formal()), ("columns"@, each_two(columns@)), ("missing"@, missing.chosen()), ("empty"@, empty.chosen()), ("maps"@, maps.formal())]),
    )]
    pub fn expand(
        self,
        columns: Vec<(String, String)>,
        missing: impl Chosen<DropKeep>,
        empty: impl Chosen<DropKeep>,
        maps: Maps,
    ) -> Self {
        let members = vec![
            ("input", self.0),
            ("columns", twos(columns)),
            ("missing", missing.choice().json()),
            ("empty", empty.choice().json()),
            ("maps", maps.json()),
        ];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("columns"@, each_two(columns@)), ("missing"@, missing.chosen()), ("empty"@, empty.chosen()), ("maps"@, maps.formal())]); }
        node("expand", members)
    }

    /// A row for each element of its list columns, with a column that numbers them from 0.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "expand"@, seq![("input"@, self.formal()), ("columns"@, each_two(columns@)), ("index"@, formal::Json::Str(index@)), ("missing"@, missing.chosen()), ("empty"@, empty.chosen()), ("maps"@, maps.formal())]),
    )]
    pub fn expand_numbered(
        self,
        columns: Vec<(String, String)>,
        index: &str,
        missing: impl Chosen<DropKeep>,
        empty: impl Chosen<DropKeep>,
        maps: Maps,
    ) -> Self {
        let members = vec![
            ("input", self.0),
            ("columns", twos(columns)),
            ("index", text(index)),
            ("missing", missing.choice().json()),
            ("empty", empty.choice().json()),
            ("maps", maps.json()),
        ];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("columns"@, each_two(columns@)), ("index"@, formal::Json::Str(index@)), ("missing"@, missing.chosen()), ("empty"@, empty.chosen()), ("maps"@, maps.formal())]); }
        node("expand", members)
    }

    /// A row for each window that holds its time.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "hop"@, seq![("input"@, self.formal()), ("time"@, time.formal()), ("size"@, size.formal()), ("step"@, step.formal()), ("as"@, formal::Json::List(seq![formal::Json::Str(start@), formal::Json::Str(end@)]))]),
    )]
    pub fn hop(
        self,
        time: Term,
        size: Limit<Duration>,
        step: Limit<Duration>,
        start: &str,
        end: &str,
    ) -> Self {
        let ends = vec![text(start), text(end)];
        proof! { assert(listed(ends@)->List_0 =~= seq![formal::Json::Str(start@), formal::Json::Str(end@)]); }
        let members = vec![
            ("input", self.0),
            ("time", time.0),
            ("size", size.json()),
            ("step", step.json()),
            ("as", list(ends)),
        ];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("time"@, time.formal()), ("size"@, size.formal()), ("step"@, step.formal()), ("as"@, formal::Json::List(seq![formal::Json::Str(start@), formal::Json::Str(end@)]))]); }
        node("hop", members)
    }

    /// Every row of every table.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "union"@, seq![("inputs"@, each(of@))]),
    )]
    pub fn union(of: Vec<Self>) -> Self {
        let members = vec![("inputs", plans(of))];
        proof! { assert(written(members@) =~= seq![("inputs"@, each(of@))]); }
        node("union", members)
    }

    /// A row for each combination of keys. `on_empty` says whether no rows
    /// still give one when there are no keys.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(
                r.formal(),
                "group"@,
                seq![("input"@, self.formal()), ("keys"@, each_pair(keys.of()))] + keys.options()
                    + seq![("aggs"@, each(aggs@))] + if keys is None {
                    seq![("on_empty"@, on_empty.chosen())]
                } else {
                    Seq::empty()
                },
            ),
    )]
    pub fn group(
        self,
        keys: Keys<(String, Term)>,
        aggs: Vec<Aggregate>,
        on_empty: impl Chosen<OnEmpty>,
    ) -> Self {
        let alone = matches!(keys, Keys::None);
        proof_decl! { let ghost given = keys; }
        let (keys, options) = keys.apart();
        let members = vec![("input", self.0), ("keys", pairs(keys))];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("keys"@, each_pair(given.of()))]); }
        let of = options.put(node("group", members)).with("aggs", all(aggs));
        if alone {
            of.with("on_empty", on_empty.choice())
        } else {
            proof! { lemma_adds_none(of.formal()); }
            of
        }
    }

    /// A `group` with a limit on its groups, and what those past it do.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("max_groups"@, groups.formal()), ("past"@, past.chosen())]),
    )]
    pub fn at_most(self, groups: Limit<u32>, past: impl Chosen<PastGroups>) -> Self {
        proof_decl! { let ghost (before, a, b) = (self.formal(), groups.formal(), past.chosen()); }
        let one = self.with("max_groups", groups);
        let two = one.with("past", past.choice());
        proof! { lemma_adds_two(before, one.formal(), two.formal(), ("max_groups"@, a), ("past"@, b)); }
        two
    }

    /// Each row with aggregates over its frame.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(
                r.formal(),
                "window"@,
                seq![("input"@, self.formal()), ("partition"@, each(partition.of()))]
                    + partition.options() + seq![("order"@, order.chosen())] + seq![
                    ("frame"@, frame.formal()),
                ] + seq![("aggs"@, each(aggs@))],
            ),
    )]
    pub fn window(
        self,
        partition: Keys<Term>,
        order: impl Chosen<Order>,
        frame: Frame,
        aggs: Vec<Aggregate>,
    ) -> Self {
        proof_decl! { let ghost given = partition; }
        let (keys, options) = partition.apart();
        let members = vec![("input", self.0), ("partition", terms(keys))];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("partition"@, each(given.of()))]); }
        options
            .put(node("window", members))
            .with("order", order.choice())
            .with("frame", frame)
            .with("aggs", all(aggs))
    }

    /// Rows that update a state, those output for which `emit` is true.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(
                r.formal(),
                "scan"@,
                seq![("input"@, self.formal()), ("partition"@, each(partition.of()))]
                    + partition.options() + seq![("order"@, order.chosen())] + seq![
                    ("state"@, each_pair(state@)),
                ] + seq![("steps"@, each_update(steps@))] + seq![("emit"@, emit.formal())],
            ),
    )]
    pub fn scan(
        self,
        partition: Keys<Term>,
        order: impl Chosen<Order>,
        state: Vec<(String, Term)>,
        steps: Vec<(Predicate, Vec<(String, Term)>)>,
        emit: Predicate,
    ) -> Self {
        proof_decl! { let ghost given = partition; }
        let mut updates: Vec<Json> = Vec::with_capacity(steps.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == steps@,
                updates@.len() == iter.index(),
                forall|i: int| 0 <= i < updates@.len() ==> json(#[trigger] updates@[i]) == update(steps@[i]),
        ))]
        for (when, set) in steps {
            let one = vec![("when", when.0), ("set", pairs(set))];
            proof! { assert(written(one@) =~= update((when, set))->Object_0); }
            updates.push(object(one));
        }
        proof! { assert(listed(updates@)->List_0 =~= each_update(steps@)->List_0); }
        let (keys, options) = partition.apart();
        let members = vec![("input", self.0), ("partition", terms(keys))];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("partition"@, each(given.of()))]); }
        options
            .put(node("scan", members))
            .with("order", order.choice())
            .with("state", pairs(state))
            .with("steps", list(updates))
            .with("emit", emit)
    }

    /// The rows, and one for every point that has none.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(
                r.formal(),
                "fill"@,
                seq![("input"@, self.formal()), ("keys"@, each(of.keys@)), ("axis"@, formal::Json::Str(of.axis@)), ("from"@, of.from.formal()), ("to"@, of.to.formal()), ("step"@, json(of.step)), ("set"@, each_pair(of.set@))] + if of.keys@.len() == 0 {
                    seq![("on_empty"@, of.on_empty.formal())]
                } else {
                    Seq::empty()
                },
            ),
    )]
    pub fn fill(self, of: Fill) -> Self {
        let alone = of.keys.is_empty();
        let members = vec![
            ("input", self.0),
            ("keys", names(of.keys)),
            ("axis", text(&of.axis)),
            ("from", of.from.0),
            ("to", of.to.0),
            ("step", of.step),
            ("set", pairs(of.set)),
        ];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("keys"@, each(of.keys@)), ("axis"@, formal::Json::Str(of.axis@)), ("from"@, of.from.formal()), ("to"@, of.to.formal()), ("step"@, json(of.step)), ("set"@, each_pair(of.set@))]); }
        let plan = node("fill", members);
        if alone {
            plan.with("on_empty", of.on_empty)
        } else {
            proof! { lemma_adds_none(plan.formal()); }
            plan
        }
    }

    /// The first rows of each group, in an order. With none the engine picks.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(
                r.formal(),
                "keep"@,
                seq![("input"@, self.formal()), ("n"@, n.formal()), ("per"@, each(per.of()))]
                    + per.options() + seq![("order"@, order.chosen())],
            ),
    )]
    pub fn keep(self, n: Limit<u32>, per: Keys<Term>, order: impl Chosen<Order>) -> Self {
        proof_decl! { let ghost given = per; }
        let (keys, options) = per.apart();
        let members = vec![("input", self.0), ("n", n.json()), ("per", terms(keys))];
        proof! {
            assert(written(members@) =~= seq![("input"@, self.formal()), ("n"@, n.formal()), ("per"@, each(given.of()))]);
        }
        options
            .put(node("keep", members))
            .with("order", order.choice())
    }

    /// What a `keep` does with the rows past its number.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("past"@, what.chosen())]),
    )]
    pub fn past(self, what: impl Chosen<PastKeep>) -> Self {
        self.with("past", what.choice())
    }

    /// A `keep` lets every row stay that is tied with the last.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("ties"@, what.formal())]),
    )]
    pub fn ties(self, what: KeepTies) -> Self {
        self.with("ties", what)
    }

    /// Pairs of rows with equal keys.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(
                r.formal(),
                "join"@,
                seq![
                    ("kind"@, kind.formal()),
                    ("left"@, left.formal()),
                    ("right"@, right.formal()),
                    ("on"@, each_equal(on.of())),
                ] + on.options(),
            ),
    )]
    pub fn join(kind: JoinKind, left: Self, right: Self, on: Keys<(Term, Term)>) -> Self {
        proof_decl! { let ghost given = on; }
        let (keys, options) = on.apart();
        let mut both: Vec<Json> = Vec::with_capacity(keys.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == keys@,
                both@.len() == iter.index(),
                forall|i: int| 0 <= i < both@.len() ==> json(#[trigger] both@[i]) == equal(keys@[i]),
        ))]
        for (a, b) in keys {
            let one = vec![a.0, b.0];
            proof! { assert(listed(one@)->List_0 =~= equal((a, b))->List_0); }
            both.push(list(one));
        }
        proof! { assert(listed(both@)->List_0 =~= each_equal(given.of())->List_0); }
        let members = vec![
            ("kind", kind.json()),
            ("left", left.0),
            ("right", right.0),
            ("on", list(both)),
        ];
        proof! {
            assert(written(members@) =~= seq![
                ("kind"@, kind.formal()),
                ("left"@, left.formal()),
                ("right"@, right.formal()),
                ("on"@, each_equal(given.of())),
            ]);
        }
        options.put(node("join", members))
    }

    /// New names for columns of a join's right side.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("names"@, by_name(names@))]),
    )]
    pub fn renamed(self, names: Vec<(String, String)>) -> Self {
        let mut all: Vec<(&str, Json)> = Vec::with_capacity(names.len());
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == names@.map_values(|n: (String, String)| &n),
                all@.len() == iter.index(),
                forall|i: int| 0 <= i < all@.len() ==> #[trigger] written(all@)[i] == (
                    names@[i].0@,
                    formal::Json::Str(names@[i].1@),
                ),
        ))]
        for one in &names {
            proof_decl! { let ghost before = all@; }
            all.push((one.0.as_str(), text(&one.1)));
            proof! { assert forall|i: int| 0 <= i < before.len() implies #[trigger] written(all@)[i] == written(before)[i] by {} }
        }
        proof! { assert(written(all@) =~= by_name(names@)->Object_0); }
        self.with("names", object(all))
    }

    /// Whose value stays when a column is on both sides of a join.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("clash"@, whose.chosen())]),
    )]
    pub fn clash(self, whose: impl Chosen<Clash>) -> Self {
        self.with("clash", whose.choice())
    }

    /// A row for each time the steps happen in their order.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(
                r.formal(),
                "sequence"@,
                seq![
                    ("steps"@, each(steps@)),
                    ("order"@, of.order.formal()),
                    ("ties"@, of.ties.formal()),
                    ("pick"@, of.pick.formal()),
                ] + match of.within {
                    Some((within, edge)) => seq![("within"@, within.formal()), ("edge"@, edge.formal())],
                    None => seq![("within"@, formal::Json::Null)],
                } + match of.missing_key {
                    Some(missing) => seq![("missing_key"@, missing.formal())],
                    None => Seq::empty(),
                },
            ),
    )]
    pub fn sequence(steps: Vec<Step>, of: Sequence) -> Self {
        let members = vec![
            ("steps", all(steps)),
            ("order", of.order.json()),
            ("ties", of.ties.json()),
            ("pick", of.pick.json()),
        ];
        proof! {
            assert(written(members@) =~= seq![
                ("steps"@, each(steps@)),
                ("order"@, of.order.formal()),
                ("ties"@, of.ties.formal()),
                ("pick"@, of.pick.formal()),
            ]);
        }
        let plan = node("sequence", members);
        let plan = match of.within {
            Some((within, edge)) => {
                proof_decl! { let ghost (before, w, e) = (plan.formal(), within.formal(), edge.formal()); }
                let one = plan.with("within", within);
                let two = one.with("edge", edge);
                proof! { lemma_adds_two(before, one.formal(), two.formal(), ("within"@, w), ("edge"@, e)); }
                two
            }
            None => plan.with("within", made(Is::Null)),
        };
        match of.missing_key {
            Some(missing) => plan.with("missing_key", missing),
            None => {
                proof! { lemma_adds_none(plan.formal()); }
                plan
            }
        }
    }

    /// The inner plan's rows for each row; with `left`, a row without any stays.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "apply"@, seq![("input"@, self.formal()), ("params"@, each_pair(params@)), ("plan"@, plan.formal()), ("kind"@, (if left { JoinKind::Left } else { JoinKind::Inner }).formal())]),
    )]
    pub fn apply(self, params: Vec<(String, Term)>, plan: Self, left: bool) -> Self {
        let kind = if left {
            JoinKind::Left
        } else {
            JoinKind::Inner
        };
        let members = vec![
            ("input", self.0),
            ("params", pairs(params)),
            ("plan", plan.0),
            ("kind", kind.json()),
        ];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("params"@, each_pair(params@)), ("plan"@, plan.formal()), ("kind"@, (if left { JoinKind::Left } else { JoinKind::Inner }).formal())]); }
        node("apply", members)
    }

    /// The most rows an `apply` runs for, and what the others do.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("max"@, max.formal()), ("past"@, past.chosen())]),
    )]
    pub fn runs(self, max: Limit<u32>, past: impl Chosen<PastApply>) -> Self {
        proof_decl! { let ghost (before, a, b) = (self.formal(), max.formal(), past.chosen()); }
        let one = self.with("max", max);
        let two = one.with("past", past.choice());
        proof! { lemma_adds_two(before, one.formal(), two.formal(), ("max"@, a), ("past"@, b)); }
        two
    }

    /// A plan that is a draft already.
    #[verus_spec(r =>
        ensures
            r.formal() == json(of),
    )]
    pub(crate) const fn drafted(of: Json) -> Self {
        Self(of)
    }

    /// A stage nobody can compute, over its inputs.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(
                r.formal(),
                "box"@,
                of.says().insert(1, ("inputs"@, each(inputs@))).push(("rows"@, rows.formal())),
            ),
    )]
    pub fn boxed(of: Boxed, inputs: Vec<Self>, rows: BoxRows) -> Self {
        proof_decl! { let ghost says = of.says(); }
        let mut members = of.members();
        proof! { assert(written(members@).len() == members@.len() && says.len() >= 1); }
        // `explain` prints them in this order: the box, and then what is in it.
        members.insert(0, ("node", text("box")));
        proof! { assert(written(members@).len() == says.len() + 1 && says.len() >= 1); }
        members.insert(2, ("inputs", plans(inputs)));
        proof_decl! { let ghost inner = says.insert(1, ("inputs"@, each(inputs@))); }
        proof! {
            assert(written(members@) =~= seq![("node"@, formal::Json::Str("box"@))] + inner);
        }
        let own = Self(object(members));
        proof! { assert(is_node(own.formal(), "box"@, inner)); }
        proof_decl! { let ghost last = ("rows"@, rows.formal()); }
        let r = own.with("rows", rows);
        proof! { assert(inner + seq![last] =~= inner.push(last)); }
        r
    }

    /// The columns a box adds or changes.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("sets"@, each(columns@))]),
            put_in(self.formal(), "sets"@, each(columns@), r.formal()),
    )]
    pub fn sets(self, columns: Vec<String>) -> Self {
        self.with("sets", names(columns))
    }

    /// The rows, which are also sent elsewhere.
    #[must_use]
    #[verus_spec(r =>
        ensures
            is_node(r.formal(), "write"@, seq![("input"@, self.formal()), ("target"@, formal::Json::Str(target@))]),
    )]
    pub fn write(self, target: &str) -> Self {
        let members = vec![("input", self.0), ("target", text(target))];
        proof! { assert(written(members@) =~= seq![("input"@, self.formal()), ("target"@, formal::Json::Str(target@))]); }
        node("write", members)
    }

    /// The query does not write this filter: who does.
    #[must_use]
    #[verus_spec(r =>
        ensures
            adds(self.formal(), r.formal(), seq![("from"@, who.formal())]),
    )]
    pub fn from(self, who: From) -> Self {
        self.with("from", who)
    }
}

/// Which aggregate, with what the specification requires it to say.
#[verus_verify]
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

#[verus_verify]
impl Agg {
    #[rustfmt::skip]
    verus! {

/// Its word and its options.
pub open spec fn says(self) -> (Seq<char>, Seq<(Seq<char>, formal::Json)>) {
    match self {
        Self::Rows => ("count"@, Seq::empty()),
        Self::Count(_) => ("count"@, Seq::empty()),
        Self::Distinct(_) => ("distinct"@, Seq::empty()),
        Self::Sum(_) => ("sum"@, Seq::empty()),
        Self::Avg(_) => ("avg"@, Seq::empty()),
        Self::Min(_) => ("min"@, Seq::empty()),
        Self::Max(_) => ("max"@, Seq::empty()),
        Self::Stdev(_, over, one) => (
            "stdev"@,
            seq![("over"@, over.formal()), ("one"@, one.formal())],
        ),
        Self::Variance(_, over, one) => (
            "variance"@,
            seq![("over"@, over.formal()), ("one"@, one.formal())],
        ),
        Self::Percentile(_, p, method) => (
            "percentile"@,
            seq![("p"@, json(p)), ("method"@, method.formal())],
        ),
        Self::First(_, order) => ("first"@, seq![("order"@, order.formal())]),
        Self::Last(_, order) => ("last"@, seq![("order"@, order.formal())]),
        Self::Any(_) => ("any"@, Seq::empty()),
        Self::List(_) => ("list"@, Seq::empty()),
        Self::Set(_) => ("set"@, Seq::empty()),
        Self::RowNumber => ("row_number"@, Seq::empty()),
        Self::Rank => ("rank"@, Seq::empty()),
        Self::Lag(_, n) => ("lag"@, seq![("offset"@, n.formal())]),
        Self::Lead(_, n) => ("lead"@, seq![("offset"@, n.formal())]),
    }
}

/// What it reads of each row; none for the row itself.
pub open spec fn reads(self) -> Option<Term> {
    match self {
        Self::Count(of) => Some(of),
        Self::Distinct(of) => Some(of),
        Self::Sum(of) => Some(of),
        Self::Avg(of) => Some(of),
        Self::Min(of) => Some(of),
        Self::Max(of) => Some(of),
        Self::Stdev(of, ..) => Some(of),
        Self::Variance(of, ..) => Some(of),
        Self::Percentile(of, ..) => Some(of),
        Self::First(of, ..) => Some(of),
        Self::Last(of, ..) => Some(of),
        Self::Any(of) => Some(of),
        Self::List(of) => Some(of),
        Self::Set(of) => Some(of),
        Self::Lag(of, ..) => Some(of),
        Self::Lead(of, ..) => Some(of),
        _ => None,
    }
}

} // verus!
    /// Its word, what it reads and its options.
    #[verus_spec(r =>
        ensures
            r.0@ == self.says().0,
            r.1 == self.reads(),
            written(r.2@) == self.says().1,
    )]
    fn parts(self) -> (&'static str, Option<Term>, Vec<(&'static str, Json)>) {
        proof_decl! { let ghost all = self; }
        let r: (&'static str, Option<Term>, Vec<(&'static str, Json)>) = match self {
            Agg::Rows => ("count", None, Vec::new()),
            Agg::Count(of) => ("count", Some(of), Vec::new()),
            Agg::Distinct(of) => ("distinct", Some(of), Vec::new()),
            Agg::Sum(of) => ("sum", Some(of), Vec::new()),
            Agg::Avg(of) => ("avg", Some(of), Vec::new()),
            Agg::Min(of) => ("min", Some(of), Vec::new()),
            Agg::Max(of) => ("max", Some(of), Vec::new()),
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
            Agg::Any(of) => ("any", Some(of), Vec::new()),
            Agg::List(of) => ("list", Some(of), Vec::new()),
            Agg::Set(of) => ("set", Some(of), Vec::new()),
            Agg::RowNumber => ("row_number", None, Vec::new()),
            Agg::Rank => ("rank", None, Vec::new()),
            Agg::Lag(of, n) => ("lag", Some(of), vec![("offset", n.json())]),
            Agg::Lead(of, n) => ("lead", Some(of), vec![("offset", n.json())]),
        };
        proof! { assert(written(r.2@) =~= all.says().1); }
        r
    }
}

#[verus_verify]
impl Aggregate {
    /// An aggregate and the column it gives.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == aggregate_json(name@, agg),
    )]
    pub fn new(name: &str, agg: Agg) -> Self {
        proof_decl! { let ghost given = agg; }
        let (word, of, more) = agg.parts();
        let mut members: Vec<(&str, Json)> = vec![("name", text(name)), ("agg", text(word))];
        if let Some(of) = of {
            members.push(("of", of.0));
        }
        proof_decl! { let ghost first = written(members@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == more@,
                written(members@) == first + written(more@).take(iter.index() as int),
        ))]
        for one in more {
            proof_decl! { let ghost before = written(members@); }
            proof! {
                let i = iter.index() as int;
                assert(written(more@).take(i + 1) =~= written(more@).take(i).push(written(more@)[i]));
            }
            members.push(one);
            proof! { assert(written(members@) =~= before.push((one.0@, json(one.1)))); }
        }
        proof! {
            assert(written(more@).take(more@.len() as int) =~= written(more@));
            assert(written(members@) =~= aggregate_json(name@, given)->Object_0);
        }
        Self(object(members))
    }

    /// It reads only the rows that meet a predicate.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "where"@, meets.formal(), r.formal()),
    )]
    pub fn only(self, meets: Predicate) -> Self {
        self.with("where", meets)
    }

    /// What its vendor says of an estimate: a key of the specification's and its
    /// value, or nothing at all.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(
                self.formal(),
                "estimate"@,
                formal::Json::Object(
                    match says {
                        Some((key, of)) => seq![(key@, json(of))],
                        None => Seq::empty(),
                    },
                ),
                r.formal(),
            ),
    )]
    pub fn estimate(self, says: Option<(&str, Json)>) -> Self {
        proof_decl! { let ghost given = says; }
        let mut of = Vec::new();
        if let Some(one) = says {
            of.push(one);
        }
        proof! {
            assert(written(of@) =~= match given {
                Some((key, of)) => seq![(key@, json(of))],
                None => Seq::empty(),
            });
        }
        self.with("estimate", object(of))
    }
}

#[verus_verify]
impl Step {
    /// A step: its name, its rows and their key.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.formal() == formal::Json::Object(
                seq![
                    ("name"@, formal::Json::Str(name@)),
                    ("input"@, input.formal()),
                    ("by"@, each(by@)),
                ],
            ),
    )]
    pub fn new(name: &str, input: Plan, by: Vec<Term>) -> Self {
        let members = vec![("name", text(name)), ("input", input.0), ("by", terms(by))];
        proof! {
            assert(written(members@) =~= seq![
                ("name"@, formal::Json::Str(name@)),
                ("input"@, input.formal()),
                ("by"@, each(by@)),
            ]);
        }
        Self(object(members))
    }

    /// What its row must meet.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "where"@, meets.formal(), r.formal()),
    )]
    pub fn only(self, meets: Predicate) -> Self {
        self.with("where", meets)
    }

    /// No such row may be there.
    #[must_use]
    #[verus_spec(r =>
        ensures
            put_in(self.formal(), "forbid"@, formal::Json::Bool(true), r.formal()),
    )]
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
