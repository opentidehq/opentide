//! The holes of a profile's row ([`crate::profile`]): `{"arg": n}`, an argument;
//! `{"args": n}` in a list, the arguments from there on; `{"test": n}` alone, an
//! argument as a predicate; and `{"bare": n}`, the value of an argument that
//! must be a constant.
//!
//! What is proved: a row that is filled is the row with each argument where it
//! asks for it, and everything else as it is written (`filling`).

#[cfg(verus_keep_ghost)]
use opentide_mir::{DEEPEST, json, sized};
use opentide_mir::{Kind as Is, read_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::depth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use serde::Deserialize;
use vstd::prelude::*;

use crate::form::{Json, Predicate, Term, Value as _, copy, int, list, object, text, under};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, lemma_json, listed, members_of};

/// The most parts one expression may have: a function whose row names an
/// argument twice doubles it, and thirty of them nested would not fit a
/// machine. What is larger is a box.
#[verus_verify]
const MOST_PARTS: usize = 50_000;

/// The name of an argument that is written once.
#[verus_verify]
const ELEMENT: &str = "it";

/// A row's expression, with its holes.
#[verus_verify]
pub struct Template(Json);

#[verus_verify]
impl Template {
    #[rustfmt::skip]
    verus! {

/// Its numbers are held in 64 bits, as the reader of JSON leaves them.
#[verifier::type_invariant]
spec fn is_read(self) -> bool {
    sized(self.0)
}

/// What it is, holes and all.
pub closed spec fn formal(self) -> formal::Json {
    json(self.0)
}

} // verus!
    /// Whether it computes whatever it is filled with: a call, or a choice.
    #[verus_spec(r =>
        ensures
            r == (get(self.formal(), "call"@) is Some || get(self.formal(), "choose"@) is Some),
    )]
    pub(crate) fn computes(&self) -> bool {
        under(&self.0, "call").is_some() || under(&self.0, "choose").is_some()
    }

    /// The expression a text writes.
    ///
    /// # Errors
    ///
    /// The number of the character where it is no JSON.
    #[verus_spec(r =>
        ensures
            r matches Ok(t) ==> read_json(text@) == Some(t.formal()) && depth(t.formal()) <= DEEPEST,
            r is Err ==> (read_json(text@) matches Some(j) ==> depth(j) > DEEPEST),
    )]
    pub fn read(text: &str) -> Result<Self, usize> {
        match read_text(text) {
            Ok(of) => Ok(Self(of)),
            Err(wrong) => Err(wrong.at),
        }
    }

    /// As it is written.
    #[must_use]
    #[verus_spec(r =>
        ensures
            json(*r) == self.formal(),
            sized(*r),
    )]
    pub const fn as_json(&self) -> &Json {
        proof! { use_type_invariant(self); }
        &self.0
    }
}

/// What a function of one argument gives without one.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Absent {
    /// Nothing.
    Missing,
    /// `""`.
    Empty,
}

/// An argument, for the holes of a row.
#[verus_verify]
pub struct Given {
    /// Its value.
    pub term: Term,
    /// It as a predicate, where a row asks for one.
    pub test: Option<Predicate>,
}

/// What a hole asks for.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Hole {
    /// An argument.
    Term(usize),
    /// One as a predicate.
    Test(usize),
    /// The value of one that is a constant.
    Bare(usize),
    /// The arguments from there on.
    Rest(usize),
}

verus! {

/// The most parts an argument has that a row may write several times. A larger
/// one is written once, with a name.
pub const MOST_COPIED: usize = 24;

/// How many values stand directly in one.
pub open spec fn breadth(t: formal::Json) -> nat {
    match t {
        formal::Json::List(of) => of.len(),
        formal::Json::Object(of) => of.len(),
        _ => 0,
    }
}

/// One of them.
pub open spec fn part(t: formal::Json, i: int) -> formal::Json {
    match t {
        formal::Json::List(of) => of[i],
        formal::Json::Object(of) => of[i].1,
        _ => t,
    }
}

/// How many values a value is made of, with itself.
pub open spec fn parts(t: formal::Json) -> nat
    decreases t, breadth(t) + 1,
{
    1 + parts_to(t, breadth(t))
}

/// How many the first of those in it are made of.
pub open spec fn parts_to(t: formal::Json, n: nat) -> nat
    decreases t, n,
    when n <= breadth(t)
{
    if n == 0 {
        0
    } else {
        parts_to(t, (n - 1) as nat) + parts(part(t, n - 1))
    }
}

/// More of them are made of no fewer.
pub(crate) proof fn lemma_more(t: formal::Json, m: nat, n: nat)
    requires
        m <= n <= breadth(t),
    ensures
        parts_to(t, m) <= parts_to(t, n),
    decreases n,
{
    if m < n {
        lemma_more(t, m, (n - 1) as nat);
    }
}

/// How many holes an expression has.
pub open spec fn count(t: formal::Json) -> nat
    decreases t, breadth(t) + 1,
{
    if hole_of(t) is Some {
        1
    } else {
        count_to(t, breadth(t))
    }
}

/// How many the first of the values in it have.
pub open spec fn count_to(t: formal::Json, n: nat) -> nat
    decreases t, n,
    when n <= breadth(t)
{
    if n == 0 {
        0
    } else {
        count_to(t, (n - 1) as nat) + count(part(t, n - 1))
    }
}

/// Whether an expression has this hole.
pub open spec fn has(t: formal::Json, hole: Hole) -> bool
    decreases t, breadth(t) + 1,
{
    match hole_of(t) {
        Some(own) => own == hole,
        None => has_to(t, breadth(t), hole),
    }
}

/// Whether one of the first values in it has.
pub open spec fn has_to(t: formal::Json, n: nat, hole: Hole) -> bool
    decreases t, n,
    when n <= breadth(t)
{
    n > 0 && (has_to(t, (n - 1) as nat, hole) || has(part(t, n - 1), hole))
}

/// One more value has the holes that it has.
proof fn lemma_has_one_more(t: formal::Json, n: nat)
    requires
        n < breadth(t),
    ensures
        forall|hole: Hole|
            #![trigger has_to(t, n + 1, hole)]
            #![trigger has_to(t, n, hole)]
            #![trigger has(part(t, n as int), hole)]
            has_to(t, n + 1, hole) == (has_to(t, n, hole) || has(part(t, n as int), hole)),
{
}

/// There is something for each hole of one more value, so for all of them.
proof fn lemma_one_more_is_there(t: formal::Json, n: nat, given: Seq<Given>)
    requires
        n < breadth(t),
        forall|hole: Hole| #[trigger] has_to(t, n, hole) ==> is_there(hole, given),
        forall|hole: Hole| #[trigger] has(part(t, n as int), hole) ==> is_there(hole, given),
    ensures
        forall|hole: Hole| #[trigger] has_to(t, n + 1, hole) ==> is_there(hole, given),
{
    lemma_has_one_more(t, n);
}

/// There is something for each hole of one more value, given that for each hole
/// of that value, whatever it is written as.
proof fn lemma_next_is_there(t: formal::Json, n: nat, given: Seq<Given>, next: formal::Json)
    requires
        n < breadth(t),
        part(t, n as int) == next,
        forall|hole: Hole| #[trigger] has_to(t, n, hole) ==> is_there(hole, given),
        forall|hole: Hole| #[trigger] has(next, hole) ==> is_there(hole, given),
    ensures
        forall|hole: Hole| #[trigger] has_to(t, n + 1, hole) ==> is_there(hole, given),
{
    assert forall|hole: Hole| #[trigger] has(part(t, n as int), hole) implies is_there(
        hole,
        given,
    ) by {
        assert(has(next, hole));
    }
    lemma_one_more_is_there(t, n, given);
}

/// An expression has the holes of the values in it, or is one itself.
proof fn lemma_has(t: formal::Json)
    ensures
        hole_of(t) is None ==> forall|hole: Hole|
            #![trigger has(t, hole)]
            #![trigger has_to(t, breadth(t), hole)]
            has(t, hole) == has_to(t, breadth(t), hole),
        hole_of(t) matches Some(own) ==> forall|hole: Hole| #[trigger]
            has(t, hole) == (own == hole),
{
}

/// How many arguments there must be for a hole that names one.
pub open spec fn number(hole: Hole) -> nat {
    match hole {
        Hole::Term(n) | Hole::Test(n) | Hole::Bare(n) => (n + 1) as nat,
        Hole::Rest(_) => 0,
    }
}

/// Whether there is something for a hole.
pub open spec fn is_there(hole: Hole, given: Seq<Given>) -> bool {
    match hole {
        Hole::Term(n) => n < given.len(),
        Hole::Test(n) => n < given.len() && given[n as int].test is Some,
        Hole::Bare(n) => n < given.len() && get(given[n as int].term.formal(), "const"@) is Some,
        Hole::Rest(_) => true,
    }
}

/// Whether there is something for every hole, and a hole that reads as far as
/// the last argument.
pub open spec fn suits(t: formal::Json, given: Seq<Given>) -> bool {
    &&& forall|hole: Hole| #[trigger] has(t, hole) ==> is_there(hole, given)
    &&& given.len() == 0 || exists|hole: Hole| #[trigger]
        has(t, hole) && (hole is Rest || number(hole) >= given.len())
}

/// The hole a value is, if it is one.
pub open spec fn hole_of(j: formal::Json) -> Option<Hole> {
    match j {
        formal::Json::Object(of) => if of.len() == 1 {
            match of[0].1 {
                formal::Json::Int(n) => if 0 <= n <= i64::MAX && n < usize::MAX {
                    if of[0].0 == "arg"@ {
                        Some(Hole::Term(n as usize))
                    } else if of[0].0 == "test"@ {
                        Some(Hole::Test(n as usize))
                    } else if of[0].0 == "bare"@ {
                        Some(Hole::Bare(n as usize))
                    } else if of[0].0 == "args"@ {
                        Some(Hole::Rest(n as usize))
                    } else {
                        None
                    }
                } else {
                    None
                },
                _ => None,
            }
        } else {
            None
        },
        _ => None,
    }
}

/// What a hole for one argument is filled with, where there is something for it
/// (`is_there`).
pub open spec fn put_there(hole: Hole, given: Seq<Given>) -> formal::Json {
    match hole {
        Hole::Term(n) if n < given.len() => given[n as int].term.formal(),
        Hole::Test(n) if n < given.len() && given[n as int].test is Some => {
            given[n as int].test->0.formal()
        },
        Hole::Bare(n) if n < given.len() && get(
            given[n as int].term.formal(),
            "const"@,
        ) is Some => { get(given[n as int].term.formal(), "const"@)->0 },
        _ => formal::Json::Null,
    }
}

/// The arguments from one on.
pub open spec fn rest(given: Seq<Given>, from: int) -> Seq<formal::Json> {
    Seq::new(
        if from < given.len() {
            (given.len() - from) as nat
        } else {
            0
        },
        |i: int| given[from + i].term.formal(),
    )
}

/// A row's expression with its holes filled.
pub open spec fn filling(t: formal::Json, given: Seq<Given>) -> formal::Json
    decreases
            t,
            (if t is List {
                t->List_0.len() + 1
            } else {
                0
            }),
{
    match hole_of(t) {
        Some(hole) if !(hole is Rest) => put_there(hole, given),
        _ => match t {
            formal::Json::List(of) => formal::Json::List(filling_items(t, of.len(), given)),
            formal::Json::Object(of) => formal::Json::Object(
                Seq::new(
                    of.len(),
                    |i: int|
                        if 0 <= i < of.len() {
                            (of[i].0, filling(of[i].1, given))
                        } else {
                            (Seq::empty(), formal::Json::Null)
                        },
                ),
            ),
            _ => t,
        },
    }
}

/// The first items of a list with theirs filled.
pub open spec fn filling_items(t: formal::Json, n: nat, given: Seq<Given>) -> Seq<formal::Json>
    decreases t, n,
    when t is List && n <= t->List_0.len()
{
    if n == 0 {
        Seq::empty()
    } else {
        let item = t->List_0[n - 1];
        filling_items(t, (n - 1) as nat, given) + match hole_of(item) {
            Some(Hole::Rest(from)) => rest(given, from as int),
            _ => seq![filling(item, given)],
        }
    }
}

/// The one element of the list an argument is written in, as an argument.
pub open spec fn is_element(of: Given) -> bool {
    &&& of.term.formal() == formal::Json::Object(seq![("element"@, formal::Json::Str("it"@))])
    &&& of.test is None
}

/// The row's expression mapped over the list of its one argument.
pub open spec fn once_mapped(t: formal::Json, element: Given, term: formal::Json) -> formal::Json {
    formal::Json::Object(
        seq![
            ("call"@, formal::Json::Str("list_map"@)),
            ("args"@, formal::Json::List(seq![call_json("list"@, formal::Json::List(seq![term]))])),
            ("as"@, formal::Json::Str("it"@)),
            ("do"@, filling(t, seq![element])),
        ],
    )
}

/// A row of one argument with that written once: as the one element of a list,
/// over which the row's expression is mapped. Where the argument is missing the
/// list is empty, and the row gives what it says of that.
///
/// The expression inside is the row's own, filled with the element, so what a
/// row is proved to mean for any argument holds for it there.
pub open spec fn once(
    t: formal::Json,
    element: Given,
    term: formal::Json,
    absent: Absent,
) -> formal::Json {
    let zero = formal::Json::Object(seq![("const"@, formal::Json::Int(0))]);
    let of = call_json("get"@, formal::Json::List(seq![once_mapped(t, element, term), zero]));
    match absent {
        Absent::Missing => of,
        Absent::Empty => call_json(
            "coalesce"@,
            formal::Json::List(
                seq![of, formal::Json::Object(seq![("const"@, formal::Json::Str(""@))])],
            ),
        ),
    }
}

/// Whether a value is what a row gives for its arguments: its expression filled,
/// or with a large argument written once that would else be written several times.
pub open spec fn row_gives(
    t: Template,
    absent: Option<Absent>,
    given: Seq<Given>,
    j: formal::Json,
) -> bool {
    expression_gives(t.formal(), absent, given, j)
}

/// The same of the expression itself, as a profile writes it.
pub open spec fn expression_gives(
    t: formal::Json,
    absent: Option<Absent>,
    given: Seq<Given>,
    j: formal::Json,
) -> bool {
    if absent is Some && given.len() == 1 && parts(given[0].term.formal()) > MOST_COPIED && count(t)
        >= 2 {
        exists|element: Given|
            #![trigger is_element(element)]
            is_element(element) && suits(t, seq![element]) && j == once(
                t,
                element,
                given[0].term.formal(),
                absent->0,
            )
    } else {
        suits(t, given) && j == filling(t, given)
    }
}

} // verus!
/// The hole a value is, if it is one. A row's numbers are held in 64 bits, as
/// its reader leaves them.
#[verus_spec(r =>
    requires
        sized(*of),
    ensures
        r == hole_of(json(*of)),
)]
pub(crate) fn hole(of: &Json) -> Option<Hole> {
    proof! { lemma_json(*of); }
    let Is::Object(members) = &of.kind else {
        return None;
    };
    if members.len() != 1 {
        return None;
    }
    proof! {
        lemma_json(members@[0].1);
        assert(json(*of)->Object_0[0].1 == json(members@[0].1));
        assert(sized(members@[0].1));
    }
    let Is::Int(n) = members[0].1.kind else {
        return None;
    };
    let Ok(n) = usize::try_from(n) else {
        return None;
    };
    if n == usize::MAX {
        return None;
    }
    let name = members[0].0.as_str();
    if name == "arg" {
        Some(Hole::Term(n))
    } else if name == "test" {
        Some(Hole::Test(n))
    } else if name == "bare" {
        Some(Hole::Bare(n))
    } else if name == "args" {
        Some(Hole::Rest(n))
    } else {
        None
    }
}

/// How many values stand directly in one.
#[verus_spec(r =>
    ensures
        r == breadth(json(*of)),
)]
const fn width(of: &Json) -> usize {
    proof! { lemma_json(*of); }
    match &of.kind {
        Is::List(items) => items.len(),
        Is::Object(members) => members.len(),
        _ => 0,
    }
}

/// One of them.
#[verus_spec(r =>
    requires
        i < breadth(json(*of)),
    ensures
        json(*r) == part(json(*of), i as int),
        sized(*of) ==> sized(*r),
)]
fn child(of: &Json, i: usize) -> &Json {
    proof! { lemma_json(*of); }
    match &of.kind {
        Is::List(items) => {
            proof! { assert(json(*of)->List_0[i as int] == json(items@[i as int])); }
            &items[i]
        }
        Is::Object(members) => {
            proof! { assert(json(*of)->Object_0[i as int].1 == json(members@[i as int].1)); }
            &members[i].1
        }
        _ => of,
    }
}

/// Takes a value's parts, with itself, off what there is room for. `false` when
/// there is not enough.
#[verus_spec(r =>
    ensures
        r == (parts(json(*of)) <= *old(room)),
        r ==> *final(room) == *old(room) - parts(json(*of)),
    decreases json(*of),
)]
fn fits(of: &Json, room: &mut usize) -> bool {
    proof_decl! { let ghost t = json(*of); }
    if *room == 0 {
        return false;
    }
    *room -= 1;
    let mut i = 0;
    let n = width(of);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == json(*of),
            n == breadth(t),
            i <= n,
            *room == *old(room) - 1 - parts_to(t, i as nat),
        decreases n - i,
    ))]
    while i < n {
        proof! { lemma_more(t, (i + 1) as nat, n as nat); }
        if !fits(child(of, i), room) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a value has no more parts than so many, with itself.
#[verus_spec(r =>
    ensures
        r == (parts(json(*of)) <= most),
)]
pub(crate) fn is_small(of: &Json, most: usize) -> bool {
    let mut room = most;
    fits(of, &mut room)
}

/// A value once more, where there is room for it.
#[verus_spec(r =>
    ensures
        r matches Some(j) ==> json(j) == json(*of),
)]
fn taken(of: &Json, room: &mut usize) -> Option<Json> {
    if fits(of, room) { Some(copy(of)) } else { None }
}

/// What one hole is filled with.
#[verus_spec(r =>
    ensures
        r matches Some(j) ==> is_there(hole, given@) && json(j) == put_there(hole, given@),
)]
fn one(hole: Hole, given: &[Given], room: &mut usize) -> Option<Json> {
    match hole {
        Hole::Term(n) if n < given.len() => taken(given[n].term.draft(), room),
        Hole::Test(n) if n < given.len() => match &given[n].test {
            Some(test) => taken(test.draft(), room),
            None => None,
        },
        Hole::Bare(n) if n < given.len() => match given[n].term.as_constant() {
            Some((value, _)) => taken(value, room),
            None => None,
        },
        _ => None,
    }
}

/// Adds the arguments from one on to a list.
#[verus_spec(r =>
    ensures
        r is Some ==> listed(final(all)@)->List_0 =~= listed(old(all)@)->List_0 + rest(given@, from as int),
)]
fn splice(from: usize, given: &[Given], room: &mut usize, all: &mut Vec<Json>) -> Option<()> {
    proof_decl! { let ghost before = listed(all@)->List_0; }
    proof_decl! { let ghost of = rest(given@, from as int); }
    let mut n = from;
    proof! { assert(of.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of == rest(given@, from as int),
            from <= n,
            n <= given@.len() || n == from,
            listed(all@)->List_0 =~= before + of.take(n - from),
        decreases given@.len() - n,
    ))]
    while n < given.len() {
        proof_decl! { let ghost so_far = listed(all@)->List_0; }
        let next = taken(given[n].term.draft(), room)?;
        proof_decl! { let ghost value = json(next); }
        all.push(next);
        proof! {
            assert(listed(all@)->List_0 =~= so_far.push(value));
            assert(of.take(n + 1 - from) =~= of.take(n - from).push(of[n - from]));
        }
        n += 1;
    }
    proof! { assert(of.take(n - from) =~= of); }
    Some(())
}

/// An expression with its holes filled, where there is something for each and
/// room for it all.
#[verus_spec(r =>
    requires
        sized(*template),
    ensures
        r matches Some(j) ==> json(j) == filling(json(*template), given@),
        r is Some ==> forall|hole: Hole| #[trigger] has(json(*template), hole) ==> is_there(hole, given@),
    decreases json(*template),
)]
fn filled(template: &Json, given: &[Given], room: &mut usize) -> Option<Json> {
    proof! { lemma_json(*template); }
    proof_decl! { let ghost t = json(*template); }
    proof! { lemma_has(t); }
    match hole(template) {
        Some(Hole::Rest(_)) | None => {}
        Some(hole) => return one(hole, given, room),
    }
    if *room == 0 {
        return None;
    }
    *room -= 1;
    let kind = match &template.kind {
        Is::List(items) => {
            let mut all: Vec<Json> = Vec::with_capacity(items.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    t == json(*template),
                    t == listed(items@),
                    sized(*template),
                    template.kind == Is::List(*items),
                    i <= items@.len(),
                    listed(all@)->List_0 =~= filling_items(t, i as nat, given@),
                    forall|hole: Hole| #[trigger] has_to(t, i as nat, hole) ==> is_there(hole, given@),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof_decl! { let ghost before = listed(all@)->List_0; }
                proof! {
                    assert(t->List_0[i as int] == json(items@[i as int]));
                    assert(sized(items@[i as int]));
                    lemma_has_one_more(t, i as nat);
                    assert(part(t, i as int) == json(items@[i as int]));
                    lemma_has(part(t, i as int));
                }
                if let Some(Hole::Rest(from)) = hole(&items[i]) {
                    splice(from, given, room, &mut all)?;
                    proof! {
                        assert forall|hole: Hole| #[trigger] has_to(t, (i + 1) as nat, hole)
                            implies is_there(hole, given@) by {
                            if !has_to(t, i as nat, hole) {
                                assert(has(part(t, i as int), hole));
                                assert(hole == Hole::Rest(from));
                            }
                        }
                    }
                } else {
                    let next = filled(&items[i], given, room)?;
                    proof_decl! { let ghost value = json(next); }
                    all.push(next);
                    proof! { assert(listed(all@)->List_0 =~= before + seq![value]); }
                }
                i += 1;
            }
            Is::List(all)
        }
        Is::Object(members) => {
            let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    t == json(*template),
                    t == formal::Json::Object(members_of(members@)),
                    sized(*template),
                    template.kind == Is::Object(*members),
                    i <= members@.len(),
                    all@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ == members@[k].0@
                        && json(all@[k].1) == filling(t->Object_0[k].1, given@),
                    forall|hole: Hole| #[trigger] has_to(t, i as nat, hole) ==> is_there(hole, given@),
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                proof! {
                    assert(t->Object_0[i as int].1 == json(members@[i as int].1));
                    assert(sized(members@[i as int].1));
                    lemma_has_one_more(t, i as nat);
                    assert(part(t, i as int) == json(members@[i as int].1));
                }
                let next = filled(&members[i].1, given, room)?;
                all.push((members[i].0.clone(), next));
                proof! {
                    assert(part(t, i as int) == json(members@[i as int].1));
                    lemma_next_is_there(t, i as nat, given@, json(members@[i as int].1));
                }
                i += 1;
            }
            Is::Object(all)
        }
        _ => return Some(copy(template)),
    };
    let r = Json { at: 0, kind };
    proof! {
        lemma_json(r);
        assert(json(r) is List ==> json(r)->List_0 =~= filling(t, given@)->List_0);
        assert(json(r) is Object ==> json(r)->Object_0 =~= filling(t, given@)->Object_0);
    }
    Some(r)
}

/// What a row's expression asks for: what a caller must give.
#[verus_verify]
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Asks {
    /// The arguments it reads as predicates.
    pub tests: Vec<usize>,
    /// How many it reads by their number.
    pub least: usize,
    /// Whether it reads the rest as well.
    pub rest: bool,
}

/// What a row's expression asks for.
#[must_use]
#[verus_spec(r =>
    ensures
        forall|n: usize| #[trigger] r.tests@.contains(n) <==> has(template.formal(), Hole::Test(n)),
        forall|hole: Hole| #[trigger] has(template.formal(), hole) ==> number(hole) <= r.least,
        r.least == 0 || exists|hole: Hole| #[trigger] has(template.formal(), hole) && number(hole) == r.least,
        r.rest == exists|hole: Hole| #[trigger] has(template.formal(), hole) && hole is Rest,
)]
pub fn asks(template: &Template) -> Asks {
    proof! { use_type_invariant(template); }
    let mut of = Asks {
        tests: Vec::new(),
        least: 0,
        rest: false,
    };
    ask(&template.0, &mut of);
    of
}

/// Adds what an expression asks for to what others do.
#[verus_spec(
    requires
        sized(*template),
    ensures
        forall|n: usize| #[trigger] final(of).tests@.contains(n)
            <==> old(of).tests@.contains(n) || has(json(*template), Hole::Test(n)),
        old(of).least <= final(of).least,
        forall|hole: Hole| #[trigger] has(json(*template), hole) ==> number(hole) <= final(of).least,
        final(of).least == old(of).least
            || exists|hole: Hole| #[trigger] has(json(*template), hole) && number(hole) == final(of).least,
        final(of).rest == (old(of).rest || exists|hole: Hole| #[trigger] has(json(*template), hole) && hole is Rest),
    decreases json(*template),
)]
fn ask(template: &Json, of: &mut Asks) {
    proof_decl! { let ghost t = json(*template); }
    proof! { lemma_has(t); }
    if let Some(hole) = hole(template) {
        proof! { assert(has(t, hole)); }
        let n = match hole {
            Hole::Rest(_) => {
                of.rest = true;
                return;
            }
            Hole::Test(n) => {
                proof_decl! { let ghost before = of.tests@; }
                of.tests.push(n);
                proof! {
                    assert(of.tests@ =~= before.push(n));
                    assert forall|m: usize| #[trigger] of.tests@.contains(m)
                        <==> before.contains(m) || m == n by {
                        if before.contains(m) {
                            let k = choose|k: int| 0 <= k < before.len() && before[k] == m;
                            assert(before.push(n)[k] == m);
                        }
                        assert(before.push(n)[before.len() as int] == n);
                    }
                }
                n
            }
            Hole::Term(n) => n,
            Hole::Bare(n) => n,
        };
        if of.least <= n {
            of.least = n + 1;
        }
        return;
    }
    let mut i = 0;
    let n = width(template);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == json(*template),
            hole_of(t) is None,
            sized(*template),
            n == breadth(t),
            i <= n,
            forall|m: usize| #[trigger] of.tests@.contains(m)
                <==> old(of).tests@.contains(m) || has_to(t, i as nat, Hole::Test(m)),
            old(of).least <= of.least,
            forall|hole: Hole| #[trigger] has_to(t, i as nat, hole) ==> number(hole) <= of.least,
            of.least == old(of).least
                || exists|hole: Hole| #[trigger] has_to(t, i as nat, hole) && number(hole) == of.least,
            of.rest == (old(of).rest || exists|hole: Hole| #[trigger] has_to(t, i as nat, hole) && hole is Rest),
        decreases n - i,
    ))]
    while i < n {
        proof! { lemma_has_one_more(t, i as nat); }
        ask(child(template, i), of);
        i += 1;
    }
    proof! { assert(i == breadth(t)); }
}

/// How many holes a row's expression has.
#[verus_spec(r =>
    requires
        sized(*template),
    ensures
        r == (if count(json(*template)) < usize::MAX { count(json(*template)) } else { usize::MAX as nat }),
    decreases json(*template),
)]
pub(crate) fn holes(template: &Json) -> usize {
    proof_decl! { let ghost t = json(*template); }
    if hole(template).is_some() {
        return 1;
    }
    let mut all: usize = 0;
    let mut i = 0;
    let n = width(template);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == json(*template),
            hole_of(t) is None,
            sized(*template),
            n == breadth(t),
            i <= n,
            all == (if count_to(t, i as nat) < usize::MAX { count_to(t, i as nat) } else { usize::MAX as nat }),
        decreases n - i,
    ))]
    while i < n {
        all = all.saturating_add(holes(child(template, i)));
        i += 1;
    }
    all
}

/// Whether a row writes its arguments more often than it has them: several
/// holes for one, or, where an argument may be a list, one inside the mapping of
/// a list, which is then written again to say whether it is empty.
// unproved(no-promise): what it says is only how much is written, never what it is worth
#[cfg_attr(verus_keep_ghost, verus_verify(external_body))]
pub(crate) fn writes_again(template: &Template, args: usize, one: bool) -> bool {
    holes(&template.0) > args
        || !one
            && matches!(
                crate::form::under(&template.0, "call").map(|call| &call.kind),
                Some(Is::Str(call)) if call == "list_map"
            )
}

/// A row's expression with its holes filled. `None` where an argument it needs
/// is not given, one is given that it does not read, one is no constant where
/// that is asked for, or where the whole is too large.
#[must_use]
#[verus_spec(r =>
    ensures
        r matches Some(j) ==> suits(template.formal(), given@) && json(j) == filling(template.formal(), given@),
)]
pub fn fill(template: &Template, given: &[Given]) -> Option<Json> {
    proof! { use_type_invariant(template); }
    let asks = asks(template);
    if given.len() > asks.least && !asks.rest {
        return None;
    }
    let mut room = MOST_PARTS;
    filled(&template.0, given, &mut room)
}

/// The same for a row that says what it gives without its one argument
/// (`absent`). Where that is large and read several times it is written once
/// (`once`): conversions inside conversions would else double with each.
#[verus_spec(r =>
    ensures
        r matches Some(j) ==> row_gives(*template, absent, given@, json(j)),
)]
pub(crate) fn fill_row(
    template: &Template,
    absent: Option<Absent>,
    given: &[Given],
) -> Option<Json> {
    let Some(absent) = absent else {
        return fill(template, given);
    };
    proof! { use_type_invariant(template); }
    if given.len() != 1 || is_small(given[0].term.draft(), MOST_COPIED) || holes(&template.0) < 2 {
        return fill(template, given);
    }
    let inner = [Given {
        term: Term::element(ELEMENT),
        test: None,
    }];
    let body = fill(template, &inner)?;
    proof_decl! {
        let ghost element = inner@[0];
        let ghost term = given@[0].term.formal();
        let ghost body_is = json(body);
    }
    proof! {
        assert(inner@ =~= seq![element]);
        assert(is_element(element));
    }
    let again = given[0].term.again();
    let each = object(vec![
        ("call", text("list")),
        ("args", list(vec![again.json()])),
    ]);
    proof! {
        assert(json(each)->Object_0[1].1->List_0 =~= seq![term]);
        assert(json(each)->Object_0 =~= call_json("list"@, formal::Json::List(seq![term]))->Object_0);
    }
    proof_decl! { let ghost each_is = json(each); }
    let mapped = object(vec![
        ("call", text("list_map")),
        ("args", list(vec![each])),
        ("as", text(ELEMENT)),
        ("do", body),
    ]);
    proof! {
        assert(json(mapped)->Object_0[1].1->List_0 =~= seq![each_is]);
        assert(json(mapped)->Object_0 =~= once_mapped(template.formal(), element, term)->Object_0);
    }
    let zero = object(vec![("const", int(0))]);
    proof! { assert(json(zero)->Object_0 =~= seq![("const"@, formal::Json::Int(0))]); }
    proof_decl! { let ghost parts = seq![json(mapped), json(zero)]; }
    let of = object(vec![
        ("call", text("get")),
        ("args", list(vec![mapped, zero])),
    ]);
    proof! {
        assert(json(of)->Object_0[1].1->List_0 =~= parts);
        assert(json(of)->Object_0 =~= call_json("get"@, formal::Json::List(parts))->Object_0);
    }
    let r = match absent {
        Absent::Missing => of,
        Absent::Empty => {
            let empty = object(vec![("const", text(""))]);
            proof! { assert(json(empty)->Object_0 =~= seq![("const"@, formal::Json::Str(""@))]); }
            proof_decl! { let ghost parts = seq![json(of), json(empty)]; }
            let r = object(vec![
                ("call", text("coalesce")),
                ("args", list(vec![of, empty])),
            ]);
            proof! {
                assert(json(r)->Object_0[1].1->List_0 =~= parts);
                assert(json(r)->Object_0 =~= call_json("coalesce"@, formal::Json::List(parts))->Object_0);
            }
            r
        }
    };
    proof! { assert(json(r) == once(template.formal(), element, term, absent)); }
    Some(r)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(text: &str) -> Template {
        Template::read(text).expect("the text is JSON")
    }

    /// A row writes its arguments again where it has more holes than arguments, or where it
    /// maps a list that may be one list or a single value; one argument that is known to
    /// be a single value is written once.
    #[test]
    fn a_row_that_writes_an_argument_twice_is_told() {
        let once = row(r#"{"call": "lower", "args": [{"arg": 0}]}"#);
        let twice = row(r#"{"call": "concat", "args": [{"arg": 0}, {"arg": 0}]}"#);
        let mapped = row(
            r#"{"call": "list_map", "args": [{"arg": 0}], "as": "it", "do": {"element": "it"}}"#,
        );
        for one in [true, false] {
            assert!(!writes_again(&once, 1, one));
            assert!(writes_again(&twice, 1, one));
            assert!(!writes_again(&twice, 2, one));
        }
        // A list's mapping is written again for the empty list, where an argument may be one.
        assert!(!writes_again(&mapped, 1, true));
        assert!(writes_again(&mapped, 1, false));
        // Another call under `call` is not a mapping.
        let other = row(r#"{"call": "list", "args": [{"arg": 0}]}"#);
        assert!(!writes_again(&other, 1, false));
    }
}
