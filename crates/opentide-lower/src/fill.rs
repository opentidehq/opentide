//! The holes of a profile's row ([`crate::profile`]): `{"arg": n}`, an argument;
//! `{"args": n}` in a list, the arguments from there on; `{"test": n}` alone, an
//! argument as a predicate; and `{"bare": n}`, the value of an argument that
//! must be a constant.
//!
//! What is proved: a row that is filled is the row with each argument where it
//! asks for it, and everything else as it is written (`filling`).

use opentide_mir::{Kind as Is, read_text};
#[cfg(verus_keep_ghost)]
use opentide_mir::{json, sized};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::read_json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use serde::Deserialize;
use vstd::prelude::*;

use crate::form::{Json, Predicate, Term, Value as _, copy, int, list, object, text};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, lemma_json, listed, members_of};

/// The most parts one expression may have: a function whose row names an
/// argument twice doubles it, and thirty of them nested would not fit a
/// machine. What is larger is a box.
#[verus_verify]
const MOST_PARTS: usize = 50_000;

/// The largest argument that a row may write several times. A larger one is
/// written once, with a name.
#[verus_verify]
const MOST_COPIED: usize = 24;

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
    /// The expression a text writes.
    ///
    /// # Errors
    ///
    /// The number of the character where it is no JSON.
    #[verus_spec(r =>
        ensures
            r matches Ok(t) ==> read_json(text@) == Some(t.formal()),
    )]
    pub fn read(text: &str) -> Result<Self, usize> {
        match read_text(text) {
            Ok(of) => Ok(Self(of)),
            Err(at) => Err(at),
        }
    }

    /// As it is written.
    #[must_use]
    #[verus_spec(r =>
        ensures
            json(*r) == self.formal(),
    )]
    pub const fn as_json(&self) -> &Json {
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

/// The hole a value is, if it is one.
pub open spec fn hole_of(j: formal::Json) -> Option<Hole> {
    match j {
        formal::Json::Object(of) => if of.len() == 1 {
            match of[0].1 {
                formal::Json::Int(n) => if 0 <= n <= i64::MAX && n <= usize::MAX {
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

/// What a hole for one argument is filled with. An argument that is not there is
/// `null`, which nothing is read from.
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

/// Whether a value is what a row gives for its arguments.
pub open spec fn row_gives(
    t: Template,
    absent: Option<Absent>,
    given: Seq<Given>,
    j: formal::Json,
) -> bool {
    j == filling(t.formal(), given) || (absent matches Some(absent) && given.len() == 1 && exists|
        element: Given,
    |
        #![trigger once(t.formal(), element, given[0].term.formal(), absent)]
        is_element(element) && j == once(t.formal(), element, given[0].term.formal(), absent))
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
fn hole(of: &Json) -> Option<Hole> {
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

/// Takes a value's parts, with itself, off what there is room for. `false` when
/// there is not enough.
#[verus_spec(
    decreases json(*of),
)]
fn fits(of: &Json, room: &mut usize) -> bool {
    proof! { lemma_json(*of); }
    if *room == 0 {
        return false;
    }
    *room -= 1;
    match &of.kind {
        Is::List(items) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == listed(items@),
                    i <= items@.len(),
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof! { assert(json(*of)->List_0[i as int] == json(items@[i as int])); }
                if !fits(&items[i], room) {
                    return false;
                }
                i += 1;
            }
        }
        Is::Object(members) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    json(*of) == formal::Json::Object(members_of(members@)),
                    i <= members@.len(),
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                proof! { assert(json(*of)->Object_0[i as int].1 == json(members@[i as int].1)); }
                if !fits(&members[i].1, room) {
                    return false;
                }
                i += 1;
            }
        }
        _ => {}
    }
    true
}

/// Whether a value has no more parts than so many, with itself.
#[verus_spec]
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
        r matches Some(j) ==> json(j) == put_there(hole, given@),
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

#[verus_spec(r =>
    requires
        sized(*template),
    ensures
        r matches Some(j) ==> json(j) == filling(json(*template), given@),
    decreases json(*template),
)]
fn filled(template: &Json, given: &[Given], room: &mut usize) -> Option<Json> {
    proof! { lemma_json(*template); }
    proof_decl! { let ghost t = json(*template); }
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
                decreases items@.len() - i,
            ))]
            while i < items.len() {
                proof_decl! { let ghost before = listed(all@)->List_0; }
                proof! {
                    assert(t->List_0[i as int] == json(items@[i as int]));
                    assert(sized(items@[i as int]));
                }
                if let Some(Hole::Rest(from)) = hole(&items[i]) {
                    splice(from, given, room, &mut all)?;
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
                decreases members@.len() - i,
            ))]
            while i < members.len() {
                proof! {
                    assert(t->Object_0[i as int].1 == json(members@[i as int].1));
                    assert(sized(members@[i as int].1));
                }
                let next = filled(&members[i].1, given, room)?;
                all.push((members[i].0.clone(), next));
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

/// The largest argument a row reads as a predicate or as a value, and whether it
/// reads all: what a caller must give.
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
// unproved(no-promise): what it finds only decides whether a row is filled
#[verus_verify(external_body)]
#[verus_spec]
pub fn asks(template: &Template) -> Asks {
    let mut of = Asks::default();
    ask(&template.0, &mut of);
    of
}

// unproved(no-promise): as `asks`
fn ask(template: &Json, of: &mut Asks) {
    match hole(template) {
        Some(Hole::Term(n) | Hole::Bare(n)) => of.least = of.least.max(n + 1),
        Some(Hole::Test(n)) => {
            of.least = of.least.max(n + 1);
            of.tests.push(n);
        }
        Some(Hole::Rest(_)) => of.rest = true,
        None => match &template.kind {
            Is::List(items) => items.iter().for_each(|item| ask(item, of)),
            Is::Object(members) => members.iter().for_each(|(_, item)| ask(item, of)),
            _ => {}
        },
    }
}

/// How many holes a row's expression has.
// unproved(no-promise): it only decides whether an argument is written once
#[verus_verify(external_body)]
#[verus_spec]
pub(crate) fn holes(template: &Json) -> usize {
    match (hole(template), &template.kind) {
        (Some(_), _) => 1,
        (None, Is::List(items)) => items.iter().map(holes).sum(),
        (None, Is::Object(members)) => members.iter().map(|(_, item)| holes(item)).sum(),
        _ => 0,
    }
}

/// A row's expression with its holes filled. `None` where an argument it needs
/// is not given, one is given that it does not read, one is no constant where
/// that is asked for, or where the whole is too large.
#[must_use]
#[verus_spec(r =>
    ensures
        r matches Some(j) ==> json(j) == filling(template.formal(), given@),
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
    proof! { assert(inner@ =~= seq![element]); }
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
