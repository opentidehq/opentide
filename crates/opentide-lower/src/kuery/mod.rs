//! Kibana's query language: what `opentide-kuery` reads as a module.
//!
//! Kibana translates a clause to a query of the index, by the type its data view
//! has for the field, and the index answers it by the field's mapping. A clause is
//! true or false for every document.
//!
//! What it all means is the profile, `data/catalogs/kuery/mir/`.
//!
//! What is proved: the module of a query (`lower`) gives an event of the indices
//! exactly when the query holds for it, as `meaning` defines that, for every query,
//! event and answer of the index, where the module is as drafted
//! (`Lowered::as_drafted`): a query nested deeper than a module can be is one box.
//! A query within another language's (`held`) is true or false exactly as it
//! holds. `docs/internal/proofs.md` lists what they trust.

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_kuery::reading::{self, Literal as Written, Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::member;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, listed};
use vstd::prelude::*;

use crate::eql::value::{Literal, Reading, unread};
use crate::esql::value::{Ty, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Plan, Predicate, Term, Unknown};
use crate::index::{Order, Val, any_of, equal, negated, ordered, pure, pure_of_event};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Stands, all_stand, itself, sign_of, stands};
use crate::lucene::{empty, is_wildcard, many_digits};
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, dressed, each, each_says, lemma_dressed, module_says, opens, plainly, says,
    says_function, says_plan, says_term, terms_say,
};
use crate::pattern;
#[cfg(verus_keep_ghost)]
use crate::pattern::{is_like, views};
use crate::profile::Profile;
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    as_known, comes_to, lemma_literal_comes, lemma_only_tells, lemma_settle_exact, may_be, only,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, answer, asks, box_of, each_worth, gives, kept, lemma_all_tells, lemma_any_tells,
    lemma_asks_worth, lemma_box_of, lemma_box_of_event, lemma_filter_tells, lemma_get_gives,
    lemma_get_named, lemma_literal_tells, lemma_not_tells, lemma_one_of_tells, lemma_open_tells,
    lemma_plain_gives, lemma_present_tells, lemma_settle_tells, lemma_settled_gives,
    lemma_some_tells, lemma_text_worth, lemma_truth_tells, of_event, one_of, says_so, second,
    tells, there, true_when, worth,
};
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Clock};

#[cfg(verus_keep_ghost)]
pub mod meaning;
pub(crate) mod words;
#[cfg(verus_keep_ghost)]
use meaning::{
    Asked, Hold, answered_nested, anything, element, elements, event, event_says, flat, found,
    full, has, holds, index_says, is_read, keys, kind, lemma_and, lemma_flat_all, lemma_flat_any,
    linked, literal_of, one_field, shown as shows, stands_for, undecided, under_keys, upto,
    value_of, worded,
};

pub use opentide_kuery::reading::Reader;

static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[opentide_dataset::text!(
        "data/catalogs/kuery/mir/answers.toml"
    )])
    .unwrap_or_else(|wrong| unreachable!("a test reads the profile: {wrong}"))
});

/// What the language means.
// unproved(library): std reads a profile when it is first asked for
#[must_use]
#[verus_verify(external_body)]
pub fn profile() -> &'static Profile {
    &PROFILE
}

/// What a query is read in.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, Default)]
pub struct Context<'c> {
    /// The indices it reads; `events` when nobody says.
    pub indices: &'c [&'c str],
    /// Who reads it: Kibana, or Elasticsearch for `KQL("…")`.
    pub reader: Reader,
}

/// A query as a module: the events of its indices that it holds for.
///
/// # Errors
///
/// When it does not parse.
#[verus_spec(r =>
    ensures
        // It refuses only a text that does not parse or is too long.
        r matches Err(why) ==> tree_of(source@, context.reader) is None || why is Long,
        tree_of(source@, context.reader) is None ==> r is Err,
        tree_of(source@, context.reader) matches Some(part) ==> {
            &&& source.len() > i32::MAX ==> r == Err::<Lowered, Refused>(Refused::Long)
            &&& r matches Ok(it) ==> it.as_drafted ==> {
                &&& it.module@.plans.dom().contains("main"@)
                &&& keeps(it.module@.plans["main"@], context, match part {
                    Some(part) => Some(&part),
                    None => None,
                })
            }
        },
)]
pub fn lower(source: &str, context: Context<'_>) -> Result<Lowered, Refused> {
    let part = parsed(source, context.reader)?;
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let mut s = Session::new(profile(), source);
    if !context.indices.is_empty() {
        s.used("index".to_owned());
    }
    if let Some(part) = &part {
        connectives(&mut s, part);
    }
    alerting(s, context, part.as_ref())
}

/// The tree of a text: `None` where it has no clause.
// unproved(library): `opentide_kuery::reading` reads a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(part) => tree_of(source@, reader) == Some(part),
            Err(_) => tree_of(source@, reader) is None,
        },
)]
fn parsed(source: &str, reader: Reader) -> Result<Option<Part>, Refused> {
    reading::read(source, reader).map_err(|unread| Refused::Syntax(Some(unread.at), unread.says))
}

/// The module of a query that is read: the events of its indices that it holds
/// for.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok(it) ==> it.as_drafted && s.named().len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& keeps(it.module@.plans["main"@], context, part)
        },
)]
fn alerting(s: Session<'_>, context: Context<'_>, part: Option<&Part>) -> Result<Lowered, Refused> {
    let lower = Lower {
        s: &s,
        at: None,
        ecs: !context.indices.is_empty() && indices_are_ecs(context.indices),
        reader: context.reader,
    };
    let names = sources(context.indices);
    let plan = lower.alerts(&names, part);
    proof_decl! { let ghost (named, main) = (s.named(), plan.formal()); }
    let r = s.finish(plan);
    proof! {
        assert(lower.within(context, names@));
        if r is Ok && r->Ok_0.as_drafted && named.len() == 0 {
            let it = r->Ok_0;
            assert(named.push(("main"@, main)) =~= seq![("main"@, main)]);
            lemma_member_of_one("main"@, main);
            assert(module_says(it.module@, seq![("main"@, main)]));
            assert(it.module@.plans.dom().contains("main"@));
            assert(says_plan(main, it.module@.plans["main"@]));
        }
    }
    r
}

/// The names of the sources that some indices are: `events` when nobody says.
#[verus_spec(r =>
    ensures
        views(r@) == meaning::sources(indices@),
)]
pub(crate) fn sources(indices: &[&str]) -> Vec<String> {
    if indices.is_empty() {
        let all = vec!["events".to_owned()];
        proof! { assert(views(all@) =~= seq!["events"@]); }
        return all;
    }
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= indices.len(),
            views(all@) =~= meaning::sources(indices@).take(i as int),
            indices@.len() > 0,
        decreases indices.len() - i
    ))]
    while i < indices.len() {
        proof_decl! { let ghost before = views(all@); }
        let name = indices[i].to_owned();
        proof_decl! { let ghost one = name@; }
        all.push(name);
        proof! {
            assert(views(all@) =~= before.push(one));
            assert(meaning::sources(indices@).take(i + 1) =~= meaning::sources(indices@).take(i as int).push(indices@[i as int]@));
        }
        i += 1;
    }
    proof! { assert(meaning::sources(indices@).take(indices@.len() as int) =~= meaning::sources(indices@)); }
    all
}

/// Whether indices hold documents of ECS, by their names.
// unproved(vendor): the names are Elastic's
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::hold_ecs(indices@),
)]
pub(crate) fn indices_are_ecs(indices: &[&str]) -> bool {
    opentide_ecs::indices_are_ecs(indices)
}

/// A query within a query of another language, which Elasticsearch reads: whether
/// an event meets it. `None` where it does not parse.
///
/// `call` is the place of what holds it, and `body` where its text begins, where
/// the other query writes that as it is.
#[verus_spec(r =>
    ensures
        final(s).named() == old(s).named(),
        r is None <==> tree_of(source@, Reader::Elasticsearch) is None,
        r matches Some(of) ==> forall|w: World, at: Scope|
            #![trigger may_be(w, of, at, only(as_known(found_by(asked_of(w, Reader::Elasticsearch, ecs, at.row), tree_of(source@, Reader::Elasticsearch)->0))))]
            admits(w.module, w.env) ==> may_be(w, of, at, only(as_known(found_by(asked_of(w, Reader::Elasticsearch, ecs, at.row), tree_of(source@, Reader::Elasticsearch)->0)))),
)]
pub fn held(
    s: &mut Session<'_>,
    source: &str,
    call: ByteSpan,
    body: Option<usize>,
    ecs: bool,
) -> Option<Predicate> {
    let Ok(part) = parsed(source, Reader::Elasticsearch) else {
        return None;
    };
    proof_decl! { let ghost read = part; }
    let Some(mut part) = part else {
        let r = Predicate::literal(Truth::True);
        proof! {
            assert forall|w: World, at: Scope| #![trigger may_be(w, r, at, only(as_known(found_by(asked_of(w, Reader::Elasticsearch, ecs, at.row), read))))]
                admits(w.module, w.env) implies may_be(w, r, at, only(as_known(found_by(asked_of(w, Reader::Elasticsearch, ecs, at.row), read)))) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, only(as_known(true))) by {
                    lemma_literal_comes(w, Truth::True, at);
                }
            }
        }
        return Some(r);
    };
    proof_decl! { let ghost first = part; }
    proof! { lemma_same_itself(part); }
    if let Some(body) = body {
        part = moved(part, body);
        connectives(s, &part);
    }
    let r = met(s, &part, call, body.is_some(), ecs);
    proof! {
        lemma_same_holds(first, part);
        assert forall|w: World, at: Scope| #![trigger may_be(w, r, at, only(as_known(found_by(asked_of(w, Reader::Elasticsearch, ecs, at.row), read))))]
            admits(w.module, w.env) implies may_be(w, r, at, only(as_known(found_by(asked_of(w, Reader::Elasticsearch, ecs, at.row), read)))) by {
            let q = asked_of(w, Reader::Elasticsearch, ecs, at.row);
            assert(holds(q, first) == holds(q, part));
            assert(may_be(w, r, at, only(as_known(holds(q, part)))));
        }
    }
    Some(r)
}

/// Whether an event meets a query that Elasticsearch reads. `placed` says whether
/// its parts have places of their own.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope|
            #![trigger may_be(w, r, at, only(as_known(holds(asked_of(w, Reader::Elasticsearch, ecs, at.row), *part))))]
            admits(w.module, w.env) ==> may_be(w, r, at, only(as_known(holds(asked_of(w, Reader::Elasticsearch, ecs, at.row), *part)))),
        forall|w: World, at: Scope, p: means::Predicate|
            #![trigger says(r.formal(), p), tells(w, p, at, holds(asked_of(w, Reader::Elasticsearch, ecs, at.row), *part))]
            admits(w.module, w.env) && says(r.formal(), p) ==> tells(w, p, at, holds(asked_of(w, Reader::Elasticsearch, ecs, at.row), *part)),
)]
fn met(s: &Session<'_>, part: &Part, call: ByteSpan, placed: bool, ecs: bool) -> Predicate {
    let lower = Lower {
        s,
        at: if placed { None } else { Some(call) },
        ecs,
        reader: Reader::Elasticsearch,
    };
    let of = lower.clause(part, None);
    let settled = Predicate::settle(of);
    // The call and what it holds are two parts, each at its own place.
    let r = settled.at(s.place(call), s.via());
    proof! {
        assert forall|w: World, at: Scope| #![trigger may_be(w, r, at, only(as_known(holds(asked_of(w, Reader::Elasticsearch, ecs, at.row), *part))))]
            admits(w.module, w.env) implies may_be(w, r, at, only(as_known(holds(asked_of(w, Reader::Elasticsearch, ecs, at.row), *part)))) by {
            let q = asked_of(w, Reader::Elasticsearch, ecs, at.row);
            assert(lower.fits(None, q, w, at));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, only(as_known(holds(q, *part)))) by {
                lemma_dressed(r.formal(), settled.formal(), p);
                let own = *p->Settle_0;
                assert(says(of.formal(), own));
                lemma_settle_exact(w, own, at, holds(q, *part));
            }
        }
        assert forall|w: World, at: Scope, p: means::Predicate|
            #![trigger says(r.formal(), p), tells(w, p, at, holds(asked_of(w, Reader::Elasticsearch, ecs, at.row), *part))]
            admits(w.module, w.env) && says(r.formal(), p) implies tells(w, p, at, holds(asked_of(w, Reader::Elasticsearch, ecs, at.row), *part)) by {
            let q = asked_of(w, Reader::Elasticsearch, ecs, at.row);
            assert(may_be(w, r, at, only(as_known(holds(q, *part)))));
            lemma_only_tells(w, p, at, as_known(holds(q, *part)));
        }
    }
    r
}

verus! {

/// What `opentide_kuery::reading` reads a text as: `None` where it does not parse,
/// and `Some(None)` where it has no clause.
pub uninterp spec fn tree_of(source: Seq<char>, reader: Reader) -> Option<Option<Part>>;

/// Whether an event meets a query within another: every one meets one without a
/// clause.
pub closed spec fn found_by(q: Asked, of: Option<Part>) -> bool {
    match of {
        Some(part) => holds(q, part),
        None => true,
    }
}

/// Whether two trees differ in the places of their parts alone.
pub closed spec fn same_says(a: Part, b: Part) -> bool
    decreases a,
{
    match (a.says, b.says) {
        (Says::Or(x), Says::Or(y)) => x@.len() == y@.len() && forall|i: int|
            0 <= i < x@.len() ==> same_says(#[trigger] x@[i], y@[i]),
        (Says::And(x), Says::And(y)) => x@.len() == y@.len() && forall|i: int|
            0 <= i < x@.len() ==> same_says(#[trigger] x@[i], y@[i]),
        (Says::Not(x), Says::Not(y)) => same_says(*x, *y),
        (Says::Nested(p, x), Says::Nested(q, y)) => p == q && same_says(*x, *y),
        (Says::Range(..), _) | (Says::Value(..), _) => a.says == b.says,
        _ => false,
    }
}

/// A tree says what it says.
proof fn lemma_same_itself(a: Part)
    ensures
        same_says(a, a),
    decreases a,
{
    match a.says {
        Says::Or(x) | Says::And(x) => {
            assert forall|i: int| 0 <= i < x@.len() implies same_says(#[trigger] x@[i], x@[i]) by {
                lemma_same_itself(x@[i]);
            }
        },
        Says::Not(x) | Says::Nested(_, x) => {
            lemma_same_itself(*x);
        },
        Says::Range(..) | Says::Value(..) => {},
    }
}

/// The places of a query's parts change nothing of what holds.
proof fn lemma_same_holds(a: Part, b: Part)
    requires
        same_says(a, b),
    ensures
        forall|q: Asked| #[trigger] holds(q, a) == holds(q, b),
    decreases a,
{
    assert forall|q: Asked| #[trigger] holds(q, a) == holds(q, b) by {
        match (a.says, b.says) {
            (Says::Or(x), Says::Or(y)) => {
                assert forall|i: int| 0 <= i < x@.len() implies holds(q, #[trigger] x@[i]) == holds(
                    q,
                    y@[i],
                ) by {
                    lemma_same_holds(x@[i], y@[i]);
                }
                if holds(q, a) {
                    let i = choose|i: int| 0 <= i < x@.len() && holds(q, #[trigger] x@[i]);
                    assert(holds(q, y@[i]));
                }
                if holds(q, b) {
                    let i = choose|i: int| 0 <= i < y@.len() && holds(q, #[trigger] y@[i]);
                    assert(holds(q, x@[i]));
                }
            },
            (Says::And(x), Says::And(y)) => {
                lemma_and(q, a);
                lemma_and(q, b);
                assert forall|i: int| 0 <= i < x@.len() implies holds(q, #[trigger] x@[i]) == holds(
                    q,
                    y@[i],
                ) by {
                    lemma_same_holds(x@[i], y@[i]);
                }
                if forall|i: int| 0 <= i < x@.len() ==> holds(q, #[trigger] x@[i]) {
                    assert forall|i: int| 0 <= i < y@.len() implies holds(q, #[trigger] y@[i]) by {
                        assert(holds(q, x@[i]));
                    }
                }
                if forall|i: int| 0 <= i < y@.len() ==> holds(q, #[trigger] y@[i]) {
                    assert forall|i: int| 0 <= i < x@.len() implies holds(q, #[trigger] x@[i]) by {
                        assert(holds(q, y@[i]));
                    }
                }
            },
            (Says::Not(x), Says::Not(y)) => {
                lemma_same_holds(*x, *y);
                assert(holds(q, *x) == holds(q, *y));
            },
            (Says::Nested(path, x), Says::Nested(_, y)) => {
                lemma_same_holds(*x, *y);
                assert(holds(q, *x) == holds(q, *y));
                if let Some(name) = one_field(q.reader, path) {
                    let all = elements(value_of(q, name));
                    if holds(q, a) {
                        let i = choose|i: int|
                            0 <= i < all.len() && holds(
                                Asked { of: #[trigger] all[i], path: Some(full(q, name)), ..q },
                                *x,
                            );
                        let one = Asked { of: all[i], path: Some(full(q, name)), ..q };
                        assert(holds(one, *x));
                        assert(holds(one, *y));
                    }
                    if holds(q, b) {
                        let i = choose|i: int|
                            0 <= i < all.len() && holds(
                                Asked { of: #[trigger] all[i], path: Some(full(q, name)), ..q },
                                *y,
                            );
                        let one = Asked { of: all[i], path: Some(full(q, name)), ..q };
                        assert(holds(one, *x) == holds(one, *y));
                        assert(holds(one, *x));
                    }
                }
            },
            _ => {},
        }
    }
}

/// Whether a part is within another, so that a walk that goes to it ends.
spec fn inside(whole: Part, part: Part) -> bool {
    is_smaller_than_lexicographic((part,), (whole,))
}

/// An element of a list is within it.
proof fn lemma_element(of: Vec<Part>, i: int)
    requires
        0 <= i < of@.len(),
    ensures
        is_smaller_than_lexicographic((of@[i],), (of,)),
{
}

/// What a query is asked of where a module reads a row of its indices.
pub closed spec fn asked_of(w: World, reader: Reader, ecs: bool, row: Record) -> Asked {
    Asked {
        env: w.env,
        own: w.module.tokenizers,
        reader,
        ecs,
        now: w.run.now,
        row,
        of: Value::Map(row),
        path: None,
    }
}

/// Whether a plan gives, in every run, the events of a query's indices that the
/// query holds for, in their order: all of them where it is empty. It stops only
/// where the reading of the indices does.
pub closed spec fn keeps(p: means::Plan, context: Context<'_>, part: Option<&Part>) -> bool {
    let ecs = context.indices@.len() > 0 && meaning::hold_ecs(context.indices@);
    match part {
        None => reads_all(p, meaning::sources(context.indices@)),
        Some(part) => p matches means::Plan::Filter { input, .. } && reads_all(
            *input,
            meaning::sources(context.indices@),
        ) && forall|w: World, at: Scope|
            admits(w.module, w.env) ==> #[trigger] table(w, p, at) == match table(
                w,
                *input,
                at.part(0),
            ) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok::<Table, Stop>(
                    kept(rows, |row: Record| holds(asked_of(w, context.reader, ecs, row), *part)),
                ),
            },
    }
}

/// One plan is found by its name.
pub(crate) proof fn lemma_member_of_one(name: Seq<char>, of: formal::Json)
    ensures
        member(seq![(name, of)], name) == Some(of),
{
    reveal_with_fuel(member, 2);
}

} // verus!
/// Moves every place of a query to where its text begins in another.
#[verus_spec(r =>
    ensures
        same_says(part, r),
    decreases part,
)]
fn moved(part: Part, by: usize) -> Part {
    let at = ByteSpan {
        start: part.at.start.saturating_add(by),
        end: part.at.end.saturating_add(by),
    };
    let says = match part.says {
        Says::Or(of) => Says::Or(all_moved(of, by)),
        Says::And(of) => Says::And(all_moved(of, by)),
        Says::Not(of) => Says::Not(Box::new(moved(*of, by))),
        Says::Nested(path, of) => Says::Nested(path, Box::new(moved(*of, by))),
        Says::Range(name, order, value) => Says::Range(name, order, value),
        Says::Value(name, value) => Says::Value(name, value),
    };
    Part { at, says }
}

/// The same of each of some.
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|i: int| 0 <= i < of@.len() ==> same_says(#[trigger] of@[i], r@[i]),
    decreases of,
)]
fn all_moved(of: Vec<Part>, by: usize) -> Vec<Part> {
    let mut all = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < all@.len() ==> same_says(#[trigger] of@[i], all@[i]),
    ))]
    for part in of {
        proof! { lemma_element(of, iter.index() as int); }
        all.push(moved(part, by));
    }
    all
}

/// The parts of a chain of one connective, whatever its parentheses: each is
/// within the part, or is the part where that is no such chain.
#[verus_spec(
    ensures
        old(out)@.len() <= final(out)@.len(),
        forall|i: int| 0 <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
        forall|i: int| old(out)@.len() <= i < final(out)@.len() ==> if linked(*part, all) is Some {
            inside(*part, *(#[trigger] final(out)@[i]))
        } else {
            *final(out)@[i] == *part
        },
    decreases *part,
)]
fn chain<'p>(part: &'p Part, all: bool, out: &mut Vec<&'p Part>) {
    let of = match &part.says {
        Says::And(of) if all => of,
        Says::Or(of) if !all => of,
        _ => {
            out.push(part);
            return;
        }
    };
    proof_decl! { let ghost first = out@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@.map_values(|p: Part| &p),
            linked(*part, all) == Some(*of),
            first.len() <= out@.len(),
            forall|i: int| 0 <= i < first.len() ==> #[trigger] out@[i] == first[i],
            forall|i: int| first.len() <= i < out@.len() ==> inside(*part, *(#[trigger] out@[i])),
    ))]
    for below in of {
        proof! {
            lemma_element(*of, iter.index() as int);
            assert(*below == of@[iter.index() as int]);
        }
        chain(below, all, out);
    }
}

#[verus_spec(r =>
    ensures
        linked(*part, all) is Some ==> forall|i: int| 0 <= i < r@.len() ==> inside(*part, *(#[trigger] r@[i])),
)]
fn parts(part: &Part, all: bool) -> Vec<&Part> {
    let mut out = Vec::new();
    chain(part, all, &mut out);
    out
}

/// Tells the session of every connective in a query.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
    decreases *part,
)]
fn connectives(s: &mut Session<'_>, part: &Part) {
    let (what, of) = match &part.says {
        Says::And(_) => (Connective::All, parts(part, true)),
        Says::Or(_) => (Connective::Any, parts(part, false)),
        Says::Not(of) => (Connective::Not, vec![&**of]),
        Says::Nested(_, of) => return connectives(s, of),
        Says::Range(..) | Says::Value(..) => return,
    };
    proof! {
        assert forall|i: int| 0 <= i < of@.len() implies inside(*part, *(#[trigger] of@[i])) by {}
    }
    let mut places: Vec<ByteSpan> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec())]
    for one in &of {
        places.push(one.at);
    }
    s.connective(part.at, what, &places);
    proof_decl! { let ghost named = s.named(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            s.named() == named,
            forall|i: int| 0 <= i < iter.seq().len() ==> inside(*part, *(#[trigger] iter.seq()[i])),
    ))]
    for below in of {
        connectives(s, below);
    }
}

/// The element of a nested field that a clause is asked of.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
struct Within<'p> {
    /// The path of the field.
    path: &'p str,
    /// The name of its element.
    element: &'p str,
    /// How many of them this one is in, itself too.
    depth: usize,
}

/// What a mapping makes of a clause.
#[verus_verify]
pub enum Mapped {
    /// Compared as a value: the type, and whether a pattern of it is read as
    /// words, each a pattern of the whole value.
    Value(Ty, bool),
    /// Cut into words.
    Words,
    /// A number that the index rounds.
    Rounded,
    /// Several fields, or one this lowering does not read.
    Other,
    /// Nobody says.
    Unknown,
}

/// A field that a clause names.
#[verus_verify]
struct Field {
    /// Its value.
    of: Term,
    /// Its whole name.
    name: String,
    /// How it is mapped.
    mapped: Mapped,
}

#[verus_verify]
impl Field {
    /// It beside a literal of a type.
    #[verus_spec(r =>
        ensures
            r.term.formal() == self.of.formal(),
            r.ty == ty,
    )]
    fn val(&self, ty: Ty) -> Val {
        Val::new(self.of.again(), ty)
    }
}

#[verus_verify]
struct Lower<'l, 'q> {
    s: &'l Session<'q>,
    /// The one place of all its parts, where they have none of their own.
    at: Option<ByteSpan>,
    /// Whether every index holds documents of ECS.
    ecs: bool,
    reader: Reader,
}

verus! {

/// The whole name of a field, for its mapping.
spec fn whole_name(within: Option<Within<'_>>, name: Seq<char>) -> Seq<char> {
    match within {
        Some(one) => one.path@ + seq!['.'] + name,
        None => name,
    }
}

/// Whether a term is what an element has under some keys, one in the other.
spec fn digs(of: Term, element: Seq<char>, keys: Seq<Seq<char>>) -> bool {
    forall|w: World, at: Scope, v: Value, x: means::Term|
        #![trigger gives(w, means::Term::Element(element), at, v), says_term(of.formal(), x)]
        gives(w, means::Term::Element(element), at, v) && says_term(of.formal(), x) ==> gives(
            w,
            x,
            at,
            under_keys(v, keys),
        )
}

/// One key further.
proof fn lemma_digs(
    of: Term,
    key: Term,
    r: Term,
    element: Seq<char>,
    keys: Seq<Seq<char>>,
    last: Seq<char>,
)
    requires
        digs(of, element, keys),
        forall|x: means::Term| #[trigger]
            says_term(key.formal(), x) ==> x == means::Term::Const(Value::Str(last)),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of, key]),
                xs,
            ) && says_function(call_json("get"@, each(seq![of, key])), f)),
    ensures
        digs(r, element, keys.push(last)),
{
    assert forall|w: World, at: Scope, v: Value, x: means::Term|
        #![trigger gives(w, means::Term::Element(element), at, v), says_term(r.formal(), x)]
        gives(w, means::Term::Element(element), at, v) && says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        under_keys(v, keys.push(last)),
    ) by {
        let (f, xs) = (x->Call_0, x->Call_1);
        lemma_get_named(each(seq![of, key]), f);
        let all = each(seq![of, key])->List_0;
        assert(all[0] == of.formal() && all[1] == key.formal());
        assert(says_term(all[0], xs[0]) && says_term(all[1], xs[1]));
        lemma_plain_gives(w, xs[1], at, Value::Str(last));
        lemma_get_gives(w, xs, false, at, under_keys(v, keys), last);
        assert(keys.push(last).drop_last() =~= keys);
    }
}

} // verus!
/// The keys of a name, which are between its dots.
#[verus_spec(r =>
    ensures
        views(r@) == keys(name@),
)]
fn split(name: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut now = String::new();
    proof! { assert(views(out@).push(now@) =~= keys(name@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == name@,
            views(out@).push(now@) == keys(name@.take(iter.index() as int)),
    ))]
    for c in name.chars() {
        proof_decl! { let ghost (all, last, n) = (views(out@), now@, iter.index() as int); }
        proof! {
            assert(name@.take(n + 1).drop_last() =~= name@.take(n));
            assert(all.push(last).drop_last() =~= all);
        }
        if c == '.' {
            out.push(now);
            now = String::new();
            proof! {
                assert(views(out@) =~= all.push(last));
                assert(now@ =~= Seq::empty());
            }
        } else {
            now.push(c);
        }
    }
    proof! { assert(name@.take(name@.len() as int) =~= name@); }
    proof_decl! { let ghost (all, last) = (views(out@), now@); }
    out.push(now);
    proof! { assert(views(out@) =~= all.push(last)); }
    out
}

/// Whether a term has a value.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, there(v)),
)]
pub(crate) fn is_there(of: &Term) -> Predicate {
    let r = Predicate::present(of.again());
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, there(v)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, there(v)) by {
                lemma_present_tells(w, p->Present_0, at, v);
            }
        }
    }
    r
}

/// Why a value is open: a choice for each field.
#[verus_spec(r =>
    ensures
        r.name() == undecided(name@, field@),
)]
fn unknown(name: &str, field: &str) -> Unknown {
    let mut id = "kuery:".to_owned();
    id.push_str(name);
    id.push(':');
    id.push_str(field);
    proof! {
        reveal_strlit(":");
        assert(id@ =~= undecided(name@, field@));
    }
    Unknown::new(&id, &because(name))
}

/// What the profile says of it.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(name: &str) -> String {
    profile().unknown(name).reason
}

verus! {

/// One of two tells what the one that the environment takes tells.
proof fn lemma_either(
    w: World,
    r: Predicate,
    at: Scope,
    why: Unknown,
    a: Predicate,
    b: Predicate,
    one: bool,
    other: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                a.formal(),
                b.formal(),
            )),
        true_when(w, a, at, one),
        true_when(w, b, at, other),
    ensures
        true_when(
            w,
            r,
            at,
            if second(w.env, why.name()) {
                other
            } else {
                one
            },
        ),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        if second(w.env, why.name()) {
            other
        } else {
            one
        },
    ) by {
        lemma_open_tells(w, p->Open_0, at, one, other);
    }
}

} // verus!
/// Whether a literal is wildcards alone.
#[verus_spec(r =>
    ensures
        r == anything(*of),
)]
fn wild_only(of: &Written) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.pieces.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of.pieces@[k])@.len() == 0,
        decreases of.pieces.len() - i
    ))]
    while i < of.pieces.len() {
        if of.pieces[i].chars().next().is_some() {
            return false;
        }
        i += 1;
    }
    of.pieces.len() > 1
}

/// Whether a character of a literal is written after a `\\`.
#[verus_spec(r =>
    ensures
        r == meaning::marked_off(c, quoted, escaped),
)]
const fn marked_off(c: char, quoted: bool, escaped: bool) -> bool {
    c == '\\'
        || c == '"'
        || !quoted
            && (c == '*'
                || c == '('
                || c == ')'
                || c == ':'
                || c == '<'
                || c == '>'
                || c == '{'
                || c == '}'
                || c == '?' && escaped)
}

/// A text of a literal, as the query writes it, after what there is.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + meaning::written(text@, quoted, escaped),
)]
fn write(out: &mut String, text: &str, quoted: bool, escaped: bool) {
    proof_decl! { let ghost before = out@; }
    proof! {
        assert(text@.take(0) =~= Seq::empty());
        assert(before + Seq::<char>::empty() =~= before);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@ == before + meaning::written(text@.take(iter.index() as int), quoted, escaped),
    ))]
    for c in text.chars() {
        proof_decl! { let ghost (n, done) = (iter.index() as int, out@); }
        if marked_off(c, quoted, escaped) {
            out.push('\\');
        }
        out.push(c);
        proof! {
            let now = text@.take(n + 1);
            assert(now.drop_last() =~= text@.take(n));
            assert(now.last() == c);
            assert(out@ =~= before + meaning::written(now, quoted, escaped));
        }
    }
    proof! { assert(text@.take(text@.len() as int) =~= text@); }
}

/// A literal as a box has it: as the query would write it.
#[verus_spec(r =>
    ensures
        r@ == shows(*of),
)]
fn shown(of: &Written) -> String {
    let mut out = String::new();
    if of.quoted {
        out.push('"');
    }
    proof_decl! {
        let ghost head = out@;
        let ghost (all, quoted, escaped) = (of.pieces@, of.quoted, of.escaped);
    }
    let mut i = 0;
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(head + Seq::<char>::empty() =~= head);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.pieces.len(),
            all == of.pieces@,
            quoted == of.quoted,
            escaped == of.escaped,
            out@ == head + meaning::starred(all.take(i as int), quoted, escaped),
        decreases of.pieces.len() - i
    ))]
    while i < of.pieces.len() {
        proof_decl! { let ghost before = out@; }
        if i > 0 {
            out.push('*');
        }
        write(&mut out, &of.pieces[i], of.quoted, of.escaped);
        proof! {
            let now = all.take(i + 1);
            let one = meaning::written(all[i as int]@, quoted, escaped);
            assert(now.drop_last() =~= all.take(i as int));
            assert(now.last() == all[i as int]);
            if i == 0 {
                assert(out@ =~= head + one);
            } else {
                assert(out@ =~= before + seq!['*'] + one);
                assert(out@ =~= head + meaning::starred(now, quoted, escaped));
            }
        }
        i += 1;
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    if of.quoted {
        out.push('"');
    }
    proof! { assert(out@ =~= shows(*of)); }
    out
}

/// Whether two texts are the same.
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
pub(crate) fn same(a: &str, b: &str) -> bool {
    a == b
}

/// What a term has under the keys of a name, one in the other.
#[verus_spec(r =>
    with Ghost(element): Ghost<Seq<char>>
    requires
        plainly(of.formal()),
        forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> x == means::Term::Element(element),
    ensures
        digs(r, element, keys(name@)),
        plainly(r.formal()),
)]
fn under(of: Term, name: &str) -> Term {
    let all = split(name);
    let mut of = of;
    proof! { assert(views(all@).take(0) =~= Seq::empty()); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.len(),
            views(all@) == keys(name@),
            digs(of, element, views(all@).take(i as int)),
            plainly(of.formal()),
        decreases all.len() - i
    ))]
    while i < all.len() {
        let key = Term::text(&all[i]);
        proof_decl! { let ghost (before, last) = (of, key); }
        of = Term::call("get", vec![of, key]);
        proof! {
            lemma_digs(before, last, of, element, views(all@).take(i as int), all@[i as int]@);
            assert(views(all@).take(i + 1) =~= views(all@).take(i as int).push(all@[i as int]@));
        }
        i += 1;
    }
    proof! { assert(views(all@).take(all@.len() as int) =~= views(all@)); }
    of
}

/// The name of an element, by how deep it is.
// unproved(no-promise): any name does
#[verus_verify(external_body)]
fn element_of(depth: usize) -> String {
    format!("e{depth}")
}

/// A box of a whole clause.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> box_of(p, name@, args@),
)]
pub(crate) fn boxed(name: &str, args: Vec<Term>) -> Predicate {
    Predicate::settle(Predicate::truth(pure(name, args)))
}

/// A box of a whole clause that the event and these terms decide: it holds where
/// the vendor says so of the event, each column by its name, and their values.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger each_worth(w, args@, at, values)]
            admits(w.module, w.env) && each_worth(w, args@, at, values) ==> true_when(
                w,
                r,
                at,
                says_so(w.env, name@, of_event(at.row, values)),
            ),
)]
pub(crate) fn boxed_of_event(name: &str, args: Vec<Term>) -> Predicate {
    proof_decl! { let ghost given = args@; }
    let r = Predicate::settle(Predicate::truth(pure_of_event(name, args)));
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger each_worth(w, given, at, values)]
            admits(w.module, w.env) && each_worth(w, given, at, values) implies true_when(w, r, at, says_so(w.env, name@, of_event(at.row, values))) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, says_so(w.env, name@, of_event(at.row, values))) by {
                lemma_box_of_event(w, at, p, name@, given, values);
            }
        }
    }
    r
}

verus! {

/// Whether a plan is every event of some indices.
pub(crate) open(crate) spec fn reads_all(p: means::Plan, names: Seq<Seq<char>>) -> bool {
    p matches means::Plan::Source { names: of, clock, window } && of == names && clock
        == means::Choice::Set(Clock::Time) && window is Run
}

impl Lower<'_, '_> {
    /// Whether a query is asked in the world a module is read in, by who reads
    /// it here.
    spec fn reads(self, q: Asked, w: World) -> bool {
        &&& q.env == w.env
        &&& q.own == w.module.tokenizers
        &&& admits(w.module, w.env)
        &&& q.reader == self.reader
        &&& q.ecs == self.ecs
        &&& q.now == w.run.now
    }

    /// Whether a clause is asked of what the module reads in a place of it.
    spec fn fits(self, within: Option<Within<'_>>, q: Asked, w: World, at: Scope) -> bool {
        &&& self.reads(q, w)
        &&& q.row == at.row
        &&& match within {
            None => q.path is None && q.of == Value::Map(at.row),
            Some(one) => {
                &&& q.path == Some(one.path@)
                &&& at.elements.contains_key(one.element@)
                &&& at.elements[one.element@] == q.of
            },
        }
    }

    /// Whether this is what lowers a query of some indices.
    spec fn within(self, context: Context<'_>, names: Seq<String>) -> bool {
        &&& self.reader == context.reader
        &&& self.ecs == (context.indices@.len() > 0 && meaning::hold_ecs(context.indices@))
        &&& views(names) == meaning::sources(context.indices@)
    }

    /// Whether each predicate is true exactly when the query says.
    #[verifier::opaque]
    spec fn right(self, within: Option<Within<'_>>, made: Seq<Predicate>, hold: Hold) -> bool {
        forall|q: Asked, w: World, at: Scope, ps: Seq<means::Predicate>|
            #![trigger self.fits(within, q, w, at), each_says(made, ps)]
            self.fits(within, q, w, at) && each_says(made, ps) ==> hold(q).len() == made.len()
                && forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold(q)[i])
    }

    /// The same of one.
    spec fn right_one(self, within: Option<Within<'_>>, made: Predicate, part: Part) -> bool {
        forall|q: Asked, w: World, at: Scope, p: means::Predicate|
            #![trigger self.fits(within, q, w, at), says(made.formal(), p)]
            self.fits(within, q, w, at) && says(made.formal(), p) ==> tells(
                w,
                p,
                at,
                holds(q, part),
            )
    }

    /// Nothing made is right of nothing.
    proof fn lemma_none(self, within: Option<Within<'_>>)
        ensures
            self.right(within, Seq::empty(), |q: Asked| Seq::empty()),
    {
        reveal(Lower::right);
    }

    /// The same, said otherwise.
    proof fn lemma_same(self, within: Option<Within<'_>>, made: Seq<Predicate>, a: Hold, b: Hold)
        requires
            self.right(within, made, a),
            forall|q: Asked| #[trigger] a(q) == b(q),
        ensures
            self.right(within, made, b),
    {
        reveal(Lower::right);
    }

    /// `all` of the parts of a chain.
    proof fn lemma_all_right(
        self,
        within: Option<Within<'_>>,
        made: Seq<Predicate>,
        r: Predicate,
        part: Part,
    )
        requires
            part.says matches Says::And(_),
            self.right(within, made, |q: Asked| Seq::empty() + flat(q, part, true)),
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                    made,
                    ps,
                )),
        ensures
            self.right_one(within, r, part),
    {
        reveal(Lower::right);
        assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
            #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
            self.fits(within, q, w, at) && says(r.formal(), p) implies tells(
            w,
            p,
            at,
            holds(q, part),
        ) by {
            let hold = Seq::empty() + flat(q, part, true);
            assert(hold =~= flat(q, part, true));
            lemma_all_tells(w, p->All_0, at, hold);
            lemma_flat_all(q, part);
        }
    }

    /// `any` of the parts of a chain.
    proof fn lemma_any_right(
        self,
        within: Option<Within<'_>>,
        made: Seq<Predicate>,
        r: Predicate,
        part: Part,
    )
        requires
            part.says matches Says::Or(_),
            self.right(within, made, |q: Asked| Seq::empty() + flat(q, part, false)),
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                    made,
                    ps,
                )),
        ensures
            self.right_one(within, r, part),
    {
        reveal(Lower::right);
        assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
            #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
            self.fits(within, q, w, at) && says(r.formal(), p) implies tells(
            w,
            p,
            at,
            holds(q, part),
        ) by {
            let hold = Seq::empty() + flat(q, part, false);
            assert(hold =~= flat(q, part, false));
            lemma_any_tells(w, p->Any_0, at, hold);
            lemma_flat_any(q, part);
        }
    }

    /// `not` of a clause.
    proof fn lemma_not_right(
        self,
        within: Option<Within<'_>>,
        one: Predicate,
        r: Predicate,
        part: Part,
    )
        requires
            part.says matches Says::Not(of) && self.right_one(within, one, *of),
            forall|p: means::Predicate| #[trigger]
                says(r.formal(), p) ==> (p matches means::Predicate::Not(s)
                    && *s matches means::Predicate::Settle(of) && says(one.formal(), *of)),
        ensures
            self.right_one(within, r, part),
    {
        assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
            #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
            self.fits(within, q, w, at) && says(r.formal(), p) implies tells(
            w,
            p,
            at,
            holds(q, part),
        ) by {
            if let Says::Not(clause) = part.says {
                let of = *(*p->Not_0)->Settle_0;
                lemma_not_tells(w, of, at, holds(q, *clause));
            }
        }
    }

    /// One more of them.
    proof fn lemma_push(
        self,
        within: Option<Within<'_>>,
        made: Seq<Predicate>,
        hold: Hold,
        one: Predicate,
        part: Part,
        then: Hold,
    )
        requires
            self.right(within, made, hold),
            self.right_one(within, one, part),
            forall|q: Asked| #[trigger] then(q) == hold(q).push(holds(q, part)),
        ensures
            self.right(within, made.push(one), then),
    {
        reveal(Lower::right);
        assert forall|q: Asked, w: World, at: Scope, ps: Seq<means::Predicate>|
            #![trigger self.fits(within, q, w, at), each_says(made.push(one), ps)]
            self.fits(within, q, w, at) && each_says(made.push(one), ps) implies then(q).len()
            == made.push(one).len() && forall|i: int|
            0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, then(q)[i]) by {
            let all = made.push(one);
            assert(all[made.len() as int] == one);
            assert forall|i: int| 0 <= i < made.len() implies says(
                (#[trigger] made[i]).formal(),
                ps.drop_last()[i],
            ) by {
                assert(all[i] == made[i]);
            }
            assert(each_says(made, ps.drop_last()));
            assert(says(one.formal(), ps.last()));
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                at,
                then(q)[i],
            ) by {
                if i < made.len() {
                    assert(ps.drop_last()[i] == ps[i]);
                }
            }
        }
    }
}

} // verus!
#[verus_verify]
impl Lower<'_, '_> {
    /// A clause as a predicate that is true exactly when it holds.
    #[verus_spec(r =>
        ensures
            self.right_one(within, r, *part),
        decreases *part, 1nat
    )]
    fn clause(&self, part: &Part, within: Option<Within<'_>>) -> Predicate {
        let made = match &part.says {
            Says::And(of) => {
                let mut each = Vec::new();
                proof! { self.lemma_none(within); }
                proof_with! {Ghost(|q: Asked| Seq::empty()), Ghost(*part)}
                self.links(of, true, within, &mut each);
                proof_decl! { let ghost all = each@; }
                let r = Predicate::all(each);
                proof! {
                    self.lemma_same(within, all, |q: Asked| (|q: Asked| Seq::<bool>::empty())(q) + flat(q, *part, true), |q: Asked| Seq::empty() + flat(q, *part, true));
                    self.lemma_all_right(within, all, r, *part);
                }
                r
            }
            Says::Or(of) => {
                let mut each = Vec::new();
                proof! { self.lemma_none(within); }
                proof_with! {Ghost(|q: Asked| Seq::empty()), Ghost(*part)}
                self.links(of, false, within, &mut each);
                proof_decl! { let ghost all = each@; }
                let r = Predicate::some_of(each);
                proof! {
                    self.lemma_same(within, all, |q: Asked| (|q: Asked| Seq::<bool>::empty())(q) + flat(q, *part, false), |q: Asked| Seq::empty() + flat(q, *part, false));
                    self.lemma_any_right(within, all, r, *part);
                }
                r
            }
            Says::Not(of) => {
                let one = self.clause(of, within);
                let r = negated(one);
                proof! { self.lemma_not_right(within, one, r, *part); }
                r
            }
            Says::Nested(path, of) => {
                proof_with! {Ghost(*part)}
                self.nested(path, of, within)
            }
            Says::Range(name, order, value) => {
                proof_with! {Ghost(*part)}
                self.range(name, *order, value, within)
            }
            Says::Value(name, value) => {
                proof_with! {Ghost(*part)}
                self.value(name.as_ref(), value, within)
            }
        };
        let at = match self.at {
            Some(at) => at,
            None => part.at,
        };
        let r = made.at(self.s.place(at), self.s.via());
        proof! {
            assert forall|p: means::Predicate| says(r.formal(), p) implies says(made.formal(), p) by {
                lemma_dressed(r.formal(), made.formal(), p);
            }
        }
        r
    }

    /// What the parts of a connective are, however they are nested: a chain of one
    /// connective is one list.
    #[verus_spec(
        with Ghost(hold): Ghost<Hold>, Ghost(part): Ghost<Part>
        requires
            (linked(part, all) matches Some(parts) && parts@ == of@),
            self.right(within, old(out)@, hold),
        ensures
            self.right(within, final(out)@, |q: Asked| hold(q) + flat(q, part, all)),
        decreases part, 0nat
    )]
    fn links(&self, of: &[Part], all: bool, within: Option<Within<'_>>, out: &mut Vec<Predicate>) {
        let mut i = 0;
        proof_decl! { let ghost mut now = hold; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.len(),
                (linked(part, all) matches Some(parts) && parts@ == of@),
                self.right(within, out@, now),
                forall|q: Asked| #[trigger] now(q) == hold(q) + upto(q, part, all, i as nat),
            decreases of.len() - i
        ))]
        while i < of.len() {
            proof_with! {Ghost(now)}
            self.chain(&of[i], all, within, out);
            proof! {
                let before = now;
                now = |q: Asked| before(q) + flat(q, of@[i as int], all);
                assert forall|q: Asked| #[trigger] now(q) == hold(q) + upto(q, part, all, (i + 1) as nat) by {
                    assert(before(q) == hold(q) + upto(q, part, all, i as nat));
                    assert(now(q) =~= hold(q) + upto(q, part, all, (i + 1) as nat));
                }
            }
            i += 1;
        }
        proof! {
            self.lemma_same(within, out@, now, |q: Asked| hold(q) + flat(q, part, all));
        }
    }

    /// One part of a chain, or the parts it is itself a chain of.
    #[verus_spec(
        with Ghost(hold): Ghost<Hold>
        requires
            self.right(within, old(out)@, hold),
        ensures
            self.right(within, final(out)@, |q: Asked| hold(q) + flat(q, *part, all)),
        decreases *part, 2nat
    )]
    fn chain(&self, part: &Part, all: bool, within: Option<Within<'_>>, out: &mut Vec<Predicate>) {
        match &part.says {
            Says::And(of) if all => {
                proof_with! {Ghost(hold), Ghost(*part)}
                self.links(of, all, within, out);
            }
            Says::Or(of) if !all => {
                proof_with! {Ghost(hold), Ghost(*part)}
                self.links(of, all, within, out);
            }
            _ => {
                let one = self.clause(part, within);
                proof! {
                    assert forall|q: Asked| #![auto] hold(q) + flat(q, *part, all) == hold(q).push(holds(q, *part)) by {
                        assert(hold(q) + flat(q, *part, all) =~= hold(q).push(holds(q, *part)));
                    }
                    self.lemma_push(within, out@, hold, one, *part, |q: Asked| hold(q) + flat(q, *part, all));
                }
                out.push(one);
            }
        }
    }

    /// The events of some indices that a query holds for: all of them where it is
    /// empty.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan, context: Context<'_>|
                #![trigger says_plan(r.formal(), p), self.within(context, names@)]
                says_plan(r.formal(), p) && self.within(context, names@) ==> keeps(p, context, part),
    )]
    fn alerts(&self, names: &[String], part: Option<&Part>) -> Plan {
        let all = Plan::source(names);
        let Some(part) = part else {
            return all;
        };
        let meets = self.clause(part, None);
        let r = all.filter(meets);
        proof! {
            assert forall|p: means::Plan, context: Context<'_>|
                #![trigger says_plan(r.formal(), p), self.within(context, names@)]
                says_plan(r.formal(), p) && self.within(context, names@) implies keeps(p, context, Some(part)) by {
                let condition = p->Filter_condition;
                assert(says(meets.formal(), condition));
                assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(w, p, at) == match table(w, *p->Filter_input, at.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(rows) => Ok::<Table, Stop>(kept(rows, |row: Record| holds(asked_of(w, self.reader, self.ecs, row), *part))),
                } by {
                    let hold = |row: Record| holds(asked_of(w, self.reader, self.ecs, row), *part);
                    assert forall|here: Scope| #[trigger] tells(w, condition, here, hold(here.row)) by {
                        assert(self.fits(None, asked_of(w, self.reader, self.ecs, here.row), w, here));
                    }
                    lemma_filter_tells(w, p, at, hold);
                }
            }
        }
        r
    }

    /// `path:{ … }`: one element of the path meets all of it.
    #[verus_spec(r =>
        with Ghost(part): Ghost<Part>
        requires
            part.says matches Says::Nested(name, inner) && name == *path && *inner == *of,
        ensures
            self.right_one(within, r, part),
        decreases part, 0nat
    )]
    fn nested(&self, path: &Written, of: &Part, within: Option<Within<'_>>) -> Predicate {
        let Some(name) = self.named(path) else {
            // The connectives in it have to be kept.
            let of = self.clause(of, within);
            proof_with! {Ghost(part)}
            let r = self.unnamed(path, of, within);
            return r;
        };
        let field = self.field(name, within);
        proof_decl! { let ghost made_of = field.of; }
        let depth = match within {
            Some(within) => within.depth.saturating_add(1),
            None => 1,
        };
        let element = element_of(depth);
        let inner = Within {
            path: field.name.as_str(),
            element: element.as_str(),
            depth,
        };
        let meets = self.clause(of, Some(inner));
        let some = Predicate::some(field.of, &element, meets);
        let r = Predicate::settle(some);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                let some = *p->Settle_0;
                let (x, inner_p) = (some->Some_0, *some->Some_2);
                let v = value_of(q, name@);
                let hold = |one: Value| holds(Asked { of: one, path: Some(full(q, name@)), ..q }, *of);
                assert(says_term(made_of.formal(), x));
                assert(gives(w, x, at, v));
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, at) implies tells(w, inner_p,
                    #[trigger] here.element(i as nat, element@, listed(v)[i]), hold(listed(v)[i])) by {
                    let asked = Asked { of: listed(v)[i], path: Some(full(q, name@)), ..q };
                    assert(self.fits(Some(inner), asked, w, here.element(i as nat, element@, listed(v)[i])));
                    assert(says(meets.formal(), inner_p));
                }
                lemma_some_tells(w, x, element@, inner_p, at, v, hold);
                let all = elements(v);
                assert(holds(q, part) == exists|i: int| 0 <= i < all.len() && holds(Asked { of: #[trigger] all[i], path: Some(full(q, name@)), ..q }, *of));
                if !(v is Missing) {
                    assert(all == listed(v));
                    if holds(q, part) {
                        let i = choose|i: int| 0 <= i < all.len() && holds(Asked { of: #[trigger] all[i], path: Some(full(q, name@)), ..q }, *of);
                        assert(hold(listed(v)[i]));
                    }
                }
                lemma_settle_tells(w, some, at, holds(q, part));
            }
        }
        r
    }
}

#[verus_verify]
impl Lower<'_, '_> {
    /// The one field that a name is of. Elasticsearch reads a name with escapes in
    /// ways of its own.
    #[verus_spec(r =>
        ensures
            match r {
                Some(text) => one_field(self.reader, *name) == Some(text@),
                None => one_field(self.reader, *name) is None,
            },
    )]
    fn named<'n>(&self, name: &'n Written) -> Option<&'n str> {
        if name.pieces.len() != 1 || matches!(self.reader, Reader::Elasticsearch) && name.escaped {
            return None;
        }
        let text = name.pieces[0].as_str();
        if text.is_empty() { None } else { Some(text) }
    }

    /// A field that a clause names, and how it is mapped.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope, x: means::Term|
                #![trigger self.fits(within, q, w, at), says_term(r.of.formal(), x)]
                self.fits(within, q, w, at) && says_term(r.of.formal(), x) ==> gives(w, x, at, value_of(q, name@)),
            r.name@ == whole_name(within, name@),
            r.mapped == kind(whole_name(within, name@), self.ecs),
            plainly(r.of.formal()),
    )]
    fn field(&self, name: &str, within: Option<Within<'_>>) -> Field {
        if let Some(one) = within {
            let element = Term::element(one.element);
            proof_with! {Ghost(one.element@)}
            let of = under(element, name);
            let mut whole = one.path.to_owned();
            whole.push('.');
            whole.push_str(name);
            let mapped = mapped(&whole, self.ecs);
            proof! {
                assert(whole@ =~= one.path@ + seq!['.'] + name@);
                assert forall|q: Asked, w: World, at: Scope, x: means::Term|
                    #![trigger self.fits(within, q, w, at), says_term(of.formal(), x)]
                    self.fits(within, q, w, at) && says_term(of.formal(), x) implies gives(w, x, at, value_of(q, name@)) by {
                    lemma_plain_gives(w, means::Term::Element(one.element@), at, q.of);
                    assert(digs(of, one.element@, keys(name@)));
                }
            }
            return Field {
                of,
                name: whole,
                mapped,
            };
        }
        let column = if same(name, "@timestamp") {
            "$time".to_owned()
        } else {
            stored(name)
        };
        let of = Term::field(&column, None);
        let mapped = mapped(name, self.ecs);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, x: means::Term|
                #![trigger self.fits(within, q, w, at), says_term(of.formal(), x)]
                self.fits(within, q, w, at) && says_term(of.formal(), x) implies gives(w, x, at, value_of(q, name@)) by {
                lemma_plain_gives(w, x, at, value_of(q, name@));
            }
        }
        Field {
            of,
            name: name.to_owned(),
            mapped,
        }
    }

    /// The clauses of a path that has a wildcard.
    #[verus_spec(r =>
        with Ghost(part): Ghost<Part>
        requires
            part.says matches Says::Nested(name, inner) && name == *path && self.right_one(within, of, *inner),
            one_field(self.reader, *path) is None,
        ensures
            self.right_one(within, r, part),
    )]
    fn unnamed(&self, path: &Written, of: Predicate, within: Option<Within<'_>>) -> Predicate {
        // The connectives in it have to be kept.
        let (name, meets) = (Term::text(&shown(path)), Term::bool(Predicate::settle(of)));
        proof_decl! { let ghost args = seq![name, meets]; }
        let r = self.asked_of_event("nested", vec![name, meets], within);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                let inner = *choose|inner: Box<Part>| part.says == Says::Nested(*path, inner);
                assert(self.right_one(within, of, inner));
                let (written, holds) = (Value::Str(shows(*path)), holds(q, inner));
                assert(worth(w, name, at, written)) by {
                    assert forall|x: means::Term| #[trigger] says_term(name.formal(), x) implies gives(w, x, at, written) by {
                        lemma_plain_gives(w, x, at, written);
                    }
                }
                assert(worth(w, meets, at, Value::Bool(holds))) by {
                    assert forall|x: means::Term| #[trigger] says_term(meets.formal(), x) implies gives(w, x, at, Value::Bool(holds)) by {
                        let settled = *x->Bool_0;
                        let own = *settled->Settle_0;
                        assert(says(of.formal(), own));
                        lemma_settled_gives(w, own, at, holds);
                    }
                }
                assert(each_worth(w, args, at, seq![written, Value::Bool(holds)]));
            }
        }
        r
    }

    /// `field > value`.
    #[verus_spec(r =>
        with Ghost(part): Ghost<Part>
        requires
            part.says matches Says::Range(n, o, v) && n == *name && o == order && v == *value,
        ensures
            self.right_one(within, r, part),
    )]
    fn range(
        &self,
        name: &Written,
        order: reading::Order,
        value: &Written,
        within: Option<Within<'_>>,
    ) -> Predicate {
        let sign = order_of(order);
        let field = if value.pieces.len() == 1 {
            self.named(name)
        } else {
            None
        };
        let Some(field) = field else {
            let (of, written) = (Term::text(&shown(name)), Term::text(&shown(value)));
            proof_decl! { let ghost args = seq![of, written]; }
            let r = self.asked_of_event(sign.sign(), vec![of, written], within);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                    #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                    self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                    let (a, b) = (shows(*name), shows(*value));
                    lemma_text_worth(w, of, at, a);
                    lemma_text_worth(w, written, at, b);
                    assert(each_worth(w, args, at, seq![Value::Str(a), Value::Str(b)]));
                }
            }
            return r;
        };
        let of = self.field(field, within);
        if matches!(of.mapped, Mapped::Other) {
            let r = self.asked_by_name(sign.sign(), &of, value, within);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                    #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                    self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                    assert(whole_name(within, field@) == full(q, field@));
                    assert(self.reads(q, w));
                    assert(true_when(w, r, at, event_says(q, sign_of(sign), seq![Value::Str(of.name@), Value::Str(shows(*value))])));
                }
            }
            return r;
        }
        let r = self.ranges(&of, sign, value);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                let v = value_of(q, field@);
                assert(whole_name(within, field@) == full(q, field@));
                assert(worth(w, of.of, at, v));
                assert(self.reads(q, w));
                assert(true_when(w, r, at, meaning::ranges(q, of.name@, v, of.mapped, sign, *value)));
            }
        }
        r
    }

    /// What only the index can say of the document: it is asked of the event, then
    /// of these terms, and of the element where the clause is in one.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
                #![trigger self.fits(within, q, w, at), each_worth(w, args@, at, values)]
                self.fits(within, q, w, at) && each_worth(w, args@, at, values) ==> true_when(w, r, at, event_says(q, name@, values)),
    )]
    fn asked_of_event(&self, name: &str, args: Vec<Term>, within: Option<Within<'_>>) -> Predicate {
        proof_decl! { let ghost given = args@; }
        let mut args = args;
        if let Some(one) = within {
            args.push(Term::element(one.element));
        }
        proof_decl! { let ghost all = args@; }
        let r = boxed_of_event(name, args);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
                #![trigger self.fits(within, q, w, at), each_worth(w, given, at, values)]
                self.fits(within, q, w, at) && each_worth(w, given, at, values) implies true_when(w, r, at, event_says(q, name@, values)) by {
                let more = values + element(q);
                assert(each_worth(w, all, at, more)) by {
                    assert forall|i: int| 0 <= i < all.len() implies plainly((#[trigger] all[i]).formal()) && worth(w, all[i], at, more[i]) by {
                        if i < given.len() {
                            assert(all[i] == given[i]);
                            assert(more[i] == values[i]);
                        } else {
                            let one = within->0;
                            assert forall|x: means::Term| #[trigger] says_term(all[i].formal(), x) implies gives(w, x, at, q.of) by {
                                lemma_plain_gives(w, means::Term::Element(one.element@), at, q.of);
                            }
                        }
                    }
                }
                assert(of_event(at.row, more) == seq![event(q.row)] + (values + element(q)));
            }
        }
        r
    }

    /// A clause of a field that the event has no column for: the index is told its
    /// name.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(within, q, w, at)]
                self.fits(within, q, w, at) ==> true_when(w, r, at, event_says(q, op@, seq![Value::Str(field.name@), Value::Str(shows(*value))])),
    )]
    fn asked_by_name(
        &self,
        op: &str,
        field: &Field,
        value: &Written,
        within: Option<Within<'_>>,
    ) -> Predicate {
        let (name, written) = (Term::text(&field.name), Term::text(&shown(value)));
        proof_decl! { let ghost args = seq![name, written]; }
        let r = self.asked_of_event(op, vec![name, written], within);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(within, q, w, at)]
                self.fits(within, q, w, at) implies true_when(w, r, at, event_says(q, op@, seq![Value::Str(field.name@), Value::Str(shows(*value))])) by {
                lemma_text_worth(w, name, at, field.name@);
                lemma_text_worth(w, written, at, shows(*value));
                assert(each_worth(w, args, at, seq![Value::Str(field.name@), Value::Str(shows(*value))]));
            }
        }
        r
    }

    /// Whether a field has a value before or after a text.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
            value.pieces@.len() == 1,
            !(field.mapped is Other),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, meaning::ranges(q, field.name@, v, field.mapped, order, *value)),
    )]
    fn ranges(&self, field: &Field, order: Order, value: &Written) -> Predicate {
        let text = &value.pieces[0];
        if same(text, "null") && !value.quoted && matches!(self.reader, Reader::Kibana) {
            // A range without an end, which every value is in.
            return self.bound(field, order, value);
        }
        match field.mapped {
            Mapped::Value(ty, words) => {
                // A `wildcard` field mistakes a bound that is not ASCII, or has no
                // end above it; a number past those of its type fails the search,
                // and a `float` keeps 24 bits of one.
                if matches!(ty, Ty::Text)
                    && words
                    && (!ascii(text)
                        || matches!(order, Order::Gt | Order::Ge) && is_wildcard(&field.name))
                    || matches!(ty, Ty::Int | Ty::Long) && beyond(text)
                    || matches!(ty, Ty::Double) && many_digits(text)
                {
                    self.bound(field, order, value)
                } else {
                    self.compared(field, ty, order, text, value.quoted)
                }
            }
            Mapped::Unknown if beyond(text) || odd_address(text) => self.bound(field, order, value),
            Mapped::Unknown => {
                let why = unknown("mapping", &field.name);
                let (one, other) = (
                    self.compared(field, Ty::Unknown, order, text, value.quoted),
                    self.bound(field, order, value),
                );
                let r = Predicate::open(&why, one, other);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, v: Value|
                        #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                        self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, meaning::ranges(q, field.name@, v, field.mapped, order, *value)) by {
                        lemma_either(w, r, at, why, one, other,
                            meaning::ordered(q, field.name@, v, Ty::Unknown, order, text@, value.quoted),
                            index_says(q, sign_of(order), seq![v, Value::Str(shows(*value))]));
                    }
                }
                r
            }
            Mapped::Words | Mapped::Rounded | Mapped::Other => self.bound(field, order, value),
        }
    }

    /// What the index is asked whole.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, index_says(q, sign_of(order), seq![v, Value::Str(shows(*value))])),
    )]
    fn bound(&self, field: &Field, order: Order, value: &Written) -> Predicate {
        let (of, written) = (field.of.again(), Term::text(&shown(value)));
        proof_decl! { let ghost args = seq![of, written]; }
        let r = boxed(order.sign(), vec![of, written]);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, index_says(q, sign_of(order), seq![v, Value::Str(shows(*value))])) by {
                let text = shows(*value);
                assert(worth(w, of, at, v));
                lemma_text_worth(w, written, at, text);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, index_says(q, sign_of(order), seq![v, Value::Str(text)])) by {
                    lemma_box_of(w, at, p, sign_of(order), args, seq![v, Value::Str(text)]);
                }
            }
        }
        r
    }

    /// The field's values, compared as a type.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, meaning::ordered(q, field.name@, v, ty, order, text@, quoted)),
    )]
    fn compared(&self, field: &Field, ty: Ty, order: Order, text: &str, quoted: bool) -> Predicate {
        let version = unknown("version", &field.name);
        let (is, mut readings) = literal(text, quoted, ty);
        // A field of unknown mapping may be a version, also beside one part.
        if matches!(ty, Ty::Unknown) && one_part(text) {
            proof_decl! { let ghost made = readings@; }
            readings.push(Reading::Version);
            proof! {
                let of = stands_for(literal_of(text@, quoted, ty), ty);
                reveal(stands);
                assert(all_stand(made, of));
                assert forall|i: int| 0 <= i < readings@.len() implies stands(#[trigger] readings@[i], of.push(Stands::Version)[i]) by {
                    if i < made.len() {
                        assert(readings@[i] == made[i]);
                    }
                }
            }
        }
        proof_decl! { let ghost given = readings@; }
        let of = field.val(ty);
        let r = ordered(&of, order, &is, readings, &version);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, meaning::ordered(q, field.name@, v, ty, order, text@, quoted)) by {
                assert(all_stand(given, meaning::bound_of(literal_of(text@, quoted, ty), ty, text@)));
                assert(worth(w, of.term, at, v));
            }
        }
        r
    }

    /// `field:value`, or a value alone.
    #[verus_spec(r =>
        with Ghost(part): Ghost<Part>
        requires
            part.says matches Says::Value(n, v) && v == *value && n == (match name {
                Some(name) => Some(*name),
                None => None,
            }),
        ensures
            self.right_one(within, r, part),
    )]
    fn value(
        &self,
        name: Option<&Written>,
        value: &Written,
        within: Option<Within<'_>>,
    ) -> Predicate {
        let any = !value.quoted && wild_only(value);
        let one =
            value.pieces.len() == 2 && (within.is_none() || !matches!(self.reader, Reader::Kibana));
        let named = match name {
            Some(name) if !wild_only(name) => name,
            _ => {
                // Any field has it, whatever it is. In a group Kibana asks for a
                // field by the name of `null`.
                if any && one {
                    let r = Predicate::literal(Truth::True);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                            #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                            self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                            lemma_literal_tells(w, Truth::True, at);
                        }
                    }
                    return r;
                }
                let written = Term::text(&shown(value));
                let args = vec![written];
                proof_decl! { let ghost given = args@; }
                let r = self.asked_of_event("multi_match", args, within);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                        #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                        self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                        lemma_text_worth(w, written, at, shows(*value));
                        assert(each_worth(w, given, at, seq![Value::Str(shows(*value))]));
                        assert(holds(q, part) == event_says(q, "multi_match"@, seq![Value::Str(shows(*value))]));
                    }
                }
                return r;
            }
        };
        let Some(field) = self.named(named) else {
            let (of, written) = (Term::text(&shown(named)), Term::text(&shown(value)));
            proof_decl! { let ghost args = seq![of, written]; }
            let r = self.asked_of_event("fields", vec![of, written], within);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                    #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                    self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                    let (a, b) = (shows(*named), shows(*value));
                    lemma_text_worth(w, of, at, a);
                    lemma_text_worth(w, written, at, b);
                    assert(each_worth(w, args, at, seq![Value::Str(a), Value::Str(b)]));
                }
            }
            return r;
        };
        let of = self.field(field, within);
        if matches!(of.mapped, Mapped::Other) {
            let r = self.asked_by_name(":", &of, value, within);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                    #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                    self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                    assert(whole_name(within, field@) == full(q, field@));
                    assert(self.reads(q, w));
                    assert(true_when(w, r, at, event_says(q, ":"@, seq![Value::Str(of.name@), Value::Str(shows(*value))])));
                }
            }
            return r;
        }
        let r = self.has(&of, value);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                #![trigger self.fits(within, q, w, at), says(r.formal(), p)]
                self.fits(within, q, w, at) && says(r.formal(), p) implies tells(w, p, at, holds(q, part)) by {
                let v = value_of(q, field@);
                assert(whole_name(within, field@) == full(q, field@));
                assert(worth(w, of.of, at, v));
                assert(self.reads(q, w));
                assert(true_when(w, r, at, has(q, of.name@, v, of.mapped, *value)));
            }
        }
        r
    }

    /// Whether a field has a value.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
            !(field.mapped is Other),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, has(q, field.name@, v, field.mapped, *value)),
    )]
    fn has(&self, field: &Field, value: &Written) -> Predicate {
        let any = !value.quoted && wild_only(value);
        if matches!(field.mapped, Mapped::Rounded) && !any {
            return self.asked(field, value);
        }
        if any {
            // More than one `*` asks a field cut into words for any word.
            if value.pieces.len() == 2 {
                return is_there(&field.of);
            }
            return match field.mapped {
                Mapped::Words => words::any(&field.of),
                Mapped::Unknown => {
                    let why = unknown("mapping", &field.name);
                    let (kept, words) = (is_there(&field.of), words::any(&field.of));
                    let r = Predicate::open(&why, kept, words);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope, v: Value|
                            #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                            self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, has(q, field.name@, v, field.mapped, *value)) by {
                            lemma_either(w, r, at, why, kept, words, there(v), meaning::some_word(q, v));
                        }
                    }
                    r
                }
                Mapped::Value(Ty::Text, _) => is_there(&field.of),
                _ => self.asked(field, value),
            };
        }
        if value.pieces.len() != 1 {
            return self.like(field, value);
        }
        if same(&value.pieces[0], "null") && !value.quoted && matches!(self.reader, Reader::Kibana)
        {
            // Elasticsearch refuses what Kibana makes of it, for most types.
            let (of, null) = (field.of.again(), Term::constant(Constant::Missing));
            proof_decl! { let ghost args = seq![of, null]; }
            let r = boxed(":", vec![of, null]);
            proof! {
                assert forall|q: Asked, w: World, at: Scope, v: Value|
                    #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                    self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, has(q, field.name@, v, field.mapped, *value)) by {
                    assert(worth(w, of, at, v));
                    assert(worth(w, null, at, Value::Missing)) by {
                        assert forall|x: means::Term| #[trigger] says_term(null.formal(), x) implies gives(w, x, at, Value::Missing) by {
                            lemma_plain_gives(w, x, at, Value::Missing);
                        }
                    }
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, index_says(q, ":"@, seq![v, Value::Missing])) by {
                        lemma_box_of(w, at, p, ":"@, args, seq![v, Value::Missing]);
                    }
                }
            }
            return r;
        }
        self.same(field, value)
    }

    /// What the index is asked whole.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, meaning::asked(q, v, *value)),
    )]
    fn asked(&self, field: &Field, value: &Written) -> Predicate {
        let (of, written) = (field.of.again(), Term::text(&shown(value)));
        proof_decl! { let ghost args = seq![of, written]; }
        let r = boxed(":", vec![of, written]);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, meaning::asked(q, v, *value)) by {
                let text = shows(*value);
                assert(worth(w, of, at, v));
                lemma_text_worth(w, written, at, text);
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, index_says(q, ":"@, seq![v, Value::Str(text)])) by {
                    lemma_box_of(w, at, p, ":"@, args, seq![v, Value::Str(text)]);
                }
            }
        }
        r
    }

    /// Whether a field has a value like a pattern.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
            value.pieces@.len() != 1,
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, meaning::like(q, field.name@, v, field.mapped, *value)),
    )]
    fn like(&self, field: &Field, value: &Written) -> Predicate {
        if matches!(self.reader, Reader::Elasticsearch) && (value.escaped || marked(&value.pieces))
        {
            // Its wildcards are `?` too, and it does not look for a character that
            // is escaped as itself.
            return self.asked(field, value);
        }
        // Kibana asks for the whole pattern; only `KQL()` cuts it at its spaces.
        let cut = matches!(self.reader, Reader::Elasticsearch) && spaced(&value.pieces);
        match field.mapped {
            Mapped::Value(Ty::Text, words) => {
                if words && !is_wildcard(&field.name) && starred_within(&value.pieces) {
                    // A `constant_keyword` field takes an escaped `*` as a wildcard.
                    self.asked(field, value)
                } else if words && cut {
                    self.like_each(field, value)
                } else {
                    pattern::like(&field.of, &value.pieces)
                }
            }
            Mapped::Words => self.like_words(field, value),
            Mapped::Unknown => {
                let whole = pattern::like(&field.of, &value.pieces);
                let kept = if cut {
                    let (why, each) = (
                        unknown("patterns", &field.name),
                        self.like_each(field, value),
                    );
                    let r = Predicate::open(&why, whole, each);
                    proof! {
                        assert forall|q: Asked, w: World, at: Scope, v: Value|
                            #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                            self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, if second(w.env, why.name()) { meaning::like_each(q, v, *value) } else { is_like(v, views(value.pieces@)) }) by {
                            lemma_either(w, r, at, why, whole, each, is_like(v, views(value.pieces@)), meaning::like_each(q, v, *value));
                        }
                    }
                    r
                } else {
                    whole
                };
                let (why, words) = (
                    unknown("mapping", &field.name),
                    self.like_words(field, value),
                );
                let r = Predicate::open(&why, kept, words);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, v: Value|
                        #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                        self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, meaning::like(q, field.name@, v, field.mapped, *value)) by {
                        let one = if q.reader is Elasticsearch && meaning::spaced(views(value.pieces@)) && second(w.env, undecided("patterns"@, field.name@)) { meaning::like_each(q, v, *value) } else { is_like(v, views(value.pieces@)) };
                        lemma_either(w, r, at, why, kept, words, one, meaning::like_words(q, v, *value));
                    }
                }
                r
            }
            _ => self.asked(field, value),
        }
    }

    /// Whether a value is like a word of a pattern, each a pattern of its own, as
    /// `KQL()` reads it.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, meaning::like_each(q, v, *value)),
    )]
    fn like_each(&self, field: &Field, value: &Written) -> Predicate {
        let words = chunks(&value.pieces);
        if operators(&words) {
            return self.asked(field, value);
        }
        let words = grouped(words);
        let mut all: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= words.len(),
                all.len() == i,
                forall|k: int, w: World, at: Scope, v: Value|
                    #![trigger all@[k], worth(w, field.of, at, v)]
                    0 <= k < i && worth(w, field.of, at, v) ==> true_when(w, all@[k], at, is_like(v, deep(words@)[k])),
            decreases words.len() - i
        ))]
        while i < words.len() {
            proof! { assert(deep(words@)[i as int] == views(words@[i as int]@)); }
            all.push(pattern::like(&field.of, &words[i]));
            i += 1;
        }
        proof_decl! { let ghost given = all@; }
        let r = any_of(all);
        proof! {
            let of = deep(words@);
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, meaning::like_each(q, v, *value)) by {
                let hold = of.map_values(|word: Seq<Seq<char>>| is_like(v, word));
                lemma_one_when(w, r, given, at, hold);
                lemma_some_word(of, |word: Seq<Seq<char>>| is_like(v, word));
            }
        }
        r
    }

    /// Whether a value has a word like a word of a pattern.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, meaning::like_words(q, v, *value)),
    )]
    fn like_words(&self, field: &Field, value: &Written) -> Predicate {
        let words = chunks(&value.pieces);
        if operators(&words) {
            return self.asked(field, value);
        }
        let mut all: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= words.len(),
                all.len() == i,
                plainly(field.of.formal()),
                deep(words@) == meaning::apart(views(value.pieces@)),
                forall|k: int| 0 <= k < i ==> meaning::followed(#[trigger] deep(words@)[k]),
                forall|k: int, w: World, at: Scope, v: Value|
                    #![trigger all@[k], worth(w, field.of, at, v)]
                    0 <= k < i && admits(w.module, w.env) && worth(w, field.of, at, v) ==> true_when(w, all@[k], at, meaning::word_like(w.env, w.module.tokenizers, v, deep(words@)[k])),
            decreases words.len() - i
        ))]
        while i < words.len() {
            let word = &words[i];
            proof! {
                lemma_apart(views(value.pieces@));
                assert(deep(words@)[i as int] == views(word@));
            }
            let one = if word.len() == 1 {
                words::found(&field.of, &word[0], false)
            } else if word.len() == 2 && empty(&word[0]) && empty(&word[1]) {
                // A part that is one `*` asks for a value.
                is_there(&field.of)
            } else {
                match words::like(&field.of, word) {
                    Some(one) => one,
                    None => return self.asked(field, value),
                }
            };
            all.push(one);
            i += 1;
        }
        proof_decl! { let ghost given = all@; }
        let r = any_of(all);
        proof! {
            let of = deep(words@);
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, meaning::like_words(q, v, *value)) by {
                let is = |word: Seq<Seq<char>>| meaning::word_like(w.env, w.module.tokenizers, v, word);
                lemma_one_when(w, r, given, at, of.map_values(is));
                lemma_some_word(of, is);
            }
        }
        r
    }

    /// Whether a field has a value that a text stands for.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
            value.pieces@.len() == 1,
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, meaning::same(q, field.name@, v, field.mapped, *value)),
    )]
    fn same(&self, field: &Field, value: &Written) -> Predicate {
        let text = &value.pieces[0];
        match field.mapped {
            Mapped::Words => words::found(&field.of, text, value.quoted),
            Mapped::Value(ty, words) => {
                if matches!(ty, Ty::Int | Ty::Long) && beyond(text) {
                    // No whole number is.
                    let r = Predicate::literal(Truth::False);
                    proof! {
                        assert forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false) by {
                            lemma_literal_tells(w, Truth::False, at);
                        }
                    }
                    return r;
                }
                // A `constant_keyword` field takes a `*` as a wildcard, also between
                // quotes.
                if matches!(ty, Ty::Text)
                    && words
                    && !is_wildcard(&field.name)
                    && has_char(text, '*')
                {
                    return self.asked(field, value);
                }
                // A `float` keeps 24 bits of a number.
                if matches!(ty, Ty::Double) && many_digits(text) && !no_number(text) {
                    return self.asked(field, value);
                }
                let drops = matches!(self.reader, Reader::Elasticsearch)
                    && !value.quoted
                    && never(text, ty);
                self.equals(field, ty, text, value.quoted, drops)
            }
            _ => {
                let why = unknown("mapping", &field.name);
                let exact = if odd_address(text) {
                    self.asked(field, value)
                } else {
                    self.equals(field, Ty::Unknown, text, value.quoted, false)
                };
                let words = words::found(&field.of, text, value.quoted);
                let r = Predicate::open(&why, exact, words);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, v: Value|
                        #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                        self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, meaning::same(q, field.name@, v, field.mapped, *value)) by {
                        let one = if meaning::odd_address(text@) { meaning::asked(q, v, *value) } else { meaning::equals(q, v, Ty::Unknown, text@, value.quoted, false) };
                        lemma_either(w, r, at, why, exact, words, one, worded(q.env, q.own, v, text@, value.quoted));
                    }
                }
                r
            }
        }
    }

    /// Whether a field has a value that a text is beside its type; `drops` leaves
    /// out what only the index reads.
    #[verus_spec(r =>
        requires
            plainly(field.of.formal()),
        ensures
            forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) ==> true_when(w, r, at, meaning::equals(q, v, ty, text@, quoted, drops)),
    )]
    fn equals(&self, field: &Field, ty: Ty, text: &str, quoted: bool, drops: bool) -> Predicate {
        let (is, all) = literal(text, quoted, ty);
        proof_decl! { let ghost mut of = stands_for(literal_of(text@, quoted, ty), ty); }
        let readings = if drops {
            proof_with! { Ghost(of) }
            let kept = read_here(all);
            proof! { of = of.filter(is_read()); }
            kept
        } else {
            all
        };
        proof_decl! { let ghost given = readings@; }
        let own = field.val(ty);
        let r = equal(&own, &is, readings);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, v: Value|
                #![trigger self.reads(q, w), worth(w, field.of, at, v)]
                self.reads(q, w) && worth(w, field.of, at, v) implies true_when(w, r, at, meaning::equals(q, v, ty, text@, quoted, drops)) by {
                assert(all_stand(given, of));
                assert(worth(w, own.term, at, v));
            }
        }
        r
    }
}

/// The readings that the index is not asked for.
#[verus_spec(r =>
    with
        Ghost(of): Ghost<Seq<Stands>>
    requires
        all_stand(all@, of),
    ensures
        all_stand(r@, of.filter(is_read())),
)]
fn read_here(all: Vec<Reading>) -> Vec<Reading> {
    let mut out: Vec<Reading> = Vec::new();
    proof_decl! { let ghost given = all@; }
    proof! { reveal(Seq::filter); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            all_stand(given, of),
            all_stand(out@, of.take(iter.index() as int).filter(is_read())),
    ))]
    for reading in all {
        proof_decl! { let ghost (n, before) = (iter.index() as int, out@); }
        proof! {
            assert(given[n] == reading);
            assert(stands(reading, of[n]));
            reveal(stands);
            assert(of.take(n + 1) =~= of.take(n).push(of[n]));
            words::lemma_filter_push(of.take(n), of[n], is_read());
        }
        if !matches!(reading, Reading::Unread) {
            out.push(reading);
        }
    }
    proof! { assert(of.take(of.len() as int) =~= of); }
    out
}

/// Which order the index is asked for.
#[verus_spec(r =>
    ensures
        r == meaning::order_of(order),
)]
const fn order_of(order: reading::Order) -> Order {
    match order {
        reading::Order::Lt => Order::Lt,
        reading::Order::Le => Order::Le,
        reading::Order::Gt => Order::Gt,
        reading::Order::Ge => Order::Ge,
    }
}

/// Whether every character of a text is of ASCII.
#[verus_spec(r =>
    ensures
        r == meaning::ascii(text@),
)]
pub(crate) fn ascii(text: &str) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            forall|i: int| 0 <= i < iter.index() ==> (#[trigger] text@[i]) as u32 <= 0x7f,
    ))]
    for c in text.chars() {
        if c as u32 > 0x7f {
            proof! { assert(!(text@[iter.index() as int] as u32 <= 0x7f)); }
            return false;
        }
    }
    true
}

/// Whether a text has a character.
#[verus_spec(r =>
    ensures
        r == text@.contains(of),
)]
pub(crate) fn has_char(text: &str, of: char) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            forall|i: int| 0 <= i < iter.index() ==> (#[trigger] text@[i]) != of,
    ))]
    for c in text.chars() {
        if c == of {
            proof! { assert(text@[iter.index() as int] == of); }
            return true;
        }
    }
    false
}

/// How a field is mapped, where the indices hold ECS documents or may hold any.
// unproved(vendor): what ECS maps a name to is Elastic's data
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == kind(name@, ecs),
)]
pub(crate) fn mapped(name: &str, ecs: bool) -> Mapped {
    if name == "@timestamp" {
        return Mapped::Value(Ty::Time, false);
    }
    if name.starts_with('_') {
        // Of the index and not of the event: `_index`, `_id`.
        return Mapped::Other;
    }
    if !ecs {
        return Mapped::Unknown;
    }
    if name == "event.original" || name.ends_with("x509.public_key_exponent") {
        // ECS has the index keep it and not look into it, so nothing finds it.
        return Mapped::Other;
    }
    let Some(field) = opentide_ecs::field(name) else {
        return if opentide_ecs::with_prefix(&format!("{name}.")).is_empty() {
            Mapped::Unknown
        } else {
            Mapped::Other
        };
    };
    match field.type_name.as_str() {
        "text" | "match_only_text" => Mapped::Words,
        "scaled_float" => Mapped::Rounded,
        "wildcard" | "constant_keyword" => Mapped::Value(Ty::Text, true),
        other => match Ty::mapped(other) {
            Ty::Other | Ty::Unknown => Mapped::Other,
            ty => Mapped::Value(ty, false),
        },
    }
}

/// What a value stands for beside a field of a type.
#[verus_spec(r =>
    ensures
        r.0.means() == literal_of(text@, quoted, ty),
        all_stand(r.1@, stands_for(r.0.means(), ty)),
)]
pub(crate) fn literal(text: &str, quoted: bool, ty: Ty) -> (Literal, Vec<Reading>) {
    let (yes, no) = (same(text, "true"), same(text, "false"));
    let number = match ty {
        Ty::Time | Ty::Unknown => milliseconds(text),
        Ty::Int | Ty::Long => whole(text),
        _ => None,
    };
    let is = if !quoted && (yes || no) {
        Literal::Bool(yes)
    } else if let Some(n) = number {
        Literal::Int(n)
    } else {
        Literal::Text(text.to_owned())
    };
    let asked = match &is {
        // No number is `true`, and Elasticsearch refuses to look for one.
        Literal::Bool(_) => matches!(ty, Ty::Int | Ty::Long | Ty::Double),
        // Elasticsearch refuses some networks, and reads others in its own way.
        Literal::Text(text) => matches!(ty, Ty::Ip) && odd_network(text),
        _ => false,
    };
    let readings = if asked { vec![unread()] } else { is.beside(ty) };
    (is, readings)
}

/// The milliseconds a text is: a whole number of five digits or more.
// unproved(pending #5358)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => meaning::milliseconds_in(text@) == Some(n as int),
            None => meaning::milliseconds_in(text@) is None,
        },
)]
fn milliseconds(text: &str) -> Option<i64> {
    let digits = text.trim_start_matches('-').len() > 4 && !text.starts_with(['0', '+']);
    text.parse().ok().filter(|_| digits)
}

/// A whole number with its fraction, all zeros: as a real it may be another.
// unproved(pending #5358)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => meaning::whole_in(text@) == Some(n as int),
            None => meaning::whole_in(text@) is None,
        },
)]
fn whole(text: &str) -> Option<i64> {
    let (whole, part) = text.split_once('.')?;
    if part.is_empty() || !part.bytes().all(|b| b == b'0') {
        return None;
    }
    whole.parse().ok()
}

/// Whether an unquoted text is no value of a type, by which `KQL()` finds nothing
/// where Kibana's query fails.
#[verus_spec(r =>
    ensures
        r == meaning::never_a(text@, ty),
)]
fn never(text: &str, ty: Ty) -> bool {
    match ty {
        Ty::Int | Ty::Long | Ty::Double => no_number(text),
        Ty::Bool => true,
        Ty::Ip => !has_char(text, '/') && !has_char(text, '%'),
        _ => false,
    }
}

/// Whether a text begins as no number does. Java reads more as one than digits:
/// `7d`, `.5` and `NaN`.
// unproved(pending #5358)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::no_number(text@),
)]
fn no_number(text: &str) -> bool {
    text.starts_with(char::is_alphabetic) && !matches!(text, "NaN" | "Infinity")
}

/// Whether a number is past those of 64 bits.
// unproved(pending #5358)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::past_all(text@),
)]
pub(crate) fn beyond(text: &str) -> bool {
    const PAST: f64 = 9_223_372_036_854_775_808.0;
    let digits = text.ends_with(|c: char| c.is_ascii_digit() || c == '.');
    // As a real, the last of them is one past them.
    if text
        .split('.')
        .next()
        .is_some_and(|whole| whole.parse::<i64>().is_ok())
    {
        return false;
    }
    let of = text.parse::<f64>().ok().filter(|_| digits);
    of.is_some_and(|of| !(-PAST..PAST).contains(&of))
        || text.parse::<i64>().is_err() && of == Some(-PAST)
}

/// Whether a text is digits alone: a version of one part.
#[verus_spec(r =>
    ensures
        r == meaning::one_part(text@),
)]
pub(crate) fn one_part(text: &str) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            forall|i: int| 0 <= i < iter.index() ==> crate::lucene::meaning::digit(#[trigger] text@[i]),
    ))]
    for c in text.chars() {
        if !c.is_ascii_digit() {
            proof! { assert(!crate::lucene::meaning::digit(text@[iter.index() as int])); }
            return false;
        }
    }
    text.chars().next().is_some()
}

/// Whether a text is an odd network that begins with an address. A path has a
/// `/` too.
// unproved(library): an address as std reads it
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::odd_address(text@),
)]
pub(crate) fn odd_address(text: &str) -> bool {
    odd_network(text)
        && text
            .split_once('/')
            .is_some_and(|(at, _)| at.parse::<std::net::IpAddr>().is_ok())
}

/// The words of a pattern as `KQL()` asks for them: those without a `*` that
/// follow each other are one.
#[verus_spec(r =>
    ensures
        deep(r@) == meaning::grouped(deep(words@)),
)]
fn grouped(words: Vec<Vec<String>>) -> Vec<Vec<String>> {
    let mut out: Vec<Vec<String>> = Vec::new();
    let mut run: Option<String> = None;
    proof_decl! { let ghost all = deep(words@); }
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(deep(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            all == deep(iter.seq()),
            run is Some <==> (iter.index() > 0 && all[iter.index() - 1].len() == 1),
            meaning::grouped(all.take(iter.index() as int)) == with_run(deep(out@), run),
    ))]
    for word in words {
        proof_decl! { let ghost (n, done, held) = (iter.index() as int, deep(out@), run); }
        proof! {
            assert(all.take(n + 1).drop_last() =~= all.take(n));
            assert(all[n] == views(word@));
            assert(all.take(n + 1).last() == all[n]);
        }
        if word.len() == 1 {
            run = match run.take() {
                Some(mut text) => {
                    text.push(' ');
                    text.push_str(&word[0]);
                    Some(text)
                }
                None => Some(word[0].clone()),
            };
            proof! {
                let text = run->Some_0;
                assert(all[n][0] == word@[0]@);
                if held is Some {
                    let before = held->Some_0;
                    assert(text@ =~= before@ + seq![' '] + word@[0]@);
                    assert(with_run(done, held).drop_last() =~= done);
                    assert(with_run(done, held).last() =~= seq![before@]);
                } else {
                    assert(text@ == word@[0]@);
                    assert(views(word@) =~= seq![text@]);
                }
                assert(with_run(done, run) =~= done.push(seq![text@]));
            }
        } else {
            if let Some(text) = run.take() {
                proof_decl! { let ghost one = text@; }
                let held = vec![text];
                proof! { assert(views(held@) =~= seq![one]); }
                out.push(held);
                proof! { assert(deep(out@) =~= done.push(seq![one])); }
            }
            proof_decl! { let ghost (before, one) = (deep(out@), views(word@)); }
            out.push(word);
            proof! {
                assert(deep(out@) =~= before.push(one));
                assert(before =~= with_run(done, held));
            }
        }
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    if let Some(text) = run {
        proof_decl! { let ghost (before, one) = (deep(out@), text@); }
        let held = vec![text];
        proof! { assert(views(held@) =~= seq![one]); }
        out.push(held);
        proof! { assert(deep(out@) =~= before.push(seq![one])); }
    }
    out
}

/// Whether a network is of IPv4 addresses as IPv6 ones, or has a length that is
/// not written plainly or is too long.
// unproved(pending #5358)
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == meaning::odd(text@),
)]
pub(crate) fn odd_network(text: &str) -> bool {
    text.split_once('/').is_some_and(|(at, length)| {
        let four = !at.contains(':');
        let plain = length
            .parse::<u8>()
            .is_ok_and(|n| n.to_string() == length && n <= if four { 32 } else { 128 });
        let mapped = at
            .parse::<std::net::Ipv6Addr>()
            .is_ok_and(|at| at.to_ipv4_mapped().is_some());
        !plain || mapped
    })
}

/// What parts the words of a pattern.
#[verus_spec(r =>
    ensures
        r == meaning::blank(c),
)]
const fn blank(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\u{3000}'
}

/// A word more of a pattern, where it has a character or a wildcard.
#[verus_spec(r =>
    requires
        word@.len() > 0,
    ensures
        deep(final(out)@) == (if meaning::some_word_at_all(views(word@)) { deep(old(out)@).push(views(word@)) } else { deep(old(out)@) }),
)]
fn keep(out: &mut Vec<Vec<String>>, word: Vec<String>) {
    proof_decl! { let ghost (before, one) = (deep(out@), views(word@)); }
    if word.len() != 1 || word[0].chars().next().is_some() {
        out.push(word);
        proof! { assert(deep(out@) =~= before.push(one)); }
    }
}

/// The words of a pattern, each as the texts between its wildcards.
#[verus_spec(r =>
    ensures
        deep(r@) == meaning::apart(views(pieces@)),
)]
#[expect(clippy::too_many_lines, reason = "most of them are its proof")]
fn chunks(pieces: &[String]) -> Vec<Vec<String>> {
    let mut out: Vec<Vec<String>> = Vec::new();
    let mut word: Vec<String> = Vec::new();
    let mut part = String::new();
    let mut i = 0;
    proof_decl! {
        let ghost all = views(pieces@);
        let ghost some = |word: Seq<Seq<char>>| meaning::some_word_at_all(word);
        let ghost mut cut = seq![seq![Seq::<char>::empty()]];
    }
    proof! {
        reveal(Seq::filter);
        assert(all.take(0) =~= Seq::empty());
        assert(cut.drop_last() =~= Seq::empty());
        assert(cut.last() =~= views(word@).push(part@));
        assert(deep(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces.len(),
            all == views(pieces@),
            some == (|word: Seq<Seq<char>>| meaning::some_word_at_all(word)),
            cut == meaning::cut_at_blanks(all.take(i as int)),
            cut.len() > 0,
            cut.last() == views(word@).push(part@),
            deep(out@) == cut.drop_last().filter(some),
        decreases pieces.len() - i
    ))]
    while i < pieces.len() {
        proof_decl! { let ghost given = cut; }
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == pieces@[i as int]@);
        }
        if i > 0 {
            proof_decl! { let ghost was = views(word@).push(part@); }
            word.push(part);
            part = String::new();
            proof! {
                cut = given.drop_last().push(given.last().push(Seq::empty()));
                assert(views(word@) =~= was);
                assert(part@ =~= Seq::<char>::empty());
                assert(cut.drop_last() =~= given.drop_last());
            }
        }
        proof_decl! { let ghost (begun, text) = (cut, pieces@[i as int]@); }
        proof! {
            assert(text.take(0) =~= Seq::empty());
            assert(meaning::cut_at_blanks(all.take(i + 1)) == meaning::with_text(begun, text));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == text,
                some == (|word: Seq<Seq<char>>| meaning::some_word_at_all(word)),
                cut == meaning::with_text(begun, text.take(iter.index() as int)),
                cut.len() > 0,
                cut.last() == views(word@).push(part@),
                deep(out@) == cut.drop_last().filter(some),
        ))]
        for c in pieces[i].chars() {
            proof_decl! { let ghost (before, n, done, last) = (cut, iter.index() as int, views(word@), part@); }
            proof! {
                assert(text.take(n + 1).drop_last() =~= text.take(n));
                assert(text.take(n + 1).last() == c);
                assert(done.push(last).drop_last() =~= done);
            }
            if blank(c) {
                word.push(part);
                proof! {
                    assert(views(word@) =~= done.push(last));
                    cut = before.push(seq![Seq::empty()]);
                    assert(cut.drop_last() =~= before.drop_last().push(before.last()));
                    words::lemma_filter_push(before.drop_last(), before.last(), some);
                }
                keep(&mut out, word);
                word = Vec::new();
                part = String::new();
                proof! {
                    assert(part@ =~= Seq::<char>::empty());
                    assert(cut.last() =~= views(word@).push(part@));
                }
            } else {
                part.push(c);
                proof! {
                    cut = before.drop_last().push(done.push(last.push(c)));
                    assert(cut.drop_last() =~= before.drop_last());
                }
            }
        }
        proof! { assert(text.take(text.len() as int) =~= text); }
        i += 1;
    }
    proof! {
        assert(all.take(all.len() as int) =~= all);
        assert(cut =~= cut.drop_last().push(cut.last()));
        words::lemma_filter_push(cut.drop_last(), cut.last(), some);
    }
    proof_decl! { let ghost was = views(word@).push(part@); }
    word.push(part);
    proof! { assert(views(word@) =~= was); }
    keep(&mut out, word);
    out
}

/// Whether some text of a pattern has a character.
#[verus_spec(r =>
    ensures
        r == meaning::marked(views(pieces@)),
)]
fn marked(pieces: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces.len(),
            forall|k: int, j: int| 0 <= k < i && 0 <= j < views(pieces@)[k].len() ==> #[trigger] views(pieces@)[k][j] != '?',
        decreases pieces.len() - i
    ))]
    while i < pieces.len() {
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                i < pieces.len(),
                iter.seq() == views(pieces@)[i as int],
                forall|j: int| 0 <= j < iter.index() ==> #[trigger] views(pieces@)[i as int][j] != '?',
        ))]
        for c in pieces[i].chars() {
            if c == '?' {
                proof! { assert(views(pieces@)[i as int][iter.index() as int] == '?'); }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether some text of a pattern has a `*`.
#[verus_spec(r =>
    ensures
        r == meaning::has_star(views(pieces@)),
)]
fn starred_within(pieces: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces.len(),
            forall|k: int, j: int| 0 <= k < i && 0 <= j < views(pieces@)[k].len() ==> #[trigger] views(pieces@)[k][j] != '*',
        decreases pieces.len() - i
    ))]
    while i < pieces.len() {
        if has_char(&pieces[i], '*') {
            proof! {
                let text = views(pieces@)[i as int];
                let j = choose|j: int| 0 <= j < text.len() && text[j] == '*';
                assert(views(pieces@)[i as int][j] == '*');
            }
            return true;
        }
        proof! {
            assert forall|j: int| 0 <= j < views(pieces@)[i as int].len() implies #[trigger] views(pieces@)[i as int][j] != '*' by {
                assert(pieces@[i as int]@[j] != '*');
            }
        }
        i += 1;
    }
    false
}

/// Whether some text of a pattern has a blank.
#[verus_spec(r =>
    ensures
        r == meaning::spaced(views(pieces@)),
)]
fn spaced(pieces: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces.len(),
            forall|k: int, j: int| 0 <= k < i && 0 <= j < views(pieces@)[k].len() ==> !meaning::blank(#[trigger] views(pieces@)[k][j]),
        decreases pieces.len() - i
    ))]
    while i < pieces.len() {
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                i < pieces.len(),
                iter.seq() == views(pieces@)[i as int],
                forall|j: int| 0 <= j < iter.index() ==> !meaning::blank(#[trigger] views(pieces@)[i as int][j]),
        ))]
        for c in pieces[i].chars() {
            if blank(c) {
                proof! { assert(meaning::blank(views(pieces@)[i as int][iter.index() as int])); }
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Whether a text is an operator, in any letter case.
#[verus_spec(r =>
    ensures
        r == meaning::operator(text@),
)]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a small letter is one byte, which is proved"
)]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "`is_ascii_uppercase` has no specification"
)]
fn operator(text: &str) -> bool {
    let mut lower = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            lower@ =~= text@.take(iter.index() as int).map_values(|c: char| ascii_lower(c)),
    ))]
    for c in text.chars() {
        lower.push(if matches!(c, 'A'..='Z') {
            (c as u32 + 32) as u8 as char
        } else {
            c
        });
    }
    proof! { assert(lower@ =~= fold(Case::Ascii, text@)); }
    same(&lower, "and") || same(&lower, "or") || same(&lower, "not")
}

/// Whether one of several words of a pattern is an operator.
#[verus_spec(r =>
    ensures
        r == meaning::has_operator(deep(words@)),
)]
fn operators(words: &[Vec<String>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= words.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] deep(words@)[k]).len() == 1 && meaning::operator(deep(words@)[k][0])),
        decreases words.len() - i
    ))]
    while i < words.len() {
        let word = &words[i];
        proof! { assert(deep(words@)[i as int] == views(word@)); }
        if word.len() == 1 && operator(&word[0]) {
            proof! { assert(deep(words@)[i as int][0] == word@[0]@); }
            return words.len() > 1;
        }
        i += 1;
    }
    false
}

verus! {

/// One of some holds when one of them does.
proof fn lemma_one_when(w: World, r: Predicate, of: Seq<Predicate>, at: Scope, hold: Seq<bool>)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, of),
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
    ensures
        true_when(w, r, at, exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        exists|i: int| 0 <= i < hold.len() && hold[i],
    ) by {
        lemma_one_of_tells(w, p, of, at, hold);
    }
}

/// Whether one of some words is so.
proof fn lemma_some_word(of: Seq<Seq<Seq<char>>>, is: spec_fn(Seq<Seq<char>>) -> bool)
    ensures
        (exists|i: int| 0 <= i < of.map_values(is).len() && of.map_values(is)[i]) == (exists|i: int|

            0 <= i < of.len() && is(#[trigger] of[i])),
{
    if exists|i: int| 0 <= i < of.len() && is(#[trigger] of[i]) {
        let i = choose|i: int| 0 <= i < of.len() && is(#[trigger] of[i]);
        assert(of.map_values(is)[i]);
    }
}

/// Each word of a pattern has a text.
proof fn lemma_apart(pieces: Seq<Seq<char>>)
    ensures
        forall|i: int|
            0 <= i < meaning::apart(pieces).len() ==> (#[trigger] meaning::apart(pieces)[i]).len()
                > 0,
{
    lemma_cut(pieces);
    let (cut, some) = (
        meaning::cut_at_blanks(pieces),
        |word: Seq<Seq<char>>| meaning::some_word_at_all(word),
    );
    assert forall|i: int| 0 <= i < cut.filter(some).len() implies (#[trigger] cut.filter(
        some,
    )[i]).len() > 0 by {
        cut.lemma_filter_contains_rev(some, cut.filter(some)[i]);
    }
}

proof fn lemma_cut(pieces: Seq<Seq<char>>)
    ensures
        meaning::cut_at_blanks(pieces).len() > 0,
        forall|i: int|
            0 <= i < meaning::cut_at_blanks(pieces).len() ==> (#[trigger] meaning::cut_at_blanks(
                pieces,
            )[i]).len() > 0,
    decreases pieces.len(),
{
    if pieces.len() > 0 {
        lemma_cut(pieces.drop_last());
        let before = meaning::cut_at_blanks(pieces.drop_last());
        lemma_with_text(before, pieces.last());
        lemma_with_text(before.drop_last().push(before.last().push(Seq::empty())), pieces.last());
    }
}

proof fn lemma_with_text(words: Seq<Seq<Seq<char>>>, text: Seq<char>)
    requires
        words.len() > 0,
        forall|i: int| 0 <= i < words.len() ==> (#[trigger] words[i]).len() > 0,
    ensures
        meaning::with_text(words, text).len() > 0,
        forall|i: int|
            0 <= i < meaning::with_text(words, text).len() ==> (#[trigger] meaning::with_text(
                words,
                text,
            )[i]).len() > 0,
    decreases text.len(),
{
    if text.len() > 0 {
        lemma_with_text(words, text.drop_last());
    }
}

/// The words of a pattern, as the definition has them.
spec fn deep(of: Seq<Vec<String>>) -> Seq<Seq<Seq<char>>> {
    of.map_values(|word: Vec<String>| views(word@))
}

/// Words and, after them, the plain ones that are not yet one of them.
spec fn with_run(words: Seq<Seq<Seq<char>>>, run: Option<String>) -> Seq<Seq<Seq<char>>> {
    match run {
        Some(text) => words.push(seq![text@]),
        None => words,
    }
}

} // verus!
#[cfg(test)]
mod tests {
    use crate::seal::{Connective, Place};

    #[test]
    fn the_session_is_told_of_every_connective() {
        let query = "a:1 or (b:2 and not c:3)";
        let part = opentide_kuery::reading::read(query, super::Reader::Kibana)
            .unwrap()
            .unwrap();
        let mut s = crate::session::Session::new(super::profile(), query);
        super::connectives(&mut s, &part);
        assert_eq!(
            told(&s),
            [
                ((0, 24), Connective::Any, vec![(0, 3), (8, 23)]),
                ((8, 23), Connective::All, vec![(8, 11), (16, 23)]),
                ((16, 23), Connective::Not, vec![(20, 23)]),
            ]
        );
    }

    #[test]
    fn a_query_within_another_tells_its_connectives_where_they_are() {
        let inner = "a:1 and b:2";
        let outer = format!("0123456789{inner}");
        let call = opentide_core::ByteSpan::new(0, outer.len());
        let mut s = crate::session::Session::new(super::profile(), &outer);
        assert!(super::held(&mut s, inner, call, Some(10), false).is_some());
        let of = vec![(10, 13), (18, 21)];
        assert_eq!(told(&s), [((10, 21), Connective::All, of)]);
    }

    #[test]
    fn a_text_has_a_tree_none_or_no_clause() {
        let of = |text| super::parsed(text, super::Reader::Kibana);
        assert!(matches!(of("a:1"), Ok(Some(_))));
        assert!(matches!(of(""), Ok(None)));
        assert!(matches!(
            of("a:("),
            Err(crate::session::Refused::Syntax(Some(_), _))
        ));
    }

    /// What a session was told of a query's connectives.
    fn told(s: &crate::session::Session<'_>) -> Vec<(Place, Connective, Vec<Place>)> {
        let shapes = s.outline().shapes.iter();
        shapes
            .map(|one| (one.at, one.what, one.of.clone()))
            .collect()
    }

    use super::{
        Mapped, Ty, beyond, chunks, mapped, milliseconds, no_number, odd_address, odd_network,
        whole,
    };

    #[test]
    fn a_pattern_is_cut_at_its_spaces() {
        let cut = |pieces: &[&str]| {
            let pieces: Vec<String> = pieces.iter().map(|&p| p.to_owned()).collect();
            let chunks = chunks(&pieces);
            let each: Vec<String> = chunks.iter().map(|c| c.join("*")).collect();
            each.join("|")
        };
        assert_eq!(cut(&["a", "b"]), "a*b");
        assert_eq!(cut(&["a  b c", " d"]), "a|b|c*|d");
        assert_eq!(cut(&[" ", " "]), "*");
    }

    // The proof takes what follows as it is.

    #[test]
    fn a_whole_number_of_five_digits_is_milliseconds() {
        assert_eq!(milliseconds("12345"), Some(12345));
        assert_eq!(milliseconds("-12345"), Some(-12345));
        for not in [
            "1234", "-1234", "012345", "+12345", "12345.0", "2024-01", "",
        ] {
            assert_eq!(milliseconds(not), None, "{not}");
        }
    }

    #[test]
    fn a_fraction_of_zeros_is_a_whole_number() {
        assert_eq!(whole("9007199254740993.0"), Some(9_007_199_254_740_993));
        assert_eq!(whole("-1.00"), Some(-1));
        for not in ["1", "1.", "1.5", ".0", "a.0", "1.0.0"] {
            assert_eq!(whole(not), None, "{not}");
        }
    }

    #[test]
    fn a_text_that_begins_with_a_letter_is_no_number() {
        for not in ["abc", "Nan", "é1"] {
            assert!(no_number(not), "{not}");
        }
        for may in ["NaN", "Infinity", "7d", ".5", "-a", ""] {
            assert!(!no_number(may), "{may}");
        }
    }

    #[test]
    fn a_number_past_those_of_64_bits_is_beyond() {
        for past in [
            "9223372036854775808",
            "-9223372036854775809",
            "10000000000000000000",
        ] {
            assert!(beyond(past), "{past}");
        }
        for not in [
            "9223372036854775807",
            "-9223372036854775808",
            "9223372036854775807.5",
            "inf",
            "abc",
        ] {
            assert!(!beyond(not), "{not}");
        }
    }

    #[test]
    fn a_network_is_odd_by_its_length_or_its_kind() {
        for odd in [
            "10.0.0.0/33",
            "10.0.0.0/08",
            "::/129",
            "::ffff:10.0.0.0/104",
            "a/b",
        ] {
            assert!(odd_network(odd), "{odd}");
        }
        for not in ["10.0.0.0/8", "::/0", "::1/128", "10.0.0.1"] {
            assert!(!odd_network(not), "{not}");
        }
    }

    #[test]
    fn an_odd_network_begins_with_an_address() {
        for odd in ["10.0.0.0/33", "::/129", "::ffff:10.0.0.0/104"] {
            assert!(odd_address(odd), "{odd}");
        }
        for not in ["a/b", "/usr/bin", "10.0.0.0/8", "10.0.0.1"] {
            assert!(!odd_address(not), "{not}");
        }
    }

    #[test]
    fn a_field_is_mapped_as_ecs_maps_it() {
        let is = |name: &str, ecs: bool| match mapped(name, ecs) {
            Mapped::Value(Ty::Text, true) => "wildcard",
            Mapped::Value(Ty::Text, false) => "text",
            Mapped::Value(Ty::Time, false) => "time",
            Mapped::Value(Ty::Long, false) => "long",
            Mapped::Value(Ty::Ip, false) => "ip",
            Mapped::Value(..) => "value",
            Mapped::Words => "words",
            Mapped::Rounded => "rounded",
            Mapped::Other => "other",
            Mapped::Unknown => "unknown",
        };
        for (name, how) in [
            ("@timestamp", "time"),
            ("process.name", "text"),
            ("process.command_line", "wildcard"),
            ("data_stream.type", "wildcard"),
            ("process.pid", "long"),
            ("source.ip", "ip"),
            ("message", "words"),
            // Not looked into, an object, and one of the index.
            ("event.original", "other"),
            ("tls.server.x509.public_key_exponent", "other"),
            ("process", "other"),
            ("_id", "other"),
            ("my.own", "unknown"),
        ] {
            assert_eq!(is(name, true), how, "{name}");
        }
        assert_eq!(is("process.pid", false), "unknown");
        assert_eq!(is("@timestamp", false), "time");
        assert_eq!(is("_id", false), "other");
    }
}
