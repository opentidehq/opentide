//! Datadog's log search syntax, the query of a Cloud SIEM detection rule, as a
//! module of `specs/mir.md`: one filter over the events, its connectives as
//! the query writes them. What each form means, and what it rests on, is in
//! the profile, `data/catalogs/datadog/mir/profile.toml`. A rule's window,
//! groups and cases are the alert's and are not read here.
//!
//! What is proved: the module of a query (`lower`) gives an event exactly when
//! the query finds it, as `meaning` defines that, for every query, event and answer
//! of Datadog's, where the module is as drafted (`Lowered::as_drafted`) and
//! `Lowered::unread` is empty. The pattern of a wildcard may be one that a module
//! does not read, and its test is then a box.
//! `docs/internal/proofs.md` lists what it trusts.

pub mod bounds;
pub mod clause;
pub mod compared;
#[cfg(verus_keep_ghost)]
mod excluded;
pub mod fields;
pub mod letters;
#[cfg(verus_keep_ghost)]
pub mod meaning;
pub mod number;
pub mod place;
pub mod scan;
pub mod values;
pub mod word;
pub mod words;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_datadog::Profile as Surface;
use opentide_datadog::reading::{self, Asks, Field, Part, Says, Value as Written};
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
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_plan, module_says, says, says_plan};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::{kept, lemma_filter_tells, tells, true_when};
#[cfg(verus_keep_ghost)]
use crate::words::Clock;

use self::clause::{plain, target};
#[cfg(verus_keep_ghost)]
use self::meaning::{Asked, holds};
use self::place::Lower;

static PROFILE: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
    Profile::read(&[opentide_dataset::text!(
        "data/catalogs/datadog/mir/profile.toml"
    )])
});

/// The profile the lowering follows.
///
/// # Errors
///
/// When the compiled-in text is no profile, which a test would show.
// unproved(library): std reads a profile when it is first asked for
#[verus_verify(external_body)]
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    PROFILE.as_ref()
}

/// A query as a module. `surface` says where it runs: a detection rule and a
/// log search differ in what a number with a time unit finds.
///
/// # Errors
///
/// When the query does not parse or holds no clause, and with [`Refused::Long`]
/// for one of more bytes than a module can say places in, or of which not even a
/// box is a module.
#[verus_spec(r =>
    ensures
        // A text that does not parse, and one without a clause, have no module.
        tree_of(query@) is None || tree_of(query@) == Some(None::<Part>) ==> r is Err,
        // Nor has one of more bytes than a module can say places in.
        query.len() > u32::MAX ==> r is Err,
        // A `Syntax` without a place is what a broken profile would be refused with.
        r matches Err(why) ==> why is Long || why matches Refused::Syntax(None, _)
            || tree_of(query@) is None || (why is Empty && tree_of(query@) == Some(None::<Part>)),
        tree_of(query@) matches Some(Some(part)) ==> (r matches Ok(it) ==> it.as_drafted
            && it.unread@.len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& keeps(it.module@.plans["main"@], query@, surface, part)
        }),
)]
pub fn lower(query: &str, surface: Surface) -> Result<Lowered, Refused> {
    let profile = match profile() {
        Ok(profile) => profile,
        Err(wrong) => return Err(Refused::Syntax(None, wrong.0.clone())),
    };
    if query.len() > u32::MAX as usize {
        return Err(Refused::Long);
    }
    let Some(part) = parsed(query)? else {
        return Err(Refused::Empty);
    };
    alerting(session(profile, query, &part), query, surface, &part)
}

/// The tree of a text: `None` where it has no clause.
// unproved(library): `opentide_datadog::reading` reads a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(part) => tree_of(query@) == Some(part),
            Err(_) => tree_of(query@) is None,
        },
)]
fn parsed(query: &str) -> Result<Option<Part>, Refused> {
    reading::read(query).map_err(|(at, says)| Refused::Syntax(Some(at), says))
}

/// The module of a query that is read: the events that it finds.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 && s.named().len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& keeps(it.module@.plans["main"@], query@, surface, *part)
        },
)]
fn alerting(
    s: Session<'_>,
    query: &str,
    surface: Surface,
    part: &Part,
) -> Result<Lowered, Refused> {
    let lower = Lower {
        s: &s,
        query,
        surface,
    };
    let names = vec!["events".to_owned()];
    proof! { assert(views(names@) =~= seq!["events"@]); }
    let meets = lower.clause(part, 0);
    let filtered = Plan::source(&names).filter(meets);
    proof_decl! { let ghost unplaced = filtered.formal(); }
    // The filter is at the whole query, so that a broken one can be made a box.
    let plan = filtered.at(part.at, &[]);
    proof_decl! { let ghost (named, main) = (s.named(), plan.formal()); }
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(main, p) implies keeps(p, query@, surface, *part) by {
            lemma_dressed_plan(main, unplaced, p);
            let condition = p->Filter_condition;
            assert(says(meets.formal(), condition));
            assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] table(w, p, at) == match table(w, *p->Filter_input, at.part(0)) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok::<Table, Stop>(kept(rows, |row: Record| holds(asked_of(w, query@, surface, row), *part))),
            } by {
                let hold = |row: Record| holds(asked_of(w, query@, surface, row), *part);
                assert forall|here: Scope| #[trigger] tells(w, condition, here, hold(here.row)) by {
                    assert(lower.fits(asked_of(w, query@, surface, here.row), w, here));
                    assert(true_when(w, meets, here, hold(here.row)));
                }
                lemma_filter_tells(w, p, at, hold);
            }
        }
    }
    // A wildcard becomes a pattern that grows with the query and holds its
    // characters, so it may be one a module does not read (a very long word):
    // its part is a box, and the rest of the query stays.
    let r = s.finish_boxing(plan);
    proof! {
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 && named.len() == 0 {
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

verus! {

/// What `opentide_datadog::reading` reads a text as: `None` where it does not
/// parse, and `Some(None)` where it has no clause.
pub uninterp spec fn tree_of(query: Text) -> Option<Option<Part>>;

/// What a query is asked of where a module reads a row of the events.
pub open spec fn asked_of(w: World, query: Text, surface: Surface, row: Record) -> Asked {
    Asked { env: w.env, own: w.module.tokenizers, query, surface, row }
}

/// Whether a plan gives, in every run, the events that a query finds, in their
/// order. It stops only where the reading of the events does.
pub open spec fn keeps(p: means::Plan, query: Text, surface: Surface, part: Part) -> bool {
    p matches means::Plan::Filter { input, .. } && (*input matches means::Plan::Source {
        names,
        clock,
        window,
    } && names == seq!["events"@] && clock == means::Choice::Set(Clock::Time) && window is Run)
        && forall|w: World, at: Scope|
        admits(w.module, w.env) ==> #[trigger] table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                kept(rows, |row: Record| holds(asked_of(w, query, surface, row), part)),
            ),
        }
}

/// The contract of a query has one answer: two plans that both keep it give the
/// same table in every run. A contract that a wrong plan also meets would not
/// show that.
proof fn lemma_one_answer(
    query: Text,
    surface: Surface,
    part: Part,
    one: means::Plan,
    other: means::Plan,
    w: World,
    at: Scope,
)
    requires
        keeps(one, query, surface, part),
        keeps(other, query, surface, part),
        admits(w.module, w.env),
    ensures
        table(w, one, at) == table(w, other, at),
{
    assert(*one->Filter_input == *other->Filter_input);
}

/// One plan is found by its name.
proof fn lemma_member_of_one(name: Seq<char>, of: formal::Json)
    ensures
        member(seq![(name, of)], name) == Some(of),
{
    reveal_with_fuel(member, 2);
}

} // verus!
/// A session on a query, told of every connective in it before anything is made
/// of it.
#[verus_spec(r =>
    ensures
        r.named().len() == 0,
)]
fn session<'q>(profile: &'static Profile, query: &'q str, part: &Part) -> Session<'q> {
    let mut s = Session::new(profile, query);
    connectives(&mut s, part);
    s
}

/// Tells the session of every connective in a query.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
    decreases *part,
)]
fn connectives(s: &mut Session<'_>, part: &Part) {
    let (what, of) = match &part.says {
        Says::Or(of) => {
            proof! {
                assert(is_smaller_than_lexicographic((*of,), (part.says,)));
                assert(is_smaller_than_lexicographic((part.says,), (*part,)));
            }
            (Connective::Any, of)
        }
        Says::And(of) => {
            proof! {
                assert(is_smaller_than_lexicographic((*of,), (part.says,)));
                assert(is_smaller_than_lexicographic((part.says,), (*part,)));
            }
            (Connective::All, of)
        }
        Says::Not(of) => {
            let places = vec![s.place(of.at)];
            let at = s.place(part.at);
            s.connective(at, Connective::Not, &places);
            return connectives(s, of);
        }
        Says::Clause(field, value) => return values(s, field, value),
        _ => return,
    };
    let mut places: Vec<ByteSpan> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec())]
    for one in of {
        places.push(s.place(one.at));
    }
    let at = s.place(part.at);
    s.connective(at, what, &places);
    proof_decl! { let ghost named = s.named(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            s.named() == named,
            iter.seq() == of@.map_values(|below: Part| &below),
            is_smaller_than_lexicographic((*of,), (*part,)),
    ))]
    for below in of {
        proof! {
            lemma_element(*of, iter.index() as int);
            assert(*below == of@[iter.index() as int]);
        }
        connectives(s, below);
    }
}

/// The same of the values of a clause. The outermost one is where the clause is:
/// the clause as a whole is what an operator around it takes.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
)]
fn values(s: &mut Session<'_>, field: &Field, value: &Written) {
    match target(field) {
        Some(name) => {
            if !(name.as_str() == "_exists_" || name.as_str() == "_missing_") {
                connected(s, Some(name.as_str()), value);
            }
        }
        None => connected(s, None, value),
    }
}

#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
    decreases *value,
)]
fn connected(s: &mut Session<'_>, name: Option<&str>, value: &Written) {
    let (what, of) = match &value.asks {
        Asks::Or(of) => {
            // Texts make one test.
            if plain(name, of.as_slice()).is_some() {
                return;
            }
            proof! {
                assert(is_smaller_than_lexicographic((*of,), (value.asks,)));
                assert(is_smaller_than_lexicographic((value.asks,), (*value,)));
            }
            (Connective::Any, of)
        }
        Asks::And(of) => {
            proof! {
                assert(is_smaller_than_lexicographic((*of,), (value.asks,)));
                assert(is_smaller_than_lexicographic((value.asks,), (*value,)));
            }
            (Connective::All, of)
        }
        Asks::Not(of) => {
            let places = vec![s.place(of.at)];
            let at = s.place(value.at);
            s.connective(at, Connective::Not, &places);
            return connected(s, name, of);
        }
        _ => return,
    };
    let mut places: Vec<ByteSpan> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec())]
    for one in of {
        places.push(s.place(one.at));
    }
    let at = s.place(value.at);
    s.connective(at, what, &places);
    proof_decl! { let ghost named = s.named(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            s.named() == named,
            iter.seq() == of@.map_values(|below: Written| &below),
            is_smaller_than_lexicographic((*of,), (*value,)),
    ))]
    for below in of {
        proof! {
            lemma_value(*of, iter.index() as int);
            assert(*below == of@[iter.index() as int]);
        }
        connected(s, name, below);
    }
}

verus! {

/// An element of a list is within it.
proof fn lemma_element(of: Vec<Part>, i: int)
    requires
        0 <= i < of@.len(),
    ensures
        is_smaller_than_lexicographic((of@[i],), (of,)),
{
}

/// The same of the values of a field.
proof fn lemma_value(of: Vec<Written>, i: int)
    requires
        0 <= i < of@.len(),
    ensures
        is_smaller_than_lexicographic((of@[i],), (of,)),
{
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    /// The session is told of every connective, so a plan that has none of a
    /// query's is not taken for it.
    #[test]
    fn a_plan_without_the_connectives_is_no_module_of_the_query() {
        for (query, lost) in [
            ("a OR b", true),
            ("a b", true),
            ("-a", true),
            ("@a:(-x)", true),
            ("@a:(x* AND y)", true),
            ("@a:((x AND z) OR y)", true),
            ("a", false),
            // Texts of one field make one test.
            ("@a:(x OR y)", false),
        ] {
            let part = reading::read(query).unwrap().unwrap();
            let s = session(profile().unwrap(), query, &part);
            let done = s.finish(Plan::source(&["events".to_owned()])).unwrap();
            assert_eq!(done.gave_up.is_some(), lost, "{query}");
        }
    }
}
