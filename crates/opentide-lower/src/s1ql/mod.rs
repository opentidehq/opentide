//! S1QL 2.0 and SentinelOne's `PowerQuery`, lowered to the detection MIR.
//!
//! A STAR custom rule's body (`s1ql`, [`lower`]) is one filter over single
//! events: `PowerQuery`'s initial filter. A hunt (`powerquery`,
//! [`lower_search`]) is that filter and `| command` stages. Both are read into plain
//! data (`opentide_s1ql::reading` and `opentide_s1ql::hunt`), share the lowering of
//! an expression (`filter`), and each has a profile of its own, which
//! `data/catalogs/s1ql/mir/` writes.
//!
//! What is proved: the module of a rule body (`lower`) gives an event exactly when
//! its filter holds for it, as `meaning` defines that, where the module is the
//! draft as it was made. The stages of a hunt (`powerquery`) are not, and
//! what they give is what `crate::seal`, which is proved, lets through.

mod calls;
mod compared;
#[cfg(verus_keep_ghost)]
mod excluded;
mod filter;
mod kind;
mod lists;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod never;
mod numbers;
mod outline;
mod place;
mod powerquery;
mod shared;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::ast;
use opentide_s1ql::reading::{self, Against, Literal, Part, Says};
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
use opentide_semantics::value::Record;
use vstd::prelude::*;

use crate::form::Plan;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_plan, module_says, says_plan};
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_within, within};
#[cfg(verus_keep_ghost)]
use crate::told::{kept, tells, true_when};
#[cfg(verus_keep_ghost)]
use crate::words::Clock;

#[cfg(verus_keep_ghost)]
use meaning::{Asked, holds, steady};
use never::{NO_NULL, nothing};
use outline::{outline, spanned};

/// A connective that a query writes: where it is, which it is, and where its
/// parts are.
type Told = (ByteSpan, Connective, Vec<ByteSpan>);

/// The source of a rule or a hunt that names none.
#[verus_verify]
const SOURCE: &str = "events";

/// A profile's own text and the texts it shares, each with the header that
/// names the profile, and `$` in the ids of open values written out.
fn read(name: &str, language: &str, own: &str) -> Result<Profile, Wrong> {
    let header = format!("profile = \"{name}\"\nlanguage = \"{language}\"\n");
    let shared = [
        opentide_dataset::text!("data/catalogs/s1ql/mir/operators.toml"),
        opentide_dataset::text!("data/catalogs/s1ql/mir/functions.toml"),
    ]
    .map(|text| format!("{header}{text}").replace("\"$:", &format!("\"{language}:")));
    Profile::read(&[own, &shared[0], &shared[1]])
}

static S1QL: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
    read(
        "s1ql/1",
        "s1ql",
        opentide_dataset::text!("data/catalogs/s1ql/mir/profile.toml"),
    )
});

/// The profile `s1ql/1`: a rule body.
///
/// # Errors
///
/// What is wrong with its text, which a test finds.
// unproved(library): std reads a profile when it is first asked for
#[verus_verify(external_body)]
pub fn profile() -> Result<&'static Profile, &'static Wrong> {
    S1QL.as_ref()
}

static POWERQUERY: LazyLock<Result<Profile, Wrong>> = LazyLock::new(|| {
    read(
        "powerquery/1",
        "powerquery",
        opentide_dataset::text!("data/catalogs/s1ql/mir/powerquery.toml"),
    )
});

/// The profile `powerquery/1`: a hunt.
///
/// # Errors
///
/// What is wrong with its text, which a test finds.
pub fn search_profile() -> Result<&'static Profile, &'static Wrong> {
    POWERQUERY.as_ref()
}

/// The module of a hunt: the events the initial filter keeps, and what the
/// stages make of them.
///
/// # Errors
///
/// A query that does not parse, or is empty.
// unproved(library): it hands the plain data of a text to `powerquery`, and tells the
// session what the tree has
pub fn lower_search(query: &str) -> Result<Lowered, Refused> {
    let profile = search_profile().map_err(|wrong| Refused::Syntax(None, wrong.0.clone()))?;
    let (root, error) = opentide_s1ql::tree(query, true);
    if let Some((_, says, at)) = error {
        return Err(Refused::Syntax(Some(at), says));
    }
    let Some(parsed) = ast::Query::cast(root.clone()) else {
        return Err(Refused::Empty);
    };
    let Some(hunt) = opentide_s1ql::hunt::read(&parsed) else {
        return Err(Refused::Empty);
    };
    let mut session = Session::new(profile, query);
    outline(&root, &mut session);
    for node in root.descendants() {
        if let Some(stage) = ast::Stage::cast(node) {
            session.stage(spanned(stage.syntax()));
        }
    }
    powerquery::module(session, query, &hunt)
}

/// The module of a rule body: the events the filter keeps.
///
/// # Errors
///
/// A query that does not parse, or has no expression.
#[verus_spec(r =>
    ensures
        tree_of(query@) is None ==> r is Err,
        // A `Syntax` without a place is what a broken profile would be refused with.
        r matches Err(why) ==> why is Long || why matches Refused::Syntax(None, _)
            || tree_of(query@) is None,
        tree_of(query@) matches Some(read) ==> (r matches Ok(it) ==> it.as_drafted
            && it.unread@.len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& keeps(it.module@.plans["main"@], query, read.1)
        }),
)]
pub fn lower(query: &str) -> Result<Lowered, Refused> {
    let profile = match profile() {
        Ok(profile) => profile,
        Err(wrong) => return Err(Refused::Syntax(None, wrong.0.clone())),
    };
    let (told, part) = parsed(query)?;
    let mut session = Session::new(profile, query);
    tell(&mut session, &told);
    aside(&part, &mut session);
    alerting(session, query, &part)
}

/// The tree of a rule body: the connectives that it writes, and its expression.
// unproved(library): `opentide_s1ql` reads a `rowan` tree
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(read) => tree_of(query@) == Some(read),
            Err(_) => tree_of(query@) is None,
        },
)]
fn parsed(query: &str) -> Result<(Vec<Told>, Part), Refused> {
    let (root, error) = opentide_s1ql::tree(query, false);
    if let Some((_, says, at)) = error {
        return Err(Refused::Syntax(Some(at), says));
    }
    let Some(filter) = ast::Query::cast(root.clone()).and_then(|query| query.expr()) else {
        return Err(Refused::Empty);
    };
    Ok((outline::connectives(&root), reading::read(&filter)))
}

/// Tells the session of connectives, in their order.
#[verus_spec(
    ensures
        final(session).named() == old(session).named(),
)]
fn tell(session: &mut Session<'_>, told: &[Told]) {
    proof_decl! { let ghost named = session.named(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            session.named() == named,
    ))]
    for one in told {
        session.connective(one.0, one.1, one.2.as_slice());
    }
}

verus! {

/// What `opentide_s1ql` reads a rule body as: its connectives and its
/// expression. `None` where it does not parse or has no expression.
pub uninterp spec fn tree_of(query: Seq<char>) -> Option<(Vec<Told>, Part)>;

/// What a filter is asked of an event in a module.
pub open spec fn asked_of(w: World, query: &str, here: Scope, row: Record) -> Asked {
    Asked {
        env: w.env,
        own: w.module.tokenizers,
        language: "s1ql"@,
        query: query@,
        row,
        run: w.run,
        elements: place::nameable(here.elements),
        found: Seq::empty(),
    }
}

/// Whether a plan gives, in every run, the events that meet a filter, in their order.
pub open spec fn keeps(p: means::Plan, query: &str, part: Part) -> bool {
    p matches means::Plan::Filter { input, .. } && reads_all(*input) && forall|w: World, at: Scope|
        admits(w.module, w.env) && steady(w.env) ==> #[trigger] table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(
                kept(rows, |row: Record| holds(asked_of(w, query, at, row), part, true)),
            ),
        }
}

/// Whether a plan gives every event.
pub open spec fn reads_all(p: means::Plan) -> bool {
    p matches means::Plan::Source { names, clock, window } && names == seq!["events"@] && clock
        == means::Choice::Set(Clock::Time) && window is Run
}

/// The contract of a rule body has one answer: two plans that both keep it give
/// the same table in every run. A contract that a wrong plan also meets would not
/// show that.
proof fn lemma_one_answer(
    query: &str,
    part: Part,
    one: means::Plan,
    other: means::Plan,
    w: World,
    at: Scope,
)
    requires
        keeps(one, query, part),
        keeps(other, query, part),
        admits(w.module, w.env),
        steady(w.env),
    ensures
        table(w, one, at) == table(w, other, at),
{
    assert(*one->Filter_input == *other->Filter_input);
}

/// One plan is found by its name.
proof fn lemma_one_plan(name: Seq<char>, of: formal::Json)
    ensures
        member(seq![(name, of)], name) == Some(of),
{
    reveal_with_fuel(member, 2);
}

} // verus!

/// The module of a filter that is read: the events that meet it.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why is Long,
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 && s.named().len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& keeps(it.module@.plans["main"@], query, *part)
        },
)]
fn alerting(s: Session<'_>, query: &str, part: &Part) -> Result<Lowered, Refused> {
    let lower = place::Lower {
        s: &s,
        query,
        language: "s1ql",
        found: &[],
    };
    let meets = lower.holds(part, true);
    let at = s.place(part.at);
    let names = [SOURCE.to_owned()];
    let source = Plan::source(&names);
    proof_decl! { let ghost (given, read, condition) = (names@, source.formal(), meets); }
    let filtered = source.filter(meets);
    proof_decl! { let ghost node = filtered.formal(); }
    let main = filtered.at(at, s.via());
    proof_decl! { let ghost (named, written) = (s.named(), main.formal()); }
    let r = s.finish_boxing(main);
    proof! {
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 && named.len() == 0 {
            let module = r->Ok_0.module@;
            assert(named.push(("main"@, written)) =~= seq![("main"@, written)]);
            lemma_one_plan("main"@, written);
            assert(module_says(module, seq![("main"@, written)]));
            assert(module.plans.dom().contains("main"@));
            let p = module.plans["main"@];
            assert(says_plan(written, p));
            lemma_dressed_plan(written, node, p);
            let input = *p->Filter_input;
            assert(says_plan(read, input));
            assert(given.map_values(|n: String| n@) =~= seq!["events"@]);
            assert(reads_all(input));
            assert forall|w: World, here: Scope| admits(w.module, w.env) && steady(w.env) implies #[trigger] table(w, p, here) == match table(w, input, here.part(0)) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok::<Table, Stop>(kept(rows, |row: Record| holds(asked_of(w, query, here, row), *part, true))),
            } by {
                let hold = |row: Record| holds(asked_of(w, query, here, row), *part, true);
                assert forall|scope: Scope| within(scope, here) implies #[trigger] tells(w, p->Filter_condition, scope, hold(scope.row)) by {
                    let q = asked_of(w, query, here, scope.row);
                    assert(lower.fits(q, w, scope));
                    assert(true_when(w, condition, scope, holds(q, *part, true)));
                }
                lemma_filter_within(w, p, here, hold);
            }
        }
    }
    r
}

verus! {

/// How many parts a part is made of, itself counted.
pub(crate) open spec fn weight(of: Part) -> nat
    decreases of, 1nat,
{
    1 + match of.says {
        Says::All(parts) | Says::Any(parts) | Says::Each(_, parts) | Says::Call(
            _,
            _,
            parts,
        ) => weights(parts@),
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => weight(*of),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => weight(*a) + weight(
            *b,
        ),
        Says::Choose(when, a, b) => weight(*when) + weight(*a) + weight(*b),
        Says::Compare(of, _, Against::Part(with)) => weight(*of) + weight(*with),
        Says::Compare(of, _, Against::List(_)) => weight(*of),
        _ => 0,
    }
}

/// The same of a list of them, together.
pub(crate) open spec fn weights(of: Seq<Part>) -> nat
    decreases of, 0nat,
{
    if of.len() == 0 {
        0
    } else {
        weights(of.drop_last()) + weight(of.last())
    }
}

/// The same of the parts that are still to be read.
pub(crate) open spec fn open_weight(of: Seq<&Part>) -> nat
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        open_weight(of.drop_last()) + weight(*of.last())
    }
}

/// Two lists of parts to be read weigh what each does.
pub(crate) proof fn lemma_open_weight(a: Seq<&Part>, b: Seq<&Part>)
    ensures
        open_weight(a + b) == open_weight(a) + open_weight(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_open_weight(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

} // verus!

/// Tells the session the parts of a filter that match nothing whatever the event has,
/// which a module says as `false`.
#[verus_spec(
    ensures
        final(session).named() == old(session).named(),
        final(session).alone() == old(session).alone(),
        final(session).speaks() == old(session).speaks(),
        final(session).cuts() == old(session).cuts(),
        final(session).source() == old(session).source(),
        final(session).follows() == old(session).follows(),
        final(session).call() == old(session).call(),
)]
fn aside(of: &Part, session: &mut Session<'_>) {
    let mut open = vec![of];
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            session.named() == old(session).named(),
            session.alone() == old(session).alone(),
            session.speaks() == old(session).speaks(),
            session.cuts() == old(session).cuts(),
            session.source() == old(session).source(),
            session.follows() == old(session).follows(),
            session.call() == old(session).call(),
        decreases open_weight(open@),
    ))]
    while let Some(next) = open.pop() {
        proof_decl! { let ghost rest = open@; }
        proof! { assert(rest.push(next).drop_last() =~= rest); }
        if let Some(because) = nothing(next) {
            session.leave_out(next.at, because);
            continue;
        }
        if let Says::Compare(_, _, Against::List(values)) = &next.says {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    session.named() == old(session).named(),
                    session.alone() == old(session).alone(),
                    session.speaks() == old(session).speaks(),
                    session.cuts() == old(session).cuts(),
                    session.source() == old(session).source(),
                    session.follows() == old(session).follows(),
                    session.call() == old(session).call(),
                decreases values@.len() - i,
            ))]
            while i < values.len() {
                let (value, at) = &values[i];
                if matches!(value, Literal::Null) {
                    session.leave_out(*at, NO_NULL);
                }
                i += 1;
            }
        }
        let mut more = inside(next);
        proof! { lemma_open_weight(rest, more@); }
        open.append(&mut more);
    }
}

#[cfg(verus_keep_ghost)]
verus! {

/// The parts right inside a part, in the order that the query writes them.
pub open spec fn parts_of(of: Part) -> Seq<Part> {
    match of.says {
        Says::All(parts) | Says::Any(parts) | Says::Each(_, parts) | Says::Call(
            _,
            _,
            parts,
        ) => parts@,
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => seq![*of],
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => seq![*a, *b],
        Says::Choose(when, a, b) => seq![*when, *a, *b],
        Says::Compare(of, _, Against::Part(with)) => seq![*of, *with],
        Says::Compare(of, _, Against::List(_)) => seq![*of],
        _ => Seq::empty(),
    }
}

} // verus!

/// The parts right inside a part.
#[verus_spec(r =>
    ensures
        open_weight(r@) < weight(*of),
        r@.map_values(|part: &Part| *part) == parts_of(*of),
)]
fn inside(of: &Part) -> Vec<&Part> {
    proof! { reveal_with_fuel(open_weight, 4); }
    let r = match &of.says {
        Says::All(parts) | Says::Any(parts) | Says::Each(_, parts) | Says::Call(_, _, parts) => {
            let mut all = Vec::with_capacity(parts.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= parts@.len(),
                    open_weight(all@) == weights(parts@.take(i as int)),
                    all@.map_values(|part: &Part| *part) =~= parts@.take(i as int),
                decreases parts@.len() - i,
            ))]
            while i < parts.len() {
                proof_decl! { let ghost before = all@; }
                all.push(&parts[i]);
                i += 1;
                proof! {
                    assert(all@.drop_last() =~= before);
                    assert(parts@.take(i as int).drop_last() =~= parts@.take(i - 1));
                }
            }
            proof! { assert(parts@.take(i as int) =~= parts@); }
            all
        }
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => {
            let r = vec![&**of];
            proof! { assert(r@.drop_last() =~= Seq::<&Part>::empty()); }
            r
        }
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => {
            let r = vec![&**a, &**b];
            proof! {
                assert(r@.drop_last() =~= seq![&**a]);
                assert(r@.drop_last().drop_last() =~= Seq::<&Part>::empty());
            }
            r
        }
        Says::Choose(when, a, b) => {
            let r = vec![&**when, &**a, &**b];
            proof! {
                assert(r@.drop_last() =~= seq![&**when, &**a]);
                assert(r@.drop_last().drop_last() =~= seq![&**when]);
                assert(r@.drop_last().drop_last().drop_last() =~= Seq::<&Part>::empty());
            }
            r
        }
        Says::Compare(of, _, Against::Part(with)) => {
            let r = vec![&**of, &**with];
            proof! {
                assert(r@.drop_last() =~= seq![&**of]);
                assert(r@.drop_last().drop_last() =~= Seq::<&Part>::empty());
            }
            r
        }
        Says::Compare(of, _, Against::List(_)) => {
            let r = vec![&**of];
            proof! { assert(r@.drop_last() =~= Seq::<&Part>::empty()); }
            r
        }
        _ => Vec::new(),
    };
    proof! { assert(r@.map_values(|part: &Part| *part) =~= parts_of(*of)); }
    r
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the session says an empty module does not keep of the query.
    fn lost(query: &str) -> Option<String> {
        let (root, _) = opentide_s1ql::tree(query, false);
        let mut session = Session::new(profile().unwrap(), query);
        outline(&root, &mut session);
        let empty = Plan::source(&[SOURCE.to_owned()]);
        session.finish(empty).unwrap().gave_up
    }

    /// A module that does not have a connective of its query is refused.
    #[test]
    fn every_connective_is_told_from_the_tree() {
        for (query, connective) in [
            ("a = 1 and b = 2", Some("a = 1 and b = 2")),
            ("(a = 1 or b = 2)", Some("a = 1 or b = 2")),
            ("not (a = 1)", Some("not (a = 1)")),
            ("a = 1", None),
        ] {
            let says = connective.map(|at| format!("the draft does not keep `{at}`"));
            assert_eq!(lost(query), says, "{query}");
        }
    }

    /// An `or` that chooses a value is no connective; one of predicates is, wherever it stands.
    #[test]
    fn an_or_that_chooses_a_value_is_no_connective() {
        for (query, connective) in [
            // A filter's `or` over what is no predicate is a connective.
            ("a = 1 or b", Some("a = 1 or b")),
            ("a or b", Some("a or b")),
            // Where a value is asked, it chooses one.
            ("x = (a or b)", None),
            ("x = (a = 1 or b)", None),
            ("x = (-a or b = 1)", None),
            ("f(a or b) = 1", None),
            // Where a value is asked, and every part holds or not, it is one.
            ("x = (a = 1 or b = 2)", Some("a = 1 or b = 2")),
            (
                "x = (a = 1 or (b = 2 and c = 3))",
                Some("a = 1 or (b = 2 and c = 3)"),
            ),
            ("x = (!a or b = 1)", Some("!a or b = 1")),
            ("x = (not a or b = 1)", Some("not a or b = 1")),
            ("x = ($\"a\" or b = 1)", Some("$\"a\" or b = 1")),
            // An `and` is one wherever it stands.
            ("x = (a and b)", Some("a and b")),
            ("x = (a = 1 and b)", Some("a = 1 and b")),
        ] {
            let says = connective.map(|at| format!("the draft does not keep `{at}`"));
            assert_eq!(lost(query), says, "{query}");
        }
    }

    /// The module keeps every connective of the query: a chain of one is one,
    /// whatever its parentheses, and two are two.
    #[test]
    fn parentheses_lose_no_connective() {
        for query in [
            "(a = 1 and b = 2) and c = 3",
            "((a = 1 or b = 2)) or c = 3",
            "(a = 1 and b = 2) or c = 3",
        ] {
            assert_eq!(lower(query).map(|l| l.gave_up), Ok(None), "{query}");
        }
    }
}
