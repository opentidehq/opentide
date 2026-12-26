//! S1QL 2.0 and SentinelOne's `PowerQuery`, lowered to the detection MIR.
//!
//! A STAR custom rule's body (`s1ql`, [`lower`]) is one filter over single
//! events: `PowerQuery`'s initial filter. A hunt (`powerquery`,
//! [`lower_search`]) is that filter and `| command` stages. Both read the same
//! tree and share the filter's expressions (`expr`), and each has a profile of
//! its own, which `data/catalogs/s1ql/mir/` writes.
//!
//! What is proved: the module of a rule body's filter (`alerting`) gives an event
//! exactly when the filter holds for it, as `meaning` defines that, where the module
//! is the draft as it was made. The rest is driven from `rowan` trees, and what it
//! gives is what `crate::seal`, which is proved, lets through.

mod arithmetic;
mod arrays;
mod call;
mod calls;
mod combine;
mod compare;
mod compared;
mod expr;
mod filter;
mod group;
mod kind;
mod literal;
#[cfg(verus_keep_ghost)]
pub mod meaning;
mod never;
mod numbers;
mod parse;
mod pipeline;
mod place;
mod powerquery;
mod shared;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::reading::{self, Against, Form, Literal, Part, Says, Sign};
use opentide_s1ql::{SyntaxKind, SyntaxNode, ast};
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

use expr::{Lower, spanned, strip};
#[cfg(verus_keep_ghost)]
use meaning::{Asked, holds, steady};
use never::{NO_NULL, nothing};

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
pub fn lower_search(query: &str) -> Result<Lowered, Refused> {
    let profile = search_profile().map_err(|wrong| Refused::Syntax(None, wrong.0.clone()))?;
    let (root, error) = opentide_s1ql::tree(query, true);
    if let Some((_, says, at)) = error {
        return Err(Refused::Syntax(Some(at), says));
    }
    let Some(parsed) = ast::Query::cast(root.clone()) else {
        return Err(Refused::Empty);
    };
    let initial = parsed.expr();
    let stages: Vec<ast::Stage> = parsed.stages().collect();
    if initial.is_none() && stages.is_empty() {
        return Err(Refused::Empty);
    }
    let mut lower = Lower::new(Session::new(profile, query), query, true);
    outline(&root, &mut lower.session);
    for node in root.descendants() {
        if let Some(stage) = ast::Stage::cast(node) {
            lower.session.stage(spanned(stage.syntax()));
            // It raises the limits wherever it stands.
            lower.nolimit |= matches!(stage, ast::Stage::NolimitStage(_));
        }
    }
    let whole = ByteSpan::new(0, query.len());
    let (table, _) = lower.pipeline(initial, &stages, false, whole);
    lower.session.finish_boxing(table.plan)
}

/// The module of a rule body: the events the filter keeps.
///
/// # Errors
///
/// A query that does not parse, or has no expression.
// unproved(library): it hands the tree of a text to `alerting`, and tells the session what
// the tree has
pub fn lower(query: &str) -> Result<Lowered, Refused> {
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.0.clone()))?;
    let (root, error) = opentide_s1ql::tree(query, false);
    if let Some((_, says, at)) = error {
        return Err(Refused::Syntax(Some(at), says));
    }
    let Some(filter) = ast::Query::cast(root.clone()).and_then(|query| query.expr()) else {
        return Err(Refused::Empty);
    };
    let mut session = Session::new(profile, query);
    outline(&root, &mut session);
    let part = reading::read(&filter);
    aside(&part, &mut session);
    alerting(session, query, &part)
}

verus! {

/// What a filter is asked of an event in a module.
spec fn asked_of(w: World, query: &str, here: Scope, row: Record) -> Asked {
    Asked {
        env: w.env,
        own: w.module.tokenizers,
        language: "s1ql"@,
        query: query@,
        row,
        run: w.run,
        elements: here.elements,
        found: Seq::empty(),
    }
}

/// Whether a plan gives, in every run, the events that meet a filter, in their order.
spec fn keeps(p: means::Plan, query: &str, part: Part) -> bool {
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
spec fn reads_all(p: means::Plan) -> bool {
    p matches means::Plan::Source { names, clock, window } && names == seq!["events"@] && clock
        == means::Choice::Set(Clock::Time) && window is Run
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

/// Tells the session the parts of a filter that match nothing whatever the event has,
/// which a module says as `false`.
// unproved(pending #5247): it only records; which parts, `nothing` is proved to say
fn aside(of: &Part, session: &mut Session<'_>) {
    let mut open = vec![of];
    while let Some(next) = open.pop() {
        if let Some(because) = nothing(next) {
            session.leave_out(next.at, because);
            continue;
        }
        if let Says::Compare(_, _, Against::List(values)) = &next.says {
            for (value, at) in values {
                if matches!(value, Literal::Null) {
                    session.leave_out(*at, NO_NULL);
                }
            }
        }
        open.extend(inside(next));
    }
}

/// The parts right inside a part.
// unproved(pending #5247): it gives the parts of each form
fn inside(of: &Part) -> Vec<&Part> {
    match &of.says {
        Says::All(parts) | Says::Any(parts) | Says::Each(_, parts) | Says::Call(_, _, parts) => {
            parts.iter().collect()
        }
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => vec![of],
        Says::Math(a, _, b) => vec![a, b],
        Says::Choose(when, a, b) => vec![when, a, b],
        Says::Compare(of, _, Against::Part(with)) => vec![of, with],
        Says::Compare(of, _, Against::List(_)) => vec![of],
        _ => Vec::new(),
    }
}

/// Whether a hunt's filter means what a rule body does. A hunt has more: the fields of a
/// shortcut, a table of values in parentheses, and `== null`.
// unproved(pending #5247): it goes when a hunt's filter is proved whole
fn as_a_rule(of: &Part) -> bool {
    let mut open = vec![of];
    while let Some(next) = open.pop() {
        let more = match &next.says {
            Says::Shortcut | Says::Other(Form::Subquery) => true,
            Says::Compare(_, Sign::Eq, Against::Part(with)) => {
                matches!(with.says, Says::Literal(Literal::Null))
            }
            _ => false,
        };
        if more {
            return false;
        }
        open.extend(inside(next));
    }
    true
}

/// Tells the session every connective the query writes, from the tree and
/// before anything is made of it: a chain of one connective is one, whatever
/// its parentheses. An `or` that chooses a value is no connective.
fn outline(root: &SyntaxNode, session: &mut Session<'_>) {
    for node in root.descendants() {
        let Some(expr) = ast::Expr::cast(node.clone()) else {
            continue;
        };
        match &expr {
            ast::Expr::AndExpr(_) | ast::Expr::OrExpr(_) => {
                if continues(&node) {
                    continue;
                }
                let what = if node.kind() == SyntaxKind::AND_EXPR {
                    Connective::All
                } else {
                    Connective::Any
                };
                let parts = expr::operands(&expr);
                if what == Connective::Any
                    && is_a_value(&node)
                    && !parts.iter().all(expr::is_predicate)
                {
                    continue;
                }
                let parts: Vec<ByteSpan> =
                    parts.iter().map(|part| spanned(part.syntax())).collect();
                session.connective(spanned(&node), what, &parts);
            }
            ast::Expr::PrefixExpr(prefix) if expr::negates(prefix) => {
                if let Some(operand) = prefix.operand() {
                    let of = spanned(strip(operand).syntax());
                    session.connective(spanned(&node), Connective::Not, &[of]);
                }
            }
            _ => {}
        }
    }
}

/// Whether an expression stands where its value is asked, and not whether it holds:
/// in a comparison, in arithmetic, as an argument, as a branch of a ternary.
// unproved(library): it reads a `rowan` tree
fn is_a_value(node: &SyntaxNode) -> bool {
    let mut of = node.clone();
    while let Some(parent) = of.parent() {
        match parent.kind() {
            SyntaxKind::PAREN_EXPR => of = parent,
            SyntaxKind::PREFIX_EXPR => {
                return !ast::PrefixExpr::cast(parent).is_some_and(|of| expr::negates(&of));
            }
            SyntaxKind::TERNARY_EXPR => {
                return ast::TernaryExpr::cast(parent)
                    .and_then(|of| of.condition())
                    .is_none_or(|condition| *condition.syntax() != of);
            }
            kind => {
                return matches!(
                    kind,
                    SyntaxKind::COMPARISON
                        | SyntaxKind::ADD_EXPR
                        | SyntaxKind::MUL_EXPR
                        | SyntaxKind::ARG_LIST
                        | SyntaxKind::METHOD_CALL
                );
            }
        }
    }
    false
}

/// Whether a chain's node is a part of a chain of the same connective.
fn continues(node: &SyntaxNode) -> bool {
    let mut above = node.parent();
    while let Some(parent) = above {
        if parent.kind() != SyntaxKind::PAREN_EXPR {
            return parent.kind() == node.kind();
        }
        above = parent.parent();
    }
    false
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
