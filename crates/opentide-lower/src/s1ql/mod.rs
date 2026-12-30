//! S1QL 2.0 and SentinelOne's `PowerQuery`, lowered to the detection MIR.
//!
//! A STAR custom rule's body (`s1ql`, [`lower`]) is one filter over single
//! events: `PowerQuery`'s initial filter. A hunt (`powerquery`,
//! [`lower_search`]) is that filter and `| command` stages. Both read the same
//! tree and share the filter's expressions (`expr`), and each has a profile of
//! its own, which `data/catalogs/s1ql/mir/` writes.
//!
//! Verus: out of scope (rule 4): the lowering is driven from `rowan` trees, and
//! what it gives is what `crate::seal`, which is proved, lets through

mod arithmetic;
mod arrays;
mod call;
mod combine;
mod compare;
mod expr;
mod group;
mod literal;
mod parse;
mod pipeline;

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use opentide_s1ql::{SyntaxKind, SyntaxNode, ast};

use crate::form::Plan;
use crate::profile::{Profile, Wrong};
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};

use expr::{Ctx, Lower, spanned, strip};

/// The source of a rule or a hunt that names none.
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
pub fn lower(query: &str) -> Result<Lowered, Refused> {
    let profile = profile().map_err(|wrong| Refused::Syntax(None, wrong.0.clone()))?;
    let (root, error) = opentide_s1ql::tree(query, false);
    if let Some((_, says, at)) = error {
        return Err(Refused::Syntax(Some(at), says));
    }
    let Some(filter) = ast::Query::cast(root.clone()).and_then(|query| query.expr()) else {
        return Err(Refused::Empty);
    };
    let mut lower = Lower::new(Session::new(profile, query), query, false);
    outline(&root, &mut lower.session);
    let filter = strip(filter);
    let at = spanned(filter.syntax());
    let meets = lower.pred(&filter, Ctx::Filter);
    let main = Plan::source(&[SOURCE.to_owned()]).filter(meets).at(at, &[]);
    lower.session.finish_boxing(main)
}

/// Tells the session every connective the query writes, from the tree and
/// before anything is made of it: a chain of one connective is one, whatever
/// its parentheses.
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
                let parts: Vec<ByteSpan> = expr::operands(&expr)
                    .iter()
                    .map(|part| spanned(part.syntax()))
                    .collect();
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
