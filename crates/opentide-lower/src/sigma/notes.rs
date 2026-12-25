//! What the session is told of a rule beside its module: the connectives and stages that its text
//! has, which `seal` looks for in the module, and what the module leaves out and why.
//!
//! Verus: out of scope (rule 4): sentences for a person, and places that `seal` checks

use opentide_core::ByteSpan;
use opentide_sigma::rule::{Condition, Document, Expr, Of, Search, What};

use super::detection::{Added, is_for};
use super::search::{DEEP, first, reached, too_many};
use crate::seal::Connective;
use crate::session::Session;

/// Tells the session what the file's text has: each condition and correlation is a stage, and each
/// operator a connective.
pub(super) fn tell_document(session: &mut Session<'_>, document: &Document) {
    if document.action.is_some() {
        // It is one box.
        session.stage(document.at);
        return;
    }
    let (searches, conditions) = match &document.what {
        What::Detection(of) => (&of.searches, &of.conditions),
        What::Filter(of) => (&of.searches, &of.conditions),
        What::Correlation(of) => {
            session.stage(of.at);
            return;
        }
    };
    for search in searches {
        tell_search(session, &search.of);
    }
    // A filter of several conditions is one question, about no one of them: `condition` as a
    // whole is its stage.
    match conditions.at {
        Some(at) if conditions.of.len() > 1 && matches!(document.what, What::Filter(_)) => {
            session.stage(at);
        }
        _ => {
            for condition in &conditions.of {
                session.stage(condition.at);
                tell(session, &condition.expr);
            }
        }
    }
}

/// Tells the session every connective of an expression.
fn tell(session: &mut Session<'_>, expr: &Expr) {
    let (what, parts): (_, &[Expr]) = match expr {
        Expr::Or(_, of) => (Connective::Any, of),
        Expr::And(_, of) => (Connective::All, of),
        Expr::Not(_, of) => (Connective::Not, std::slice::from_ref(of)),
        Expr::Selector { .. } | Expr::Name(_) | Expr::Unread(_) => return,
    };
    let places: Vec<ByteSpan> = parts.iter().map(Expr::at).collect();
    session.connective(expr.at(), what, &places);
    for part in parts {
        tell(session, part);
    }
}

/// Tells it those of a search: a map is an AND, a list of maps an OR, and `|all` an AND of the
/// values.
fn tell_search(session: &mut Session<'_>, what: &Of) {
    match what {
        Of::Every(at, fields) => {
            if fields.len() > 1 {
                let places: Vec<ByteSpan> = fields.iter().map(|f| f.at).collect();
                session.connective(*at, Connective::All, &places);
            }
            for field in fields {
                if field.values.len() > 1 && field.modifiers.iter().any(|m| m.text == "all") {
                    let places: Vec<ByteSpan> = field.values.iter().map(|v| v.at).collect();
                    session.connective(field.at, Connective::All, &places);
                }
            }
        }
        Of::Either(at, items) => {
            if items.len() > 1 {
                let places: Vec<ByteSpan> = items.iter().map(place).collect();
                session.connective(*at, Connective::Any, &places);
            }
            for item in items {
                tell_search(session, item);
            }
        }
        Of::Keywords(..) | Of::Unread(_) => {}
    }
}

/// Where the predicate of a search says it is: a map or a list of one is that one.
fn place(of: &Of) -> ByteSpan {
    match of {
        Of::Every(_, fields) if fields.len() == 1 => fields.first().map_or(of.at(), |f| f.at),
        Of::Either(_, items) if items.len() == 1 => items.first().map_or(of.at(), place),
        other => other.at(),
    }
}

/// Says what the module of some rules leaves out and why, and which filters of the context it
/// reads. `own` is the file's documents; a rule of another file is told in its own.
pub(super) fn tell_left_out(
    session: &mut Session<'_>,
    own: &[Document],
    rules: &[&Document],
    filters: &[Added<'_>],
) {
    for document in own {
        let What::Detection(of) = &document.what else {
            continue;
        };
        if document.action.is_some() || !rules.iter().any(|rule| std::ptr::eq(*rule, document)) {
            continue;
        }
        if let Some(at) = of.logsource.definition {
            let why = "what must be configured for the log to exist, in words";
            session.leave_out(at, why);
        }
        if let Some(at) = of.timeframe {
            session.leave_out(at, "only the aggregations of Sigma 1 read a time frame");
        }
        unused_searches(session, &of.searches, &of.conditions.of, false);
    }
    for added in filters {
        let read = rules.iter().any(|document| {
            matches!(&document.what, What::Detection(of)
                if document.action.is_none() && is_for(added.of, document, &of.logsource))
        });
        if added.file.is_some() {
            if read {
                session.used(added.name.clone());
            }
        } else if read {
            unused_searches(session, &added.of.searches, &added.of.conditions.of, true);
        } else {
            session.leave_out(added.at, "a filter for none of these rules");
        }
    }
}

/// Whether the module has a search, by its place.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Has {
    /// No condition names it.
    No,
    /// Only a part that is a box does.
    Boxed,
    Yes,
}

/// Says of each search that is not in the module why. An aggregation in a filter is a box in place
/// of its condition, and so are several conditions of a filter; `filter` says whose they are.
fn unused_searches(
    session: &mut Session<'_>,
    searches: &[Search],
    conditions: &[Condition],
    filter: bool,
) {
    let mut has = vec![Has::No; searches.len()];
    let many = too_many(searches, conditions) || filter && conditions.len() != 1;
    for condition in conditions {
        let boxed = many || filter && condition.aggregation.is_some();
        note(searches, &condition.expr, 0, boxed, &mut has);
    }
    for (search, has) in searches.iter().zip(has) {
        let why = match has {
            Has::No => "no condition names this search",
            Has::Boxed => "only a part that is a box names this search",
            Has::Yes => continue,
        };
        let at = ByteSpan::new(search.name.at.start, search.of.at().end);
        session.leave_out(at, why);
    }
}

/// Notes the searches that an expression names.
fn note(searches: &[Search], expr: &Expr, deep: usize, boxed: bool, has: &mut [Has]) {
    let mut found = |all: Vec<usize>| {
        let now = if boxed { Has::Boxed } else { Has::Yes };
        for n in all {
            if let Some(one) = has.get_mut(n) {
                *one = now.max(*one);
            }
        }
    };
    let boxed = boxed || deep >= DEEP;
    match expr {
        Expr::Or(_, of) | Expr::And(_, of) => {
            for one in of {
                note(searches, one, deep + 1, boxed, has);
            }
        }
        Expr::Not(_, of) => note(searches, of, deep + 1, boxed, has),
        Expr::Name(name) => found(first(searches, &name.text).into_iter().collect()),
        Expr::Selector { pattern, .. } => found(reached(searches, pattern.as_deref())),
        Expr::Unread(_) => {}
    }
}
