//! What the session is told of a rule beside its module: the connectives and stages that its text
//! has, which `seal` looks for in the module, and what the module leaves out and why.
//!
//! Verus: out of scope (rule 4): sentences for a person, and places that `seal` checks

use opentide_core::ByteSpan;
use opentide_sigma::rule::{Condition, Correlation, Document, Expr, Of, Search, What};
use vstd::prelude::*;

use super::detection::{Added, for_rule, is_for, too_many};
use super::search::{DEEP, first, reached};
use crate::seal::Connective;
use crate::session::Session;

/// Tells the session what the file's text has: each condition and correlation is a stage, and each
/// operator a connective.
// unproved(pending #5454)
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

/// Something that the session is told of a rule beside its module.
#[verus_verify]
pub(super) enum Note {
    /// A part of the text that the module does not have, and why.
    Left(ByteSpan, &'static str),
    /// A part of the context that was read, by its name.
    Read(String),
}

/// Tells the session, which has the plans that it had.
#[verus_spec(
    ensures
        final(session).named() == old(session).named(),
)]
pub(super) fn tell_all(session: &mut Session<'_>, notes: Vec<Note>) {
    proof_decl! { let ghost named = session.named(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            session.named() == named,
    ))]
    for note in notes {
        match note {
            Note::Left(at, why) => session.leave_out(at, why),
            Note::Read(name) => session.used(name),
        }
    }
}

/// What the module of some rules leaves out and why, and which filters of the context it reads.
/// `own` is the file's documents; a rule of another file is told in its own.
// unproved(pending #5454)
#[verus_verify(external_body)]
pub(super) fn left_out(own: &[Document], rules: &[&Document], filters: &[Added<'_>]) -> Vec<Note> {
    let mut notes = Vec::new();
    // Each rule that is lowered, and whether it is too large to be lowered with its filters.
    let sized: Vec<_> = rules
        .iter()
        .filter_map(|rule| match &rule.what {
            What::Detection(of) if rule.action.is_none() => {
                let theirs = for_rule(filters, rule, &of.logsource);
                Some((*rule, of, too_many(of, &theirs)))
            }
            _ => None,
        })
        .collect();
    for document in own {
        let Some(&(_, of, many)) = sized
            .iter()
            .find(|(rule, ..)| std::ptr::eq(*rule, document))
        else {
            continue;
        };
        if let Some(at) = of.logsource.definition {
            let why = "what must be configured for the log to exist, in words";
            notes.push(Note::Left(at, why));
        }
        if let Some(at) = of.timeframe {
            notes.push(Note::Left(
                at,
                "only the aggregations of Sigma 1 read a time frame",
            ));
        }
        unused_searches(&mut notes, &of.searches, &of.conditions.of, many, false);
    }
    for added in filters {
        // Whether each rule that the filter is for is too large: no plan of one has the filter.
        let readers: Vec<bool> = sized
            .iter()
            .filter(|(rule, of, _)| is_for(added.of, rule, &of.logsource))
            .map(|(.., many)| *many)
            .collect();
        let read = !readers.is_empty();
        if added.file.is_some() {
            if read {
                notes.push(Note::Read(added.name.clone()));
            }
        } else if read {
            let boxed = readers.iter().all(|many| *many);
            if let Some(at) = added.of.conditions.at.filter(|_| boxed) {
                notes.push(Note::Left(
                    at,
                    "the rule and its filters are too large to be lowered",
                ));
            }
            let of = &added.of.conditions.of;
            unused_searches(
                &mut notes,
                &added.of.searches,
                of,
                boxed || of.len() != 1,
                true,
            );
        } else {
            notes.push(Note::Left(added.at, "a filter for none of these rules"));
        }
    }
    notes
}

/// What the plan of a correlation does not read of its condition, and why. `more` says that it asks
/// for more than the condition does.
// unproved(pending #5454)
pub(super) fn unread_of(of: &Correlation, more: bool) -> Vec<Note> {
    let (Some(kind), Some(condition)) = (&of.kind, &of.condition) else {
        return Vec::new();
    };
    let mut notes = Vec::new();
    if more {
        let why = "`temporal_ordered` asks for all of its rules, in their order";
        notes.push(Note::Left(condition.at, why));
    } else if matches!(
        kind.text.as_str(),
        "event_count" | "temporal" | "temporal_ordered"
    ) {
        let why = "a type that counts events or rules reads no field";
        notes.extend(
            condition
                .fields
                .iter()
                .map(|field| Note::Left(field.at, why)),
        );
    }
    notes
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

/// Says of each search that is not in the module why. `all_boxed` says that no condition is
/// lowered. An aggregation in a filter is a box in place of its condition; `filter` says whose
/// they are.
// unproved(pending #5454)
fn unused_searches(
    notes: &mut Vec<Note>,
    searches: &[Search],
    conditions: &[Condition],
    all_boxed: bool,
    filter: bool,
) {
    let mut has = vec![Has::No; searches.len()];
    for condition in conditions {
        let boxed = all_boxed || filter && condition.aggregation.is_some();
        note(searches, &condition.expr, 0, boxed, &mut has);
    }
    for (search, has) in searches.iter().zip(has) {
        let why = match has {
            Has::No => "no condition names this search",
            Has::Boxed => "only a part that is a box names this search",
            Has::Yes => continue,
        };
        let at = ByteSpan::new(search.name.at.start, search.of.at().end);
        notes.push(Note::Left(at, why));
    }
}

/// Notes the searches that an expression names.
// unproved(pending #5454)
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
