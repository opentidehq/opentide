//! A rule's condition over its search identifiers, as a predicate.
//!
//! Verus: out of scope (rule 4): it reads what `opentide-sigma` made of a `rowan` tree

use std::collections::HashSet;

use opentide_core::ByteSpan;
use opentide_core::datasets::glob_matches;
use opentide_sigma::Dialect;
use opentide_sigma::rule::{Expr, Of, Search};

use super::field::{Cannot, Tests};
use crate::form::{Argument, Predicate, Why};
use crate::seal::Connective;
use crate::session::Session;

/// The most searches that the names and patterns of one condition may stand for. Past it, what is
/// left is a box.
const MOST: usize = 2_000;

/// The searches of a rule, while its conditions are read.
pub(super) struct Searches<'r> {
    of: &'r [Search],
    used: HashSet<usize>,
    room: usize,
}

impl<'r> Searches<'r> {
    pub(super) fn new(of: &'r [Search]) -> Self {
        Self {
            of,
            used: HashSet::new(),
            room: MOST,
        }
    }

    /// Those that no condition named.
    pub(super) fn unused(&self) -> impl Iterator<Item = &'r Search> + '_ {
        self.of
            .iter()
            .enumerate()
            .filter(|(n, _)| !self.used.contains(n))
            .map(|(_, search)| search)
    }

    /// The predicate of an expression.
    pub(super) fn expr(
        &mut self,
        session: &mut Session<'_>,
        dialect: Dialect,
        expr: &Expr,
    ) -> Predicate {
        let made = match expr {
            Expr::Or(_, of) => {
                Predicate::some_of(of.iter().map(|e| self.expr(session, dialect, e)).collect())
            }
            Expr::And(_, of) => {
                Predicate::all(of.iter().map(|e| self.expr(session, dialect, e)).collect())
            }
            Expr::Not(_, of) => Predicate::not(self.expr(session, dialect, of)),
            Expr::Name(name) => {
                let found = self.of.iter().position(|s| s.name.text == name.text);
                return self.named(
                    session,
                    dialect,
                    found.into_iter().collect(),
                    name.at,
                    true,
                    &name.text,
                );
            }
            Expr::Selector { at, every, pattern } => {
                let found = self.matching(pattern.as_deref());
                let shown = pattern.as_deref().unwrap_or("them");
                return self.named(session, dialect, found, *at, *every, shown);
            }
            Expr::Unread(at) => {
                let cannot = Cannot("condition".to_owned(), Why::Unsupported);
                return Tests { session, dialect }.cannot(cannot, vec![Argument::Row], *at);
            }
        };
        Tests { session, dialect }.put(made, expr.at())
    }

    /// The identifiers a pattern matches: every one for `them`, and one that starts with `_` only
    /// for a pattern that does.
    fn matching(&self, pattern: Option<&str>) -> Vec<usize> {
        let hidden = pattern.is_some_and(|p| p.starts_with('_'));
        self.of
            .iter()
            .enumerate()
            .filter(|(_, s)| hidden || !s.name.text.starts_with('_'))
            .filter(|(_, s)| pattern.is_none_or(|p| glob_matches(p, &s.name.text)))
            .map(|(n, _)| n)
            .collect()
    }

    /// What some searches stand for where a condition names them.
    fn named(
        &mut self,
        session: &mut Session<'_>,
        dialect: Dialect,
        found: Vec<usize>,
        at: ByteSpan,
        every: bool,
        shown: &str,
    ) -> Predicate {
        let room = self.room.checked_sub(found.len());
        let Some(room) = room.filter(|_| !found.is_empty()) else {
            let why = if found.is_empty() {
                Why::Unresolved
            } else {
                Why::Unsupported
            };
            // The searches it stood for are in the box, so none of them is unused.
            self.used.extend(found);
            let cannot = Cannot(shown.to_owned(), why);
            return Tests { session, dialect }.cannot(cannot, vec![Argument::Row], at);
        };
        self.room = room;
        let mut made = Vec::with_capacity(found.len());
        for n in found {
            let Some(search) = self.of.get(n) else {
                continue;
            };
            self.used.insert(n);
            session.enter(&search.name.text, at, "query");
            made.push(of(&Tests { session, dialect }, &search.of));
            session.leave();
        }
        if made.len() == 1
            && let Some(one) = made.pop()
        {
            return one;
        }
        let made = if every {
            Predicate::all(made)
        } else {
            Predicate::some_of(made)
        };
        Tests { session, dialect }.put(made, at)
    }
}

/// What a search looks for.
fn of(tests: &Tests<'_, '_>, what: &Of) -> Predicate {
    match what {
        Of::Every(at, fields) => match fields.as_slice() {
            [one] => tests.field(one),
            all => tests.put(
                Predicate::all(all.iter().map(|f| tests.field(f)).collect()),
                *at,
            ),
        },
        Of::Either(at, items) => match items.as_slice() {
            [one] => of(tests, one),
            all => tests.put(
                Predicate::some_of(all.iter().map(|item| of(tests, item)).collect()),
                *at,
            ),
        },
        Of::Keywords(at, values) => tests.plain_keywords(values, *at),
        Of::Unread(at) => tests.cannot(
            Cannot("search".to_owned(), Why::Unsupported),
            vec![Argument::Row],
            *at,
        ),
    }
}

/// Tells the session every connective of an expression.
pub(super) fn tell(session: &mut Session<'_>, expr: &Expr) {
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
pub(super) fn tell_search(session: &mut Session<'_>, what: &Of) {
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
