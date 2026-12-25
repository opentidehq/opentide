//! A rule's condition over its search identifiers, as a predicate.
//!
//! Verus: out of scope (rule 4): it reads what `opentide-sigma` made of a `rowan` tree

use std::collections::HashSet;

use opentide_core::ByteSpan;
use opentide_core::datasets::glob_matches;
use opentide_sigma::Dialect;
use opentide_sigma::rule::{Expr, Of, Search};

use super::field::Tests;
use super::what::Cannot;
use crate::form::{Argument, Predicate, Why};
use crate::seal::Connective;
use crate::session::Session;

/// The most searches that the names and patterns of one condition may stand for. Past it, what is
/// left is a box.
const MOST: usize = 2_000;

/// How deep the operators of a condition, and the lists of a search, may nest: a module nests 64
/// levels, and each operator takes two. Past it, what is inside is a box.
const DEEP: usize = 12;

/// The searches of a rule, while its conditions are read.
pub(super) struct Searches<'r> {
    of: &'r [Search],
    used: HashSet<usize>,
    /// Those named in a part that is a box.
    boxed: HashSet<usize>,
    room: usize,
}

impl<'r> Searches<'r> {
    pub(super) fn new(of: &'r [Search]) -> Self {
        Self {
            of,
            used: HashSet::new(),
            boxed: HashSet::new(),
            room: MOST,
        }
    }

    /// Says of each search that is not in the module why.
    pub(super) fn leave_out_unused(&self, session: &mut Session<'_>) {
        for (n, search) in self.of.iter().enumerate() {
            if self.used.contains(&n) {
                continue;
            }
            let at = ByteSpan::new(search.name.at.start, search.of.at().end);
            let why = if self.boxed.contains(&n) {
                "only a part that is a box names this search"
            } else {
                "no condition names this search"
            };
            session.leave_out(at, why);
        }
    }

    /// Notes the searches that an expression names, which becomes a box.
    fn note_boxed(&mut self, expr: &Expr) {
        match expr {
            Expr::Or(_, of) | Expr::And(_, of) => of.iter().for_each(|e| self.note_boxed(e)),
            Expr::Not(_, of) => self.note_boxed(of),
            Expr::Name(name) => {
                let found = self.of.iter().position(|s| s.name.text == name.text);
                self.boxed.extend(found);
            }
            Expr::Selector { pattern, .. } => {
                let found = self.matching(pattern.as_deref());
                self.boxed.extend(found);
            }
            Expr::Unread(_) => {}
        }
    }

    /// The predicate of an expression.
    pub(super) fn expr(
        &mut self,
        session: &mut Session<'_>,
        dialect: Dialect,
        expr: &Expr,
    ) -> Predicate {
        self.nested(session, dialect, expr, 0)
    }

    fn nested(
        &mut self,
        session: &mut Session<'_>,
        dialect: Dialect,
        expr: &Expr,
        deep: usize,
    ) -> Predicate {
        let made = match expr {
            Expr::Or(at, _) | Expr::And(at, _) | Expr::Not(at, _) if deep == DEEP => {
                self.note_boxed(expr);
                let cannot = Cannot("condition".to_owned(), Why::Unsupported);
                return Tests { session, dialect }.cannot(cannot, vec![Argument::Row], *at);
            }
            Expr::Or(_, of) => Predicate::some_of(
                of.iter()
                    .map(|e| self.nested(session, dialect, e, deep + 1))
                    .collect(),
            ),
            Expr::And(_, of) => Predicate::all(
                of.iter()
                    .map(|e| self.nested(session, dialect, e, deep + 1))
                    .collect(),
            ),
            Expr::Not(_, of) => Predicate::not(self.nested(session, dialect, of, deep + 1)),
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
            self.boxed.extend(found);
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
            made.push(of(&Tests { session, dialect }, &search.of, 0));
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
fn of(tests: &Tests<'_, '_>, what: &Of, deep: usize) -> Predicate {
    match what {
        Of::Either(at, items) if deep == DEEP / 3 && items.len() > 1 => tests.cannot(
            Cannot("search".to_owned(), Why::Unsupported),
            vec![Argument::Row],
            *at,
        ),
        Of::Every(at, fields) => match fields.as_slice() {
            [one] => tests.field(one),
            all => tests.put(
                Predicate::all(all.iter().map(|f| tests.field(f)).collect()),
                *at,
            ),
        },
        Of::Either(at, items) => match items.as_slice() {
            [one] => of(tests, one, deep),
            all => tests.put(
                Predicate::some_of(all.iter().map(|item| of(tests, item, deep + 1)).collect()),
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
