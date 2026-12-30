//! `join` and `lookup`.
//!
//! Verus: pending #5243

use super::union::fresh;
use crate::form::{Boxed, From, Keys, Limit, Order, Plan, Term, Why};
use crate::kql::Kql;
use crate::kql::tree::{Expr, Join, Says};
use crate::kql::types::{Table, Type};
use crate::words::{BoxRows, JoinKind, MissingKey};
use opentide_core::ByteSpan;
use std::collections::BTreeSet;

/// `$left.a`: its side and its name.
fn sided(of: &Expr) -> Option<(&'static str, &str)> {
    match &of.says {
        Says::Side(true, name) => Some(("left", name)),
        Says::Side(false, name) => Some(("right", name)),
        _ => None,
    }
}

impl Kql<'_> {
    /// `join` and `lookup`.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    pub(super) fn joined(&mut self, left: Table, of: &Join, at: ByteSpan) -> Table {
        let looks_up = of.looks_up;
        let kind = of.kind.as_deref().or(looks_up.then_some("leftouter"));
        let left = Self::unordered(left);
        let Some(right) = &of.right else {
            return self.unlowered("join", at, left, BoxRows::Any);
        };
        let right = self.source(right);
        let right = Self::unordered(right);
        let mut pairs: Vec<(Term, Term)> = Vec::new();
        let mut same: Vec<(String, String)> = Vec::new();
        let paired = of.on.as_ref().is_some_and(|on| {
            on.iter()
                .all(|of| self.pairs(of, &left, &right, &mut pairs, &mut same))
        });
        if !paired {
            let name = if looks_up { "lookup" } else { "join" };
            let of = Boxed::new(name, Why::Unsupported, self.whole_text(at));
            let plan = Plan::boxed(of, vec![left.plan, right.plan], BoxRows::Any);
            return Self::nowhere(plan);
        }
        let flavour = kind.unwrap_or("innerunique");
        let (join, swapped) = match flavour {
            "innerunique" | "inner" => (JoinKind::Inner, false),
            "leftouter" => (JoinKind::Left, false),
            "rightouter" => (JoinKind::Right, false),
            "fullouter" | "outer" => (JoinKind::Full, false),
            "leftsemi" => (JoinKind::Semi, false),
            "rightsemi" => (JoinKind::Semi, true),
            "leftanti" | "anti" | "leftantisemi" => (JoinKind::Anti, false),
            "rightanti" | "rightantisemi" => (JoinKind::Anti, true),
            _ => return self.unlowered("join", at, left, BoxRows::Any),
        };
        let flip = |pairs: Vec<(Term, Term)>| pairs.into_iter().map(|(a, b)| (b, a)).collect();
        if matches!(join, JoinKind::Semi | JoinKind::Anti) {
            let (of, other, pairs) = if swapped {
                (right, left, flip(pairs))
            } else {
                (left, right, pairs)
            };
            return of.with(|plan| {
                Plan::join(join, plan, other.plan, Keys::by(pairs, MissingKey::Same))
            });
        }
        let mut left = left;
        if flavour == "innerunique" {
            // Of the left rows with one key, the engine keeps one.
            let per: Vec<Term> = pairs.iter().map(|(l, _)| l.again()).collect();
            let one = if kind.is_some() {
                Limit::stated(1)
            } else {
                Limit::by(From::Default, 1)
            };
            left =
                left.with(|plan| plan.keep(one, Keys::by(per, MissingKey::Same), Order::default()));
        }
        // Each of the right's columns is looked for among the left's.
        self.takes(right.columns.len() * left.columns.len().div_ceil(64));
        if self.is_too_much() {
            return left;
        }
        let on_left = |name: &str| left.find(name).is_some() || same.iter().any(|(l, _)| l == name);
        // The right's columns, those its keys name with them.
        let mut rights = right.columns.clone();
        for (_, r) in &same {
            if !rights.iter().any(|(n, _)| n == r) {
                rights.push((r.clone(), Type::Unknown));
            }
        }
        let mut columns = left.columns.clone();
        for (l, _) in &same {
            if !columns.iter().any(|(n, _)| n == l) {
                columns.push((l.clone(), Type::Unknown));
            }
        }
        // The names in use, as a set: `n` joins of one table try `n` names for
        // each of its columns.
        let mut taken: BTreeSet<String> = columns.iter().map(|(c, _)| c.clone()).collect();
        let mut names = Vec::new();
        let mut gone = Vec::new();
        for (name, ty) in rights {
            let key = same.iter().any(|(_, r)| *r == name);
            if looks_up && key {
                if on_left(&name) {
                    if !same.iter().any(|(l, r)| *r == name && *l == name) {
                        let hidden = format!("key::{name}");
                        names.push((name, hidden.clone()));
                        gone.push(hidden);
                    }
                } else {
                    gone.push(name);
                }
                continue;
            }
            let new = if on_left(&name) {
                let new = fresh(&name, |n| taken.contains(n));
                names.push((name, new.clone()));
                new
            } else {
                name
            };
            taken.insert(new.clone());
            columns.push((new, ty));
        }
        // A column of two tables nobody knows the columns of, by the name it has
        // after a join.
        if left.open && right.open {
            for name in &self.names {
                if let Some(base) = name.strip_suffix('1')
                    && !base.is_empty()
                    && self.names.contains(base)
                    && !columns.iter().any(|(n, _)| n == name)
                    && !names.iter().any(|(old, _)| old == base)
                    && left.find(base).is_none()
                    && right.find(base).is_none()
                {
                    names.push((base.to_owned(), name.clone()));
                    columns.push((name.clone(), Type::Unknown));
                }
            }
        }
        let open = left.open || right.open;
        let inner = matches!(join, JoinKind::Inner);
        let plan = Plan::join(
            join,
            left.plan,
            right.plan,
            Keys::by(pairs, MissingKey::Same),
        );
        let plan = if names.is_empty() {
            plan
        } else {
            plan.renamed(names)
        };
        let plan = if gone.is_empty() {
            plan
        } else {
            plan.without(gone)
        };
        let table = Table::new(plan, columns, open);
        if inner {
            table
        } else {
            self.never_missing(table)
        }
    }

    /// The columns a condition of a join compares. `false` where it is none.
    pub(super) fn pairs(
        &mut self,
        of: &Expr,
        left: &Table,
        right: &Table,
        out: &mut Vec<(Term, Term)>,
        same: &mut Vec<(String, String)>,
    ) -> bool {
        match &of.says {
            Says::Name(name) => {
                let name = name.text.clone();
                // A text beside a column of any type is compared as one.
                let texts = [left.find(&name), right.find(&name)].contains(&Some(Type::Str));
                let side = |kql: &mut Self, table: &Table| {
                    let term = Term::field(&name, None);
                    match table.find(&name) {
                        Some(ty) if texts && ty.is_loose() => kql.converted(term, ty, Type::Str),
                        None if texts => kql.converted(term, Type::Unknown, Type::Str),
                        _ => term,
                    }
                };
                let pair = (side(self, left), side(self, right));
                out.push(pair);
                same.push((name.clone(), name));
                true
            }
            Says::All(parts) => {
                let mut all = true;
                for part in parts {
                    all &= self.pairs(part, left, right, out, same);
                }
                all
            }
            Says::Compare(written, a, b) if written == "==" => {
                let ((Some(("left", a)), Some(("right", b)))
                | (Some(("right", b)), Some(("left", a)))) = (sided(a), sided(b))
                else {
                    return false;
                };
                let (at, bt) = (
                    left.find(a).unwrap_or(Type::Unknown),
                    right.find(b).unwrap_or(Type::Unknown),
                );
                let to = match (at.is_loose(), bt.is_loose()) {
                    (true, false) => bt,
                    (false, true) => at,
                    _ => Type::Unknown,
                };
                let l = self.converted(Term::field(a, None), at, to);
                let r = self.converted(Term::field(b, None), bt, to);
                out.push((l, r));
                same.push((a.to_owned(), b.to_owned()));
                true
            }
            _ => false,
        }
    }
}
