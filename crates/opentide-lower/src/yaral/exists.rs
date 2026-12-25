//! Which event variables `condition` lets a detection have no event of, and
//! the tests it makes of how many there are.
//!
//! `$e` and `#e > 0` hold only of an event that is there; `!$e`, `#e = 0` and
//! one branch of an `or` also hold where there is none. An input that the whole
//! condition cannot hold without is joined with an inner join, and any other
//! with an outer one, above which the condition counts its events.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use std::collections::BTreeSet;

use opentide_parse::ast::AstNode;
use opentide_yaral::SyntaxKind as K;
use opentide_yaral::ast::{self, Expr};

use super::expr::{chain, unparen};
use super::fields::Source;
use super::funcs::call_name;
use super::query::{Parts, bare_variable, compared_to_none, counted, part_of};
use super::{Ctx, Lowering, NEST, span};
use crate::form::{Boxed, Constant, Op, Predicate, Term, Why};
use crate::seal::Connective;
use crate::words::Truth;

/// The marker of a row of an input whose rows have no id.
pub(super) const ROW: &str = "$row";

/// The operand of `not x` and `!x`.
pub(super) fn denied(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::NotExpr(n) => n.operand(),
        Expr::UnaryExpr(u) if u.op().is_some_and(|t| t.text() == "!") => u.operand(),
        _ => None,
    }
}

/// The parts of `any of [..]`, and how many have to hold.
pub(super) fn some_of(of: &ast::OfExpr) -> Option<(usize, Vec<Expr>)> {
    let parts: Vec<Expr> = of.terms()?.exprs().take(100).collect();
    let quantifier = of.quantifier()?;
    let least = match quantifier.text().to_ascii_lowercase().as_str() {
        "any" => 1,
        "all" => parts.len(),
        n => n.parse().ok()?,
    };
    Some((least, parts))
}

/// Those that at least `least` of the sets have.
fn shared(sets: &[BTreeSet<usize>], least: usize) -> BTreeSet<usize> {
    let all: BTreeSet<usize> = sets.iter().flatten().copied().collect();
    all.into_iter()
        .filter(|i| sets.iter().filter(|s| s.contains(i)).count() >= least)
        .collect()
}

impl Lowering<'_, '_> {
    /// The input that `$e`, `#e` or, for a data table, `#table` names.
    pub(super) fn input_counted(&self, name: &str) -> Option<usize> {
        self.input_named(name)
            .or_else(|| self.input_named(&format!("%{name}")))
    }

    /// The inputs a variable of the condition stands for: a placeholder, all
    /// those that bind it.
    fn inputs_of(&self, name: &str) -> BTreeSet<usize> {
        match (self.input_counted(name), self.placeholders.get(name)) {
            (Some(input), _) => BTreeSet::from([input]),
            (None, Some(found)) => found.inputs.iter().copied().collect(),
            (None, None) => BTreeSet::new(),
        }
    }

    /// The inputs that have to have an event for `expr` to be `sense`.
    fn needed(&self, expr: &Expr, sense: bool, depth: u32) -> BTreeSet<usize> {
        if depth >= NEST {
            return BTreeSet::new();
        }
        let expr = unparen(expr.clone());
        if let Some(inner) = denied(&expr) {
            return self.needed(&inner, !sense, depth + 1);
        }
        let (parts, least) = match &expr {
            Expr::AndExpr(_) => {
                let parts = chain(&expr, Connective::All);
                let all = parts.len();
                (parts, if sense { all } else { 1 })
            }
            Expr::OrExpr(_) => {
                let parts = chain(&expr, Connective::Any);
                let all = parts.len();
                (parts, if sense { 1 } else { all })
            }
            Expr::OfExpr(of) => {
                let Some((least, parts)) = some_of(of) else {
                    return BTreeSet::new();
                };
                let all = parts.len();
                (
                    parts,
                    if sense {
                        least
                    } else {
                        (all + 1).saturating_sub(least)
                    },
                )
            }
            _ => {
                return match part_of(&expr) {
                    // What it says where there is no event is not `sense`.
                    Some((name, of_none)) if of_none != sense => self.inputs_of(&name),
                    _ => BTreeSet::new(),
                };
            }
        };
        // With at least `least` of them, an input is needed that all but
        // fewer than `least` of them need.
        let sets: Vec<_> = parts
            .iter()
            .map(|p| self.needed(p, sense, depth + 1))
            .collect();
        let without = (parts.len() + 1).saturating_sub(least);
        shared(&sets, without.max(1))
    }

    /// Finds the inputs a detection may have no event of.
    pub(super) fn find_optional(&mut self, parts: &Parts) {
        let mut named = BTreeSet::new();
        let mut needed = BTreeSet::new();
        for statement in &parts.condition {
            let ast::Statement::Expr(expr) = statement else {
                continue;
            };
            needed.append(&mut self.needed(expr, true, 0));
            for node in expr.syntax().descendants() {
                if matches!(node.kind(), K::VARIABLE | K::COUNT_REF)
                    && let Some((name, _)) = Expr::cast(node).as_ref().and_then(counted)
                {
                    named.append(&mut self.inputs_of(&name));
                }
            }
        }
        // One the condition does not name has to be there.
        self.optional = named.difference(&needed).copied().collect();
    }

    /// Whether every input may have no event, so that no join can start from
    /// one that has.
    pub(super) fn all_optional(&self) -> bool {
        self.inputs.len() > 1 && self.optional.len() == self.inputs.len()
    }

    /// Whether a rule without `match` has to count, which makes its detections
    /// groups.
    pub(super) fn counts_in(&self, parts: &Parts) -> bool {
        parts.condition.iter().any(|statement| {
            statement.syntax().descendants().any(|n| match n.kind() {
                K::COUNT_REF => true,
                K::VARIABLE => Expr::cast(n)
                    .as_ref()
                    .and_then(bare_variable)
                    .is_some_and(|v| {
                        self.input_named(&v).is_none() && self.placeholders.contains_key(&v)
                    }),
                _ => false,
            })
        })
    }

    /// What is missing in a joined row that has no event of an input.
    pub(super) fn there(&self, input: usize) -> Term {
        let own = self
            .inputs
            .get(input)
            .is_some_and(|i| matches!(i.source, Source::Events | Source::Detections));
        self.named(input, if own { "$id" } else { ROW }, Ctx::Above)
    }

    /// `$e` as a test of how many there are, or nothing where a part says
    /// something else.
    pub(super) fn existence(&mut self, part: &Expr, ctx: Ctx) -> Option<Predicate> {
        let at = span(part.syntax());
        let place = self.session.place(at);
        let zero = Term::constant(Constant::Int(0)).at(place, &[]);
        if let Expr::Comparison(c) = part {
            // How many rows of a table there are is known only as none or some.
            let sides = [c.left()?, c.right()?].map(unparen);
            let table = sides.iter().any(|s| {
                counted(s).is_some_and(|(name, _)| {
                    self.input_counted(&name).is_some_and(|i| self.has_no_id(i))
                })
            });
            let with_zero = sides
                .iter()
                .any(|s| matches!(s, Expr::Literal(l) if l.syntax().text() == "0"));
            return (table && !with_zero).then(|| self.boxed_as(part, "yaral.count", ctx));
        }
        let Expr::Variable(_) = part else {
            return None;
        };
        let (name, _) = counted(part)?;
        let input = self.input_counted(&name);
        if input.is_none() && !self.placeholders.contains_key(&name) {
            return None;
        }
        if let Some(input) = input
            && !self.optional.contains(&input)
        {
            return Some(Predicate::literal(Truth::True).at(place, self.session.via()));
        }
        if !matches!(ctx, Ctx::Grouped) {
            return None;
        }
        let count = self.count_of(&name, at, ctx);
        Some(Predicate::test(count, Op::Gt, vec![zero], Truth::False).at(place, self.session.via()))
    }

    /// Whether an input's rows have no id, so that two alike cannot be told
    /// from one.
    pub(super) fn has_no_id(&self, input: usize) -> bool {
        self.inputs
            .get(input)
            .is_some_and(|i| !matches!(i.source, Source::Events | Source::Detections))
    }

    /// `any of [..]`, `all of [..]` and `2 of [..]`.
    pub(super) fn of_truth(
        &mut self,
        expr: &Expr,
        of: &ast::OfExpr,
        ctx: Ctx,
        depth: u32,
    ) -> Predicate {
        let Some((least, parts)) = some_of(of) else {
            return self.boxed_truth(expr, ctx);
        };
        let place = self.session.place(span(expr.syntax()));
        let all = parts.len();
        let parts: Vec<Predicate> = parts
            .iter()
            .map(|p| self.truth(p, ctx, depth + 1))
            .collect();
        if all == 0 || least == 0 || least > all {
            return self.boxed_truth(expr, ctx);
        }
        if least == all {
            return Predicate::all(parts);
        }
        if least == 1 {
            return Predicate::some_of(parts);
        }
        let held = parts.into_iter().map(|p| Term::bool(p).at(place, &[]));
        let held = Term::call("list", held.collect()).at(place, &[]);
        let element = Predicate::truth(Term::element("$held").at(place, &[])).at(place, &[]);
        let held = Term::call("list_filter", vec![held])
            .with("as", "$held")
            .with("where", element)
            .at(place, &[]);
        let count = Term::call("size", vec![held]).at(place, &[]);
        let least = i64::try_from(least).unwrap_or(i64::MAX);
        let least = Term::constant(Constant::Int(least)).at(place, &[]);
        Predicate::test(count, Op::Ge, vec![least], Truth::False)
    }

    /// Whether the condition may hold of a window without events, whose counts
    /// and sums are 0. What is not known may.
    pub(super) fn may_hold_of_none(&self, parts: &Parts) -> bool {
        let zero: BTreeSet<String> = parts
            .outcome
            .iter()
            .filter_map(|statement| {
                let ast::Statement::Expr(Expr::Comparison(c)) = statement else {
                    return None;
                };
                let name = bare_variable(&c.left()?)?;
                let Expr::FunctionCall(call) = unparen(c.right()?) else {
                    return None;
                };
                let zero = matches!(
                    call_name(&call).as_str(),
                    "count" | "count_distinct" | "sum"
                );
                zero.then_some(name)
            })
            .collect();
        !parts.condition.is_empty()
            && parts.condition.iter().all(|statement| match statement {
                ast::Statement::Expr(expr) => holds_of_none(expr, &zero, 0) != Some(false),
                ast::Statement::CrossJoin(_) | ast::Statement::OuterJoin(_) => true,
            })
    }

    /// The box of the windows that have no event.
    pub(super) fn empty_windows(&self) -> Boxed {
        Boxed::new("yaral.empty_windows", Why::Unsupported, Vec::new())
    }
}

/// What a condition says of a window without events, if that is known. `zero`
/// has the outcome variables that are 0 there.
fn holds_of_none(expr: &Expr, zero: &BTreeSet<String>, depth: u32) -> Option<bool> {
    if depth >= NEST {
        return None;
    }
    let expr = unparen(expr.clone());
    if let Some(inner) = denied(&expr) {
        return holds_of_none(&inner, zero, depth + 1).map(|b| !b);
    }
    let says = |parts: Vec<Expr>, decides: bool| {
        let parts: Vec<Option<bool>> = parts
            .iter()
            .map(|p| holds_of_none(p, zero, depth + 1))
            .collect();
        if parts.contains(&Some(decides)) {
            Some(decides)
        } else if parts.contains(&None) {
            None
        } else {
            Some(!decides)
        }
    };
    match &expr {
        Expr::AndExpr(_) => says(chain(&expr, Connective::All), false),
        Expr::OrExpr(_) => says(chain(&expr, Connective::Any), true),
        Expr::Variable(_) if bare_variable(&expr).is_some_and(|n| zero.contains(&n)) => None,
        Expr::Comparison(c) => {
            let named = |e: &Expr| {
                let (name, count) = counted(e)?;
                (count || zero.contains(&name)).then_some(name)
            };
            compared_to_none(c, &named).map(|(_, of_none)| of_none)
        }
        Expr::OfExpr(of) => {
            let (least, parts) = some_of(of)?;
            let parts: Vec<Option<bool>> = parts
                .iter()
                .map(|p| holds_of_none(p, zero, depth + 1))
                .collect();
            let count = |what| parts.iter().filter(|p| **p == what).count();
            if count(Some(true)) >= least {
                Some(true)
            } else {
                (count(Some(true)) + count(None) < least).then_some(false)
            }
        }
        _ => part_of(&expr).map(|(_, of_none)| of_none),
    }
}
