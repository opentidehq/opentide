//! `match`, `outcome` and `condition`: the keys of the group, its aggregates and
//! what is above it.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use std::collections::{BTreeMap, BTreeSet};

use opentide_parse::ast::AstNode;
use opentide_yaral::SyntaxKind as K;
use opentide_yaral::ast::{self, Expr};

use super::expr::{accessors, chain, seconds_of, unparen};
use super::fields::{self, Raw};
use super::funcs::call_name;
use super::query::{
    Asked, Conditions, Outcomes, Parts, Rest, Window, WindowKind, bare_variable, counted, part_of,
    placeholder_names,
};
use super::{Ctx, Lowering, span};
use crate::form::{Agg, Aggregate, Argument, Boxed, Constant, Op, Predicate, Term, Why};
use crate::seal::Connective;
use crate::words::Truth;

impl Lowering<'_, '_> {
    /// The keys of `match`, and what its window puts on each input.
    pub(super) fn group_keys(
        &mut self,
        parts: &Parts,
        names: &[(String, Option<Expr>)],
        rest: &mut Rest,
    ) {
        let Some((at, clause)) = parts.matched.first() else {
            return;
        };
        rest.at = Some(*at);
        self.session.stage(*at);
        for (name, expr) in names {
            let place = self.session.place(*at);
            let term = match expr {
                Some(expr) => {
                    let typed = self.typed(expr);
                    let key = self.value(expr, Ctx::Above, 0);
                    self.search_key(key, typed, place)
                }
                None => match self.placeholders.get(name) {
                    Some(found) => {
                        let input = found.inputs.first().copied().unwrap_or(0);
                        let column = format!("$ph.{name}");
                        let key = self
                            .named(input, &column, Ctx::Above)
                            .at(place, self.session.via());
                        self.search_key(key, self.typed_placeholder(name), place)
                    }
                    None => Term::boxed(Boxed::new(
                        "yaral.match",
                        Why::Unresolved,
                        vec![Argument::Of(Term::text(name))],
                    ))
                    .at(self.session.place(*at), self.session.via()),
                },
            };
            rest.keys.push((name.clone(), term));
        }
        if let Some(window) = clause.match_window() {
            let number = window
                .duration_token()
                .and_then(|t| seconds_of(t.text()))
                .or_else(|| {
                    let unit = window
                        .time_unit()?
                        .ident_token()?
                        .text()
                        .to_ascii_lowercase();
                    let unit = match unit.trim_end_matches('s') {
                        "second" => 1,
                        "minute" | "m" => 60,
                        "hour" | "h" => 3_600,
                        "day" | "d" => 86_400,
                        "week" | "w" => 604_800,
                        _ => return None,
                    };
                    let n: i64 = match window.integer_token() {
                        Some(t) => t.text().parse().ok()?,
                        None => 1,
                    };
                    n.checked_mul(unit)
                });
            let kind = window.kind().map(|t| t.text().to_ascii_lowercase());
            let pivot = window
                .pivot()
                .and_then(|v| v.variable_token())
                .and_then(|t| self.input_named(t.text().trim_start_matches('$')));
            let direction = window.direction().map(|t| t.text().to_ascii_lowercase());
            // `over every` says what `by` says.
            let every = window.every_token().is_some();
            let kind = match (kind.as_deref(), direction.as_deref(), pivot) {
                (Some("by"), None, _) => Some(WindowKind::Tumbling),
                (Some("over"), None, _) if every => Some(WindowKind::Tumbling),
                (Some("over"), None, _) => Some(WindowKind::Hop),
                (Some("over"), Some("after"), Some(p)) => Some(WindowKind::After(p)),
                (Some("over"), Some("before"), Some(p)) => Some(WindowKind::Before(p)),
                _ => None,
            };
            // A window over rows that hold for an interval puts them in
            // several blocks, which is not lowered: the entity graph's, and a
            // stage's own windows unless each is inside one block.
            let timed = (0..self.inputs.len()).any(|i| self.has_time(i));
            let split = self
                .inputs
                .iter()
                .any(|input| match self.stage_window(input) {
                    None => false,
                    Some(block) => {
                        let inside = block.zip(number).is_some_and(|(block, n)| {
                            block > 0 && n % block == 0 && 86_400 % block == 0
                        });
                        !(inside && kind == Some(WindowKind::Tumbling))
                    }
                });
            match (number.filter(|n| *n > 0 && timed && !split), kind) {
                (Some(seconds), Some(kind)) => {
                    rest.window = Some(Window {
                        seconds,
                        kind,
                        at: span(window.syntax()),
                    });
                }
                _ => {
                    let at = span(window.syntax());
                    let of = Boxed::new(
                        "yaral.window",
                        Why::Unsupported,
                        vec![Argument::Of(Term::text(
                            &window.syntax().text().to_string(),
                        ))],
                    );
                    let term = Term::boxed(of).at(self.session.place(at), self.session.via());
                    rest.keys.push(("window".to_owned(), term));
                }
            }
        }
    }

    /// The outcome variables.
    pub(super) fn outcome(&mut self, parts: &Parts, grouped: bool) -> Outcomes {
        let mut out = Outcomes {
            aggregates: Vec::new(),
            after: Vec::new(),
            rows: Vec::new(),
        };
        let aggregating = grouped
            || parts
                .outcome
                .iter()
                .any(|s| matches!(s, ast::Statement::Expr(e) if Self::aggregates_in(e)));
        // Without a window, what is not aggregated is the same in every row of
        // an event.
        for statement in &parts.outcome {
            let ast::Statement::Expr(Expr::Comparison(c)) = statement else {
                let at = span(statement.syntax());
                self.session.stage(at);
                self.session.leave_out(
                    at,
                    "an outcome statement that assigns nothing changes no row",
                );
                continue;
            };
            let (Some(name), Some(value)) = (c.left().as_ref().and_then(bare_variable), c.right())
            else {
                let at = span(statement.syntax());
                self.session.stage(at);
                self.session.leave_out(
                    at,
                    "an outcome statement that assigns nothing changes no row",
                );
                continue;
            };
            self.tell(&value, 0);
            let typed = self.typed(&value);
            let at = span(statement.syntax());
            let place = self.session.place(at);
            if aggregating && Self::aggregates_in(&value) {
                let bare = matches!(unparen(value.clone()), Expr::FunctionCall(ref f) if super::funcs::AGGREGATES.contains(&call_name(f).as_str()));
                self.aggregating = Some(Vec::new());
                let term = self.value(&value, Ctx::Grouped, 0);
                let mut made = self.aggregating.take().unwrap_or_default();
                if bare && made.len() == 1 {
                    if let Some(one) = made.pop() {
                        out.aggregates.push(one.with("name", name.as_str()));
                    }
                } else {
                    out.aggregates.append(&mut made);
                    out.after.push((name.clone(), term, at));
                }
            } else if aggregating && !grouped && !self.reads_outcome(&value) {
                let term = self.value(&value, Ctx::Above, 0);
                let one = Aggregate::new(&name, Agg::Any(term)).at(place, self.session.via());
                out.aggregates.push(one);
            } else if aggregating {
                let term = self.value(&value, Ctx::Grouped, 0);
                out.after.push((name.clone(), term, at));
            } else {
                let term = self.value(&value, Ctx::Above, 0);
                out.rows.push((name.clone(), term, at));
            }
            self.defined.insert(name, typed);
        }
        out
    }

    pub(super) fn reads_outcome(&self, expr: &Expr) -> bool {
        placeholder_names(expr.syntax())
            .iter()
            .any(|n| self.outcomes.contains(n))
    }

    /// `condition`: what is above the group, and which events may be absent.
    pub(super) fn condition(&mut self, parts: &Parts, grouped: bool) -> Conditions {
        let mut out = Conditions {
            filters: Vec::new(),
            absent: BTreeSet::new(),
            either: false,
        };
        let mut asked: BTreeMap<usize, Asked> = BTreeMap::new();
        let conjuncts: Vec<(Vec<Expr>, Expr)> = parts
            .condition
            .iter()
            .filter_map(|statement| match statement {
                ast::Statement::Expr(e) => Some((chain(e, Connective::All), e.clone())),
                ast::Statement::CrossJoin(_) => None,
            })
            .collect();
        for (all, whole) in &conjuncts {
            for part in all {
                if let Some((name, holds_of_none)) = part_of(part)
                    && let Some(input) = self.input_named(&name)
                {
                    let entry = asked.entry(input).or_default();
                    if holds_of_none {
                        entry.unbounded = true;
                    } else {
                        entry.bounded = true;
                    }
                }
            }
            // An event named under `or` or `not` may be absent in one branch.
            if self.inputs.len() > 1 && self.under_a_branch(whole) {
                out.either = true;
            }
        }
        for (input, asked) in asked {
            if asked.unbounded && !asked.bounded {
                out.absent.insert(input);
            }
        }
        for (all, whole) in conjuncts {
            let at = span(whole.syntax());
            let only_existence = all.iter().all(|part| {
                matches!(unparen(part.clone()), Expr::Variable(_))
                    && part_of(part).is_some_and(|(n, _)| self.input_named(&n).is_some())
            });
            if only_existence {
                self.session.leave_out(
                    at,
                    "an inner join, or the source itself, already says that these events are there",
                );
                continue;
            }
            self.tell(&whole, 0);
            let ctx = if grouped { Ctx::Grouped } else { Ctx::Above };
            let made = match unparen(whole.clone()) {
                Expr::AndExpr(_) => {
                    let parts = all.iter().map(|p| self.condition_part(p, ctx)).collect();
                    Predicate::all(parts).at(
                        self.session.place(span(unparen(whole.clone()).syntax())),
                        self.session.via(),
                    )
                }
                other => self.condition_part(&other, ctx),
            };
            out.filters.push((made, at));
        }
        out
    }

    pub(super) fn under_a_branch(&self, expr: &Expr) -> bool {
        expr.syntax().descendants().any(|n| {
            if !matches!(n.kind(), K::OR_EXPR | K::NOT_EXPR) {
                return false;
            }
            // `not $e` alone is absence, which a left join says.
            let alone = n.kind() == K::NOT_EXPR
                && ast::NotExpr::cast(n.clone())
                    .and_then(|x| x.operand())
                    .is_some_and(|o| bare_variable(&o).is_some());
            !alone
                && n.descendants().any(|v| {
                    matches!(v.kind(), K::VARIABLE | K::COUNT_REF)
                        && v.first_token().is_some_and(|t| {
                            self.input_named(t.text().get(1..).unwrap_or_default())
                                .is_some()
                        })
                })
        })
    }

    /// One part of the condition.
    pub(super) fn condition_part(&mut self, part: &Expr, ctx: Ctx) -> Predicate {
        let part = unparen(part.clone());
        let at = span(part.syntax());
        let place = self.session.place(at);
        let zero = Term::constant(Constant::Int(0)).at(place, &[]);
        // `$e` and `#e` of an event variable or a placeholder.
        match &part {
            Expr::Variable(_) => {
                if let Some((name, _)) = counted(&part) {
                    if self.input_named(&name).is_some() {
                        return Predicate::literal(Truth::True).at(place, self.session.via());
                    }
                    if self.placeholders.contains_key(&name) && matches!(ctx, Ctx::Grouped) {
                        let count = self.count_of(&name, at, ctx);
                        return Predicate::test(count, Op::Gt, vec![zero], Truth::False)
                            .at(place, self.session.via());
                    }
                }
            }
            Expr::NotExpr(_) | Expr::UnaryExpr(_) => {
                let inner = match &part {
                    Expr::NotExpr(n) => n.operand(),
                    Expr::UnaryExpr(u) => u.operand(),
                    _ => None,
                };
                if let Some(inner) = inner
                    && let Some((name, _)) = counted(&inner)
                    && self.input_named(&name).is_some()
                    && matches!(ctx, Ctx::Grouped)
                {
                    let count = self.count_of(&name, span(inner.syntax()), ctx);
                    let none = Predicate::test(count, Op::Eq(None), vec![zero], Truth::False)
                        .at(place, self.session.via());
                    return none;
                }
            }
            _ => {}
        }
        self.truth(&part, ctx, 0)
    }
}

/// The text of a field expression, as a column's name.
pub(super) fn written_of(expr: &Expr) -> String {
    let raw = match expr {
        Expr::UdmField(f) => accessors(f.accessors()),
        Expr::BareField(f) => {
            let mut raw: Vec<Raw> = f
                .root()
                .map(|t| Raw::Name(t.text().to_owned()))
                .into_iter()
                .collect();
            raw.extend(accessors(f.accessors()));
            raw
        }
        _ => return expr.syntax().text().to_string(),
    };
    let (root, raw) = fields::root_of(&raw);
    fields::written(&fields::walk(root, raw).steps)
}
