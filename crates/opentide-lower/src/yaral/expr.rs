//! Values and tests of an expression, over one variable's input, over a join,
//! or over the groups: the connectives, the literals and the variables.
//!
//! Verus: pending #5246

use std::slice;

use opentide_core::ByteSpan;
use opentide_yaral::reading::{Call, Kind, Operator, Part, Write};

use super::shape::{HIGH, height};
use super::{Ctx, Lowering, NEST};
use crate::form::{Constant, Duration, Predicate, Term, Why};
use crate::seal::Connective;
use crate::words::Truth;

/// The most items of an array that is lowered.
const ITEMS: usize = 1000;

/// The parts of a chain of `and`, or the part itself where it is none.
// unproved(pending #5246)
pub(super) fn conjuncts_of(part: &Part) -> &[Part] {
    match &part.is {
        Kind::And(parts) => parts,
        _ => slice::from_ref(part),
    }
}

/// A field or a variable as itself, where the reader gives it as
/// [`Kind::Deep`] for being in [`opentide_yaral::reading::DEEPEST`] others: that has it alone,
/// where the query writes it. The path of an `any` can be so deep where the
/// `any` is not.
// unproved(pending #5246)
pub(super) fn itself(part: &Part) -> &Part {
    match &part.is {
        Kind::Deep(parts, _) => parts
            .first()
            .filter(|p| p.at == part.at && matches!(p.is, Kind::Field(_) | Kind::Variable(_)))
            .unwrap_or(part),
        _ => part,
    }
}

// unproved(pending #5246)
pub(super) fn regex_literal(part: &Part) -> Option<&String> {
    match &part.is {
        Kind::Regex(pattern) => Some(pattern),
        _ => None,
    }
}

/// Whether the text of `part` is a constant.
// unproved(pending #5246)
pub(super) fn is_literal(part: &Part) -> bool {
    match &part.is {
        Kind::Text(_)
        | Kind::Regex(_)
        | Kind::Int(_)
        | Kind::Real(_)
        | Kind::Duration(_)
        | Kind::Bool(_) => true,
        // A number past what the pages have, which has no parts.
        Kind::Broken(parts) => parts.is_empty(),
        _ => false,
    }
}

impl Lowering<'_, '_> {
    /// Says of every `and`, `or` and `not` in an expression where it is and
    /// where its parts are, before anything is made of it.
    // unproved(pending #5246)
    pub(super) fn tell(&mut self, expr: &Part, depth: u32) {
        if depth >= NEST {
            return;
        }
        let at = expr.at;
        match &expr.is {
            Kind::And(parts) | Kind::Or(parts) => {
                let what = match expr.is {
                    Kind::And(_) => Connective::All,
                    _ => Connective::Any,
                };
                let places: Vec<ByteSpan> = parts.iter().map(|p| p.at).collect();
                self.session.connective(at, what, &places);
                for part in parts {
                    self.tell(part, depth + 1);
                }
            }
            Kind::Not(of) => {
                self.session.connective(at, Connective::Not, &[of.at]);
                self.tell(of, depth + 1);
            }
            // Parts of a call or of an `if` may hold connectives too. An
            // argument is a level below the list of arguments, and a named one
            // a level below its name and value.
            Kind::Call(Call { args, .. }) | Kind::Write(Write { args, .. }) => {
                for argument in args {
                    if let Some(value) = &argument.value {
                        let below = if argument.name.is_some() { 3 } else { 2 };
                        self.tell(value, depth + below);
                    }
                }
            }
            // The list of `any of [..]` is a level of its own.
            Kind::Of(_, parts) => {
                for part in parts {
                    self.tell(part, depth + 2);
                }
            }
            Kind::If(parts) | Kind::Array(parts) | Kind::Broken(parts) | Kind::Deep(parts, _) => {
                for part in parts {
                    self.tell(part, depth + 1);
                }
            }
            Kind::Compare(left, _, right, _) | Kind::In(left, _, right, _) => {
                self.tell(left, depth + 1);
                self.tell(right, depth + 1);
            }
            Kind::Math(first, rest) => {
                self.tell(first, depth + 1);
                for (_, part) in rest {
                    self.tell(part, depth + 1);
                }
            }
            Kind::Minus(of) | Kind::Each(_, of) => self.tell(of, depth + 1),
            Kind::Field(_)
            | Kind::Column(..)
            | Kind::Variable(_)
            | Kind::Count(_)
            | Kind::Bound(_)
            | Kind::Word(_)
            | Kind::List(_)
            | Kind::Text(_)
            | Kind::Regex(_)
            | Kind::Int(_)
            | Kind::Real(_)
            | Kind::Duration(_)
            | Kind::Bool(_) => {}
        }
    }

    /// A predicate.
    // unproved(pending #5246)
    pub(super) fn truth(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        if depth >= NEST {
            let term = self.boxed_deep(expr, ctx);
            return Predicate::truth(term).at(self.session.place(at), self.session.via());
        }
        if !matches!(ctx, Ctx::Below(_) | Ctx::Where { .. })
            && let Some(made) = self.existence(expr, ctx)
        {
            return made;
        }
        let made = match &expr.is {
            Kind::And(parts) => {
                let parts = parts
                    .iter()
                    .map(|p| self.truth(p, ctx, depth + 1))
                    .collect();
                Predicate::all(parts)
            }
            Kind::Or(parts) => {
                let parts = parts
                    .iter()
                    .map(|p| self.truth(p, ctx, depth + 1))
                    .collect();
                Predicate::some_of(parts)
            }
            Kind::Not(of) => {
                // Every value has a zero, so `not` is two-valued.
                let of = self.truth(of, ctx, depth + 1);
                let settled = Predicate::settle(of).at(self.session.place(at), self.session.via());
                Predicate::not(settled)
            }
            Kind::Compare(..) => self.comparison(expr, ctx, depth),
            Kind::In(..) => self.within_list(expr, ctx, depth),
            Kind::Call(call) => self.call_truth(expr, call, ctx, depth),
            Kind::Bool(true) => Predicate::literal(Truth::True),
            Kind::Bool(false) => Predicate::literal(Truth::False),
            Kind::Of(..) => self.of_truth(expr, ctx, depth),
            _ => {
                let value = self.value(expr, ctx, depth + 1);
                Predicate::truth(value)
            }
        };
        made.at(self.session.place(at), self.session.via())
    }

    /// A test nobody here lowers.
    pub(super) fn boxed_truth(&mut self, expr: &Part, ctx: Ctx) -> Predicate {
        self.boxed_as(expr, "yaral", ctx)
    }

    /// A test nobody here lowers, whose reason has a name.
    // unproved(pending #5246)
    pub(super) fn boxed_as(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Predicate {
        let at = expr.at;
        let term = self.boxed_term(expr, name, Why::Unsupported, ctx);
        Predicate::truth(term).at(self.session.place(at), self.session.via())
    }

    /// A value.
    // unproved(pending #5246)
    pub(super) fn value(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Term {
        let at = expr.at;
        if depth >= NEST {
            return self.boxed_deep(expr, ctx);
        }
        if let Some((found, element)) = &self.quantified
            && *found == at
        {
            return element.again();
        }
        let made = match &expr.is {
            Kind::Text(_)
            | Kind::Regex(_)
            | Kind::Int(_)
            | Kind::Real(_)
            | Kind::Duration(_)
            | Kind::Bool(_) => return self.literal(expr, ctx),
            Kind::Field(_) | Kind::Column(..) => {
                return self.field(expr, ctx, false);
            }
            Kind::Variable(name) => return self.variable(expr, name, ctx),
            Kind::Count(name) => {
                return self.count_of(name, at, ctx);
            }
            Kind::Call(call) => return self.call_value(expr, call, ctx, depth),
            Kind::Math(first, rest) => return self.arithmetic(expr, first, rest, ctx, depth),
            Kind::Minus(of) => {
                let of = self.value(of, ctx, depth + 1);
                Term::call(
                    "subtract",
                    vec![
                        Term::constant(Constant::Int(0))
                            .at(self.session.place(at), self.session.via()),
                        of,
                    ],
                )
            }
            // `!a` is no value, as `not a` is.
            Kind::Not(_) if self.session.written(at).starts_with('!') => {
                return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
            }
            Kind::If(parts) => return self.conditional(expr, parts, ctx, depth),
            Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Compare(..) | Kind::In(..) => {
                let of = self.truth(expr, ctx, depth + 1);
                Term::bool(of)
            }
            Kind::Bound(start) => {
                let name = if *start { "window_start" } else { "window_end" };
                Term::field(name, None)
            }
            // One of more items is a box as a whole, with its text: never a
            // list of the first of them.
            Kind::Array(items) if items.len() <= ITEMS => {
                let items = items
                    .iter()
                    .map(|i| self.value(i, ctx, depth + 1))
                    .collect();
                Term::call("list", items)
            }
            _ => return self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        };
        made.at(self.session.place(at), self.session.via())
    }

    // unproved(pending #5246)
    pub(super) fn literal(&mut self, expr: &Part, ctx: Ctx) -> Term {
        let at = expr.at;
        let constant = match &expr.is {
            Kind::Text(texts) => return self.text_of(texts, at),
            Kind::Int(n) => Some(Constant::Int(*n)),
            Kind::Real(x) => Some(Constant::Real(*x)),
            Kind::Regex(pattern) => Some(Constant::Text(pattern.clone())),
            Kind::Duration(s) => Some(Constant::Duration(Duration::seconds(*s))),
            Kind::Bool(b) => Some(Constant::Bool(*b)),
            _ => None,
        };
        match constant {
            Some(constant) => {
                Term::constant(constant).at(self.session.place(at), self.session.via())
            }
            None => self.boxed_term(expr, "yaral", Why::Unsupported, ctx),
        }
    }

    /// A text, which is one of two where the literal has an unknown escape.
    pub(super) fn text_of(&self, readings: &[String], at: ByteSpan) -> Term {
        let place = self.session.place(at);
        let term = |text: &str| Term::text(text).at(place, self.session.via());
        match readings {
            [short, long] => {
                let why = self.profile.unknown("string_escape");
                Term::open(&why, term(short), term(long)).at(place, self.session.via())
            }
            _ => term(readings.first().map_or("", String::as_str)),
        }
    }

    // unproved(pending #5246)
    pub(super) fn variable(&mut self, expr: &Part, name: &str, ctx: Ctx) -> Term {
        let at = expr.at;
        let place = self.session.place(at);
        if self.outcomes.contains(name)
            && (matches!(ctx, Ctx::Grouped) || (self.rows && self.defined.contains_key(name)))
        {
            return Term::field(name, None).at(place, self.session.via());
        }
        if let Some(found) = self.placeholders.get(name) {
            if matches!(ctx, Ctx::Grouped) {
                if self.keys.contains(name) {
                    return Term::field(name, None).at(place, self.session.via());
                }
            } else {
                let input = match ctx {
                    Ctx::Below(one) => one,
                    // Another one that has it may be joined later than this.
                    Ctx::Where { right } if found.inputs.contains(&right) => right,
                    Ctx::Where { .. } | Ctx::Above | Ctx::Grouped => {
                        found.inputs.first().copied().unwrap_or(0)
                    }
                };
                let column = format!("$ph.{name}");
                return self
                    .named(input, &column, ctx)
                    .at(place, self.session.via());
            }
        }
        self.boxed_term(expr, "yaral", Why::Unresolved, ctx)
    }

    // unproved(pending #5246)
    pub(super) fn conditional(
        &mut self,
        expr: &Part,
        parts: &[Part],
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        let [when, then, rest @ ..] = parts else {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        };
        if rest.len() > 1 {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let when = self.truth(when, ctx, depth + 1);
        let then = self.value(then, ctx, depth + 1);
        let otherwise = match rest.first() {
            Some(other) => self.value(other, ctx, depth + 1),
            // The default is the zero value: 0 for a number.
            None => Term::constant(Constant::Int(0)).at(self.session.place(at), self.session.via()),
        };
        Term::choose(vec![(when, then)], Some(otherwise))
            .at(self.session.place(at), self.session.via())
    }

    // unproved(pending #5246)
    pub(super) fn arithmetic(
        &mut self,
        expr: &Part,
        first: &Part,
        rest: &[(Operator, Part)],
        ctx: Ctx,
        depth: u32,
    ) -> Term {
        let at = expr.at;
        // Forty operands: the first and what follows each operator.
        if rest.len() >= 40 {
            return self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
        }
        let mut all = self.value(first, ctx, depth + 1);
        for (operator, part) in rest {
            let part = self.value(part, ctx, depth + 1);
            let name = match operator {
                Operator::Add => "add",
                Operator::Subtract => "subtract",
                Operator::Multiply => "multiply",
                Operator::Divide => "divide",
                Operator::Modulo => "modulo",
            };
            all = Term::call(name, vec![all, part]);
            all = match name {
                // A quotient is a float: `(2/1)` is how the page makes one.
                "divide" => all.with("result", "real"),
                "modulo" => all.with("result", "truncate"),
                _ => all,
            };
            all = all.at(self.session.place(at), self.session.via());
        }
        if height(all.draft()) > HIGH {
            return self.boxed_term(expr, "yaral.nesting", Why::Unsupported, ctx);
        }
        all
    }
}
