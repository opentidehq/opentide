//! Expressions, and how a column is read.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Expr, Given, Kind, Operator};

use crate::esql::value::stored;
use crate::form::{Argument, Boxed, Choice, Constant, Op, Predicate, Term, Why};
use crate::words::{As, Truth};

use super::filter::number;
use super::text;
use super::{Columns, DEPTH, Lowerer};

/// The most operands one expression may chain.
const CHAIN: usize = 16;

/// What an expression gives, as far as the query says.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Ty {
    Str,
    Num,
    Bool,
    Any,
}

impl Lowerer<'_> {
    /// A column by its name, and whether it holds a number.
    pub(super) fn read(&self, name: &str, cols: &Columns, at: ByteSpan) -> (Term, bool) {
        self.wants(name, cols);
        let millis = |column: &str| {
            let from = self.at(Term::field(column, None), at);
            Term::call("cast", vec![from])
                .with("to", "int")
                .with("unit", "1ms")
        };
        if let Some(element) = cols.element(name) {
            return (self.at(Term::element(element), at), false);
        }
        let made = cols.made.contains(name);
        // The last `[` is the one that counts: the array may have one in its name.
        let element = name
            .rsplit_once('[')
            .filter(|(base, _)| cols.lists.contains(base));
        let (term, numeric) = if let Some((base, rest)) = element {
            // A number of digits alone and then `]`: `a[-1]` and `a[0]x` are no elements.
            let index = rest.strip_suffix(']').unwrap_or_default();
            let digits = index.bytes().all(|b| b.is_ascii_digit());
            match index.parse::<i64>() {
                Ok(index) if digits => {
                    let list = self.at(Term::field(&stored(base), None), at);
                    let index = self.at(Term::constant(Constant::Int(index)), at);
                    (Term::call("get", vec![list, index]), false)
                }
                _ => (Term::constant(Constant::Missing), false),
            }
        } else if cols.lists.contains(name) {
            // The vendor has no field of the name, only its elements.
            (Term::constant(Constant::Missing), false)
        } else if made {
            (
                Term::field(&stored(name), None),
                cols.numbers.contains(name),
            )
        } else if name == "@timestamp" && !cols.no_time {
            (millis("$time"), true)
        } else if name == "@ingesttimestamp" && !cols.changed {
            (millis("$arrived"), true)
        } else if name == "@id" && !cols.changed {
            (Term::field("$id", None), false)
        } else {
            (Term::field(&stored(name), None), false)
        };
        (self.at(term, at), numeric)
    }

    /// A column as a key that puts rows together, or as a value that is told
    /// from others. A field of LogScale holds a text, so 5 and "5" are one key;
    /// what the query itself made as a number stays one.
    pub(super) fn key(&self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        match self.read(name, cols, at) {
            (number, true) => number,
            (read, false) => self.text_of(read, at),
        }
    }

    /// A column as a key that is compared with one of other rows, where the same
    /// field may hold something else: always its text.
    pub(super) fn text_key(&self, name: &str, cols: &Columns, at: ByteSpan) -> Term {
        self.text_of(self.read(name, cols, at).0, at)
    }

    pub(super) fn text_of(&self, of: Term, at: ByteSpan) -> Term {
        self.at(Term::call("cast", vec![of]).with("to", "string"), at)
    }

    /// An expression of which only the text is known.
    pub(super) fn boxed_term(&self, at: ByteSpan, name: &str, why: Why) -> Term {
        let text = self.query.get(at.start..at.end).unwrap_or_default();
        let of = Boxed::new(name, why, vec![Argument::Of(Term::text(text))]);
        self.at(Term::boxed(of), at)
    }

    /// The value given to a parameter.
    pub(super) fn arg_value(&mut self, arg: &Arg, cols: &Columns) -> (Term, Ty) {
        let at = arg.at;
        match &arg.is {
            Given::Expr(expr) => self.value(expr, cols),
            Given::Word(name, word) => {
                if text::is_number(name) {
                    (self.at(number(name), at), Ty::Num)
                } else {
                    let (term, numeric) = self.read(word, cols, at);
                    (term, if numeric { Ty::Num } else { Ty::Any })
                }
            }
            Given::With(..) | Given::Assign(_) => {
                (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any)
            }
        }
    }

    /// An expression as a value.
    pub(super) fn value(&mut self, expr: &Expr, cols: &Columns) -> (Term, Ty) {
        let at = expr.at;
        if self.depth >= DEPTH {
            return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
        }
        self.depth += 1;
        let (term, ty) = match &expr.is {
            Kind::Text(of) => (Term::text(of), Ty::Str),
            Kind::Number(of) | Kind::Signed(of) => (number(of), Ty::Num),
            Kind::Bool(is, _) => (Term::constant(Constant::Bool(*is)), Ty::Bool),
            Kind::Name(name) => {
                let (term, numeric) = self.read(name, cols, at);
                (term, if numeric { Ty::Num } else { Ty::Any })
            }
            Kind::Paren(inner) => match inner.expr() {
                Some(inner) => self.value(inner, cols),
                None => (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any),
            },
            Kind::Not(operand) => {
                let inner = self.predicate(operand, cols);
                let settled = self.at(Predicate::settle(inner), at);
                let not = self.at(Predicate::not(settled), at);
                (Term::bool(not), Ty::Bool)
            }
            Kind::Minus(operand) => self.minus(operand, cols, at),
            Kind::Binary(operands, operators) => self.binary(operands, operators, cols, at),
            Kind::Call(call) => self.call_value(call, cols),
            Kind::Parameter(of) => {
                let any = self.at(Term::any(&self.profile.unknown("parameter_value")), at);
                let term = match &of.default {
                    Some(default) => {
                        let stated = self.at(Term::text(default), at);
                        Term::open(&self.profile.unknown("parameter_default"), stated, any)
                    }
                    None => any,
                };
                (term, Ty::Any)
            }
            Kind::Array(_) | Kind::Subquery(_) | Kind::Named(..) | Kind::Deep | Kind::Broken => {
                (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any)
            }
        };
        self.depth -= 1;
        (self.at(term, at), ty)
    }

    /// `-a`: nothing less the value.
    fn minus(&mut self, operand: &Expr, cols: &Columns, at: ByteSpan) -> (Term, Ty) {
        let (value, ty) = self.value(operand, cols);
        let zero = self.at(Term::constant(Constant::Int(0)), at);
        let value = self.numeric(value, ty, at);
        (Term::call("subtract", vec![zero, value]), Ty::Num)
    }

    /// A value as a number, which a text that reads as none is not.
    pub(super) fn numeric(&self, value: Term, ty: Ty, at: ByteSpan) -> Term {
        if ty == Ty::Num {
            value
        } else {
            self.at(Term::call("cast", vec![value]).with("to", "real"), at)
        }
    }

    fn binary(
        &mut self,
        operands: &[Expr],
        operators: &[Operator],
        cols: &Columns,
        at: ByteSpan,
    ) -> (Term, Ty) {
        if operands.len() != operators.len() + 1 || operands.len() > CHAIN {
            return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
        }
        if operands.len() == 2 && is_comparison(operators[0]) {
            let test = self.comparison(operands, operators[0], cols, at);
            return (Term::bool(test), Ty::Bool);
        }
        let mut operands = operands.iter();
        let Some(first) = operands.next() else {
            return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
        };
        let (mut left, mut ty) = self.value(first, cols);
        for (operator, next) in operators.iter().zip(operands) {
            let call = match operator {
                Operator::Add => "add",
                Operator::Subtract => "subtract",
                Operator::Multiply => "multiply",
                Operator::Divide => "divide",
                Operator::Modulo => "modulo",
                _ => {
                    return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
                }
            };
            let (right, right_ty) = self.value(next, cols);
            let a = self.numeric(left, ty, at);
            let b = self.numeric(right, right_ty, at);
            let term = Term::call(call, vec![a, b]).written(operator.as_str());
            let term = match call {
                "divide" => term.with("result", "real"),
                "modulo" => term.with(
                    "result",
                    Choice::open(&self.profile.unknown("remainder_sign"), "truncate", "floor"),
                ),
                _ => term,
            };
            left = self.at(term, at);
            ty = Ty::Num;
        }
        (left, ty)
    }

    /// Two expressions compared.
    fn comparison(
        &mut self,
        operands: &[Expr],
        operator: Operator,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        let (left, left_ty) = self.value(&operands[0], cols);
        let (right, right_ty) = self.value(&operands[1], cols);
        let negated = operator == Operator::Ne;
        let op = match operator {
            Operator::Eq | Operator::Ne => Op::Eq(None),
            Operator::Lt => Op::Lt,
            Operator::Le => Op::Le,
            Operator::Gt => Op::Gt,
            Operator::Ge => Op::Ge,
            _ => return self.boxed_test(at, "expression", Why::Unsupported),
        };
        let test = Predicate::test(left, op, vec![right], Truth::False);
        let test = if matches!(operator, Operator::Eq | Operator::Ne) {
            let number = left_ty == Ty::Num || right_ty == Ty::Num;
            let written = left_ty == Ty::Str || right_ty == Ty::Str;
            if number {
                test.converted(As::Number)
            } else if written {
                test.converted(As::Str)
            } else {
                test.converted(Choice::open(
                    &self.profile.unknown("expression_equality"),
                    As::Auto,
                    As::Str,
                ))
            }
        } else {
            test.converted(As::Number)
        };
        let test = if negated { test.negated() } else { test };
        self.at(test.written(operator.as_str()), at)
    }

    /// An expression as a predicate.
    pub(super) fn predicate(&mut self, expr: &Expr, cols: &Columns) -> Predicate {
        let at = expr.at;
        if self.depth >= DEPTH {
            return self.boxed_test(at, "expression", Why::Unsupported);
        }
        self.depth += 1;
        let test = match &expr.is {
            Kind::Binary(operands, operators) => match operators.first() {
                Some(&operator) if operands.len() == 2 && is_comparison(operator) => {
                    self.comparison(operands, operator, cols, at)
                }
                _ => self.truth(expr, cols, at),
            },
            Kind::Paren(inner) => match inner.expr() {
                Some(inner) => self.predicate(inner, cols),
                None => self.boxed_test(at, "expression", Why::Unsupported),
            },
            Kind::Not(operand) => {
                let inner = self.predicate(operand, cols);
                let settled = self.at(Predicate::settle(inner), at);
                Predicate::not(settled)
            }
            Kind::Call(call) => match self.call_test(call, cols) {
                Some(cond) => cond.test,
                None => self.truth(expr, cols, at),
            },
            _ => self.truth(expr, cols, at),
        };
        self.depth -= 1;
        self.at(test, at)
    }

    fn truth(&mut self, expr: &Expr, cols: &Columns, at: ByteSpan) -> Predicate {
        let (value, ty) = self.value(expr, cols);
        let value = if ty == Ty::Bool {
            value
        } else {
            self.at(Term::call("cast", vec![value]).with("to", "bool"), at)
        };
        Predicate::truth(value)
    }
}

fn is_comparison(operator: Operator) -> bool {
    matches!(
        operator,
        Operator::Eq | Operator::Ne | Operator::Lt | Operator::Le | Operator::Gt | Operator::Ge
    )
}
