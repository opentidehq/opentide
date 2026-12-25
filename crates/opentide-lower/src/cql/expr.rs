//! Expressions, and how a column is read.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_cql::{SyntaxKind, SyntaxNode, SyntaxToken};
use opentide_parse::ast::AstNode;

use crate::form::{Argument, Boxed, Choice, Constant, Op, Predicate, Term, Why};
use crate::words::{As, Truth};

use super::args::{Arg, Call};
use super::filter::{number, parameter_default};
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

/// The tokens of a binary expression's operators, in their order.
fn operators(of: &SyntaxNode) -> Vec<SyntaxToken> {
    of.children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| {
            matches!(
                t.text(),
                "==" | "!=" | "<" | "<=" | ">" | ">=" | "<=>" | "+" | "-" | "*" | "/" | "%"
            )
        })
        .collect()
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
        if let Some(element) = cols.elements.get(name) {
            return (self.at(Term::element(element), at), false);
        }
        let made = cols.made.contains(name);
        let element = name
            .strip_suffix(']')
            .and_then(|n| n.split_once('['))
            .filter(|(base, _)| cols.lists.contains(*base));
        let (term, numeric) = if let Some((base, index)) = element {
            match index.parse::<i64>() {
                Ok(index) => {
                    let list = self.at(Term::field(base, None), at);
                    let index = self.at(Term::constant(Constant::Int(index)), at);
                    (Term::call("get", vec![list, index]), false)
                }
                Err(_) => (Term::constant(Constant::Missing), false),
            }
        } else if cols.lists.contains(name) {
            // The vendor has no field of the name, only its elements.
            (Term::constant(Constant::Missing), false)
        } else if made {
            (Term::field(name, None), cols.numbers.contains(name))
        } else if name == "@timestamp" && !cols.no_time {
            (millis("$time"), true)
        } else if name == "@ingesttimestamp" && !cols.changed {
            (millis("$arrived"), true)
        } else if name == "@id" && !cols.changed {
            (Term::field("$id", None), false)
        } else if name.starts_with('$') {
            (Term::field(&format!("${name}"), None), false)
        } else {
            (Term::field(name, None), false)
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
        let at = arg.at();
        match &arg.expr {
            Some(expr) => self.value(expr, cols),
            None if arg.node.kind() == SyntaxKind::ARGUMENT_NAME => {
                let name = text::text(self.query, &arg.node);
                if text::is_number(name) {
                    (self.at(number(name), at), Ty::Num)
                } else {
                    let (term, numeric) = self.read(&text::unquote(name), cols, at);
                    (term, if numeric { Ty::Num } else { Ty::Any })
                }
            }
            None => (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any),
        }
    }

    /// An expression as a value.
    pub(super) fn value(&mut self, expr: &ast::Expr, cols: &Columns) -> (Term, Ty) {
        let at = text::span(expr.syntax());
        if self.depth >= DEPTH {
            return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
        }
        self.depth += 1;
        let (term, ty) = match expr {
            ast::Expr::String(_) => {
                let of = text::unquote(text::text(self.query, expr.syntax()));
                (Term::text(&of), Ty::Str)
            }
            ast::Expr::Number(_) => (number(text::text(self.query, expr.syntax())), Ty::Num),
            ast::Expr::Boolean(_) => {
                let is = text::text(self.query, expr.syntax()).eq_ignore_ascii_case("true");
                (Term::constant(Constant::Bool(is)), Ty::Bool)
            }
            ast::Expr::FieldName(_) | ast::Expr::Tag(_) | ast::Expr::UnquotedPattern(_) => {
                let name = text::field_name(self.query, expr.syntax());
                let (term, numeric) = self.read(&name, cols, at);
                (term, if numeric { Ty::Num } else { Ty::Any })
            }
            ast::Expr::ParenthesizedExpression(of) => match of.expression() {
                Some(ast::AttributedExpr::Expr(inner)) => self.value(&inner, cols),
                _ => (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any),
            },
            ast::Expr::UnaryExpression(of) => self.unary(of, cols, at),
            ast::Expr::BinaryExpression(of) => self.binary(of, cols, at),
            ast::Expr::FunctionCall(of) => {
                let call = Call::read(self.query, of);
                self.call_value(&call, cols)
            }
            ast::Expr::QueryParameter(of) => {
                let any = self.at(Term::any(&self.profile.unknown("parameter_value")), at);
                let term = match parameter_default(self.query, of) {
                    Some(default) => {
                        let stated = self.at(Term::text(&default), at);
                        Term::open(&self.profile.unknown("parameter_default"), stated, any)
                    }
                    None => any,
                };
                (term, Ty::Any)
            }
            ast::Expr::Array(_) | ast::Expr::Subquery(_) | ast::Expr::NamedSubquery(_) => {
                (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any)
            }
        };
        self.depth -= 1;
        (self.at(term, at), ty)
    }

    fn unary(&mut self, of: &ast::UnaryExpression, cols: &Columns, at: ByteSpan) -> (Term, Ty) {
        let all = text::text(self.query, of.syntax());
        if text::is_number(all) {
            return (number(all), Ty::Num);
        }
        let Some(operand) = of.operand() else {
            return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
        };
        if all.starts_with('!') {
            let inner = self.predicate(&operand, cols);
            let settled = self.at(Predicate::settle(inner), at);
            let not = self.at(Predicate::not(settled), at);
            return (Term::bool(not), Ty::Bool);
        }
        let (value, ty) = self.value(&operand, cols);
        if all.starts_with('+') {
            return (value, ty);
        }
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

    fn binary(&mut self, of: &ast::BinaryExpression, cols: &Columns, at: ByteSpan) -> (Term, Ty) {
        let operands: Vec<ast::Expr> = of.exprs().collect();
        let operators = operators(of.syntax());
        if operands.len() != operators.len() + 1 || operands.len() > CHAIN {
            return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
        }
        if operands.len() == 2 && is_comparison(operators[0].text()) {
            let test = self.comparison(&operands, operators[0].text(), cols, at);
            return (Term::bool(test), Ty::Bool);
        }
        let mut operands = operands.iter();
        let Some(first) = operands.next() else {
            return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
        };
        let (mut left, mut ty) = self.value(first, cols);
        for (operator, next) in operators.iter().zip(operands) {
            let call = match operator.text() {
                "+" => "add",
                "-" => "subtract",
                "*" => "multiply",
                "/" => "divide",
                "%" => "modulo",
                _ => {
                    return (self.boxed_term(at, "expression", Why::Unsupported), Ty::Any);
                }
            };
            let (right, right_ty) = self.value(next, cols);
            let a = self.numeric(left, ty, at);
            let b = self.numeric(right, right_ty, at);
            let term = Term::call(call, vec![a, b]).written(operator.text());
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
        operands: &[ast::Expr],
        operator: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        let (left, left_ty) = self.value(&operands[0], cols);
        let (right, right_ty) = self.value(&operands[1], cols);
        let negated = operator == "!=";
        let op = match operator {
            "==" | "!=" => Op::Eq(None),
            "<" => Op::Lt,
            "<=" => Op::Le,
            ">" => Op::Gt,
            ">=" => Op::Ge,
            _ => return self.boxed_test(at, "expression", Why::Unsupported),
        };
        let test = Predicate::test(left, op, vec![right], Truth::False);
        let test = if matches!(operator, "==" | "!=") {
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
        self.at(test.written(operator), at)
    }

    /// An expression as a predicate.
    pub(super) fn predicate(&mut self, expr: &ast::Expr, cols: &Columns) -> Predicate {
        let at = text::span(expr.syntax());
        if self.depth >= DEPTH {
            return self.boxed_test(at, "expression", Why::Unsupported);
        }
        self.depth += 1;
        let test = match expr {
            ast::Expr::BinaryExpression(of) => {
                let operands: Vec<ast::Expr> = of.exprs().collect();
                let operators = operators(of.syntax());
                match operators.first() {
                    Some(operator) if operands.len() == 2 && is_comparison(operator.text()) => {
                        self.comparison(&operands, operator.text(), cols, at)
                    }
                    _ => self.truth(expr, cols, at),
                }
            }
            ast::Expr::ParenthesizedExpression(of) => match of.expression() {
                Some(ast::AttributedExpr::Expr(inner)) => self.predicate(&inner, cols),
                _ => self.boxed_test(at, "expression", Why::Unsupported),
            },
            ast::Expr::UnaryExpression(of)
                if text::text(self.query, of.syntax()).starts_with('!') =>
            {
                match of.operand() {
                    Some(operand) => {
                        let inner = self.predicate(&operand, cols);
                        let settled = self.at(Predicate::settle(inner), at);
                        Predicate::not(settled)
                    }
                    None => self.boxed_test(at, "expression", Why::Unsupported),
                }
            }
            ast::Expr::FunctionCall(of) => {
                let call = Call::read(self.query, of);
                match self.call_test(&call, cols) {
                    Some(cond) => cond.test,
                    None => self.truth(expr, cols, at),
                }
            }
            _ => self.truth(expr, cols, at),
        };
        self.depth -= 1;
        self.at(test, at)
    }

    fn truth(&mut self, expr: &ast::Expr, cols: &Columns, at: ByteSpan) -> Predicate {
        let (value, ty) = self.value(expr, cols);
        let value = if ty == Ty::Bool {
            value
        } else {
            self.at(Term::call("cast", vec![value]).with("to", "bool"), at)
        };
        Predicate::truth(value)
    }
}

fn is_comparison(operator: &str) -> bool {
    matches!(operator, "==" | "!=" | "<" | "<=" | ">" | ">=")
}
