//! Expressions: terms and predicates.
//!
//! Verus: out of scope (rule 4): it reads `rowan` trees

use opentide_core::ByteSpan;
use opentide_kql::SyntaxNode;
use opentide_kql::ast::{
    Argument, ComparisonExpr, Expr, ExpressionList, FunctionCall, InExpr, LetValue,
    TabularExpression, TabularPrimary,
};
use opentide_mir::Kind as Is;
use opentide_parse::ast::AstNode as _;

use super::outline::connective;
use super::types::{Table, Type};
use super::{Bound, Env, Kql, Scope, bare, literal, name_of, span};
use crate::form::{
    Agg, Aggregate, Argument as BoxArgument, Boxed, Choice, Constant, Json, Keys, Op, Plan,
    Predicate, Term, Via, Why, under,
};
use crate::profile::{Given, Lowers, asks};
use crate::seal::Connective;
use crate::words::{
    As, Case, Dialect as Regexes, Elements, OnEmpty, Quantor, Span as Whole, Truth, WordPart,
};

/// What an expression is.
pub(super) enum Expressed {
    Value(Term, Type),
    Test(Predicate),
}

/// The rows an expression reads, and what it may use of them.
pub(super) struct Row<'t> {
    pub(super) columns: &'t [(String, Type)],
    pub(super) open: bool,
    /// The side its columns are on, in a join.
    pub(super) side: Option<&'static str>,
    /// Whether `prev`, `row_number` and their like may stand here.
    ///
    /// Each is a column of its own; with `true`, it reads the rows up to its own.
    pub(super) windows: Option<Vec<(String, Aggregate, bool)>>,
    /// The aggregates found, where they may stand here.
    pub(super) aggregates: Option<super::aggregate::Found>,
    /// In a `search`, where a text alone is looked for in the whole row: whether
    /// by exact case.
    pub(super) search: Option<bool>,
}

impl<'t> Row<'t> {
    pub(super) fn of(table: &'t Table) -> Self {
        Self {
            columns: &table.columns,
            open: table.open,
            side: None,
            windows: None,
            aggregates: None,
            search: None,
        }
    }

    pub(super) fn nothing() -> Self {
        Self {
            columns: &[],
            open: false,
            side: None,
            windows: None,
            aggregates: None,
            search: None,
        }
    }

    pub(super) fn find(&self, name: &str) -> Option<Type> {
        self.columns
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, ty)| *ty)
    }
}

/// The text a value is, where it is one.
pub(super) fn as_text(of: &Json) -> Option<&str> {
    match &of.kind {
        Is::Str(text) => Some(text),
        _ => None,
    }
}

/// The constant text of a term, where it is one.
pub(super) fn text_of(term: &Term) -> Option<&str> {
    match term.as_constant() {
        Some((value, None)) => match &value.kind {
            Is::Str(text) => Some(text),
            _ => None,
        },
        _ => None,
    }
}

/// The whole number a term is, where it is one.
pub(super) fn whole_of(term: &Term) -> Option<i64> {
    match term.as_constant() {
        Some((value, None)) => match value.kind {
            Is::Int(n) => Some(n),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a string operator is written negated.
fn negates(written: &str) -> bool {
    written.starts_with('!') || written.starts_with("not")
}

/// Whether a constant is a list whose elements are all texts, and those.
fn texts_of(term: &Term) -> Option<Vec<&str>> {
    let (value, None) = term.as_constant()? else {
        return None;
    };
    match &value.kind {
        Is::Str(text) => Some(vec![text]),
        Is::List(all) => all
            .iter()
            .map(|one| match &one.kind {
                Is::Str(text) => Some(text.as_str()),
                _ => None,
            })
            .collect(),
        _ => None,
    }
}

impl Expressed {
    /// It, made of a part of the text.
    fn at(self, at: ByteSpan, via: &[Via]) -> Self {
        match self {
            Self::Value(term, ty) => Self::Value(term.at(at, via), ty),
            Self::Test(test) => Self::Test(test.at(at, via)),
        }
    }
}

impl Given {
    /// It as an argument of a box.
    fn argued(self) -> BoxArgument {
        BoxArgument::Of(match self.test {
            Some(test) => Term::bool(test),
            None => self.term,
        })
    }
}

/// Whether a term is a column, a constant or the whole row, and so holds
/// nothing else of the query.
fn is_plain_value(term: &Term) -> bool {
    ["field", "const", "row"]
        .iter()
        .any(|key| under(term.draft(), key).is_some())
}

/// Whether a term is the whole row, `*`.
fn on_row(term: &Term) -> bool {
    under(term.draft(), "row").is_some()
}

/// A search of every column for one of `values`: a text is searched, and a number
/// is found by the text that reads as it, never by a part of its digits (measured:
/// `* contains "462"` does not find the number 4625). A number inside a dynamic
/// value is taken as any other, though Kusto searches the text of that one.
fn in_row(row: Term, op: Op, values: Vec<Term>, negated: bool) -> Predicate {
    let missing = if negated { Truth::True } else { Truth::False };
    let test = |row: Term, op: Op, values: Vec<Term>| {
        let test = Predicate::test(row, op, values, missing).elements(Elements::Any);
        if negated { test.negated() } else { test }
    };
    let texts: Option<Vec<&str>> = values.iter().map(text_of).collect();
    let Some(texts) = texts else {
        // A text that the query computes: nobody knows yet if it reads as a number.
        return test(row, op, values).converted(As::Str);
    };
    let numbers: Vec<Term> = texts
        .into_iter()
        .filter_map(literal::searched)
        .map(Term::constant)
        .collect();
    if numbers.is_empty() {
        return test(row, op, values);
    }
    let by_number = test(row.again(), Op::Eq(None), numbers);
    let by_text = test(row, op, values);
    if negated {
        Predicate::all(vec![by_text, by_number])
    } else {
        Predicate::some_of(vec![by_text, by_number])
    }
}

/// Whether a text is one that JSON writes as it is and no number or word of
/// JSON holds: then the text of any dynamic value answers a search for it.
fn is_plain(text: &str) -> bool {
    text.len() > 1
        && text
            .bytes()
            .all(|b| b.is_ascii_alphabetic() || b"_ -./@".contains(&b))
        && text.bytes().any(|b| b.is_ascii_alphabetic())
        && !["true", "false", "null"]
            .iter()
            .any(|word| word.contains(&text.to_ascii_lowercase()))
}

impl Kql<'_> {
    /// An expression as a term.
    pub(super) fn term(&mut self, of: &Expr, env: &Scope, row: &mut Row<'_>) -> (Term, Type) {
        match self.expr(of, env, row) {
            Expressed::Value(term, ty) => (term, ty),
            Expressed::Test(test) => (Term::bool(test), Type::Bool),
        }
    }

    /// An expression as a predicate.
    pub(super) fn test(&mut self, of: &Expr, env: &Scope, row: &mut Row<'_>) -> Predicate {
        let at = self.s.place(span(bare(of).syntax()));
        if let (Some(exact), Expr::Literal(text)) = (row.search, bare(of))
            && let Some((Constant::Text(text), _)) = literal::constant(&text)
        {
            return self.anywhere(&text, exact).at(at, self.s.via());
        }
        let test = match self.expr(of, env, row) {
            Expressed::Test(test) => test,
            Expressed::Value(term, ty) => {
                let term = self.converted(term, ty, Type::Bool);
                Predicate::truth(term)
            }
        };
        test.at(at, self.s.via())
    }

    /// A text a `search` looks for in every column: a whole word, or with `*` at an
    /// end the start or the end of one.
    fn anywhere(&mut self, text: &str, exact: bool) -> Predicate {
        let (from, to) = (text.starts_with('*'), text.ends_with('*') && text.len() > 1);
        let inner = text.trim_matches('*');
        let op = match (from, to, exact) {
            _ if inner.is_empty() => return Predicate::literal(Truth::True),
            (true, true, false) => "contains",
            (true, true, true) => "contains_cs",
            (false, true, false) => "hasprefix",
            (false, true, true) => "hasprefix_cs",
            (true, false, false) => "hassuffix",
            (true, false, true) => "hassuffix_cs",
            (false, false, false) => "has",
            (false, false, true) => "has_cs",
        };
        let values = vec![(Term::text(inner), Type::Str)];
        let found = if inner.contains('*') {
            None
        } else {
            self.on_text(op, op, (Term::row(), Type::Dyn), values, Quantor::Any)
        };
        found.unwrap_or_else(|| {
            let args = vec![BoxArgument::Of(Term::text(text)), BoxArgument::Row];
            Predicate::truth(Term::boxed(Boxed::new("search", Why::Unsupported, args)))
        })
    }

    /// An expression as a term of a type.
    pub(super) fn typed(&mut self, of: &Expr, to: Type, env: &Scope, row: &mut Row<'_>) -> Term {
        let (term, ty) = self.term(of, env, row);
        self.converted(term, ty, to)
    }

    fn expr(&mut self, of: &Expr, env: &Scope, row: &mut Row<'_>) -> Expressed {
        let of = bare(of);
        let at = self.s.place(span(of.syntax()));
        if self.level >= super::MOST_LEVELS {
            return self
                .lost(of.syntax(), "an expression this deep")
                .at(at, self.s.via());
        }
        self.level += 1;
        let read = self.read(&of, env, row);
        self.level -= 1;
        let whole = match &read {
            Expressed::Value(term, _) => super::fits(term.draft()),
            Expressed::Test(test) => super::fits(test.draft()),
        };
        let read = if whole {
            read
        } else {
            self.lost(of.syntax(), "an expression this large")
        };
        read.at(at, self.s.via())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn read(&mut self, of: &Expr, env: &Scope, row: &mut Row<'_>) -> Expressed {
        if let Some((what, parts)) = connective(of) {
            let mut tests: Vec<Predicate> =
                parts.iter().map(|part| self.test(part, env, row)).collect();
            return Expressed::Test(match what {
                Connective::All => Predicate::all(tests),
                Connective::Any => Predicate::some_of(tests),
                Connective::Not => match tests.pop() {
                    Some(one) => Predicate::not(one),
                    None => Predicate::literal(Truth::Unknown),
                },
            });
        }
        match of {
            Expr::ComparisonExpr(of) => self.comparison(of, env, row),
            Expr::InExpr(of) => self.membership(of, env, row),
            Expr::BetweenExpr(of) => {
                let written = of.op().map(|t| t.text().to_owned()).unwrap_or_default();
                let (Some(lhs), Some(range)) = (of.lhs(), of.range()) else {
                    return self.lost(of.syntax(), "between");
                };
                let (Some(from), Some(to)) = (range.from(), range.to()) else {
                    return self.lost(of.syntax(), "between");
                };
                let (value, ty) = self.term(&lhs, env, row);
                let (from, from_ty) = self.term(&from, env, row);
                let (to, to_ty) = self.term(&to, env, row);
                // `t between (start .. 1d)` ends a day after its start.
                let (to, to_ty) = if from_ty == Type::Time && to_ty == Type::Span {
                    (Term::call("add", vec![from.again(), to]), Type::Time)
                } else {
                    (to, to_ty)
                };
                let low = self.compared(value.again(), ty, Op::Ge, from, from_ty, ">=");
                let high = self.compared(value, ty, Op::Le, to, to_ty, "<=");
                let within = Predicate::all(vec![low, high]);
                Expressed::Test(if written.starts_with('!') {
                    Predicate::not(within).written(&written)
                } else {
                    within.written(&written)
                })
            }
            Expr::AdditiveExpr(of) => {
                let signs = of.op();
                self.chain(of.exprs(), &signs, env, row)
            }
            Expr::MultiplicativeExpr(of) => {
                let signs = of.op();
                self.chain(of.exprs(), &signs, env, row)
            }
            Expr::UnaryExpr(of) => {
                let Some(operand) = of.operand() else {
                    return self.lost(of.syntax(), "-");
                };
                let (term, ty) = self.term(&operand, env, row);
                if of.op().is_some_and(|t| t.text() == "+") {
                    return Expressed::Value(term, ty);
                }
                self.negative(term, ty)
            }
            Expr::MemberExpr(of) => {
                let (Some(object), Some(member)) = (of.object(), of.member()) else {
                    return self.lost(of.syntax(), ".");
                };
                let name = name_of(&member);
                // `$left.a` is of a join's `on`, which reads its pairs itself.
                // Anywhere else nothing has a left or a right.
                if let Expr::NameRef(side) = &object
                    && let Some(side) = side.name()
                    && matches!(side.text(), "$left" | "$right")
                {
                    return self.lost(of.syntax(), ".");
                }
                let (object, ty) = self.term(&object, env, row);
                let object = self.converted(object, ty, Type::Dyn);
                Expressed::Value(
                    Term::call("get", vec![object, Term::text(&name)]),
                    Type::Dyn,
                )
            }
            Expr::IndexExpr(of) => {
                let (Some(object), Some(index)) = (of.object(), of.index()) else {
                    return self.lost(of.syntax(), "[]");
                };
                let (object, ty) = self.term(&object, env, row);
                let object = self.converted(object, ty, Type::Dyn);
                let (index, ty) = self.term(&index, env, row);
                let index = if ty.is_loose() {
                    index
                } else if ty.is_whole() {
                    self.converted(index, ty, Type::Long)
                } else {
                    self.converted(index, ty, Type::Str)
                };
                Expressed::Value(Term::call("get", vec![object, index]), Type::Dyn)
            }
            Expr::FunctionCall(of) => self.call(of, env, row),
            Expr::MemberCallExpr(of) => self.lost(of.syntax(), "a call of a member"),
            Expr::ToscalarExpr(of) => {
                let Some(body) = of.body() else {
                    return self.lost(of.syntax(), "toscalar");
                };
                if let Some((term, ty)) = self.value_of(&body, env, row) {
                    return Expressed::Value(term, ty);
                }
                let table = self.tabular(&body, env);
                self.scalar(table)
                    .unwrap_or_else(|| self.lost(of.syntax(), "toscalar"))
            }
            Expr::NameRef(of) => {
                let Some(name) = of.name() else {
                    return self.lost(of.syntax(), "a name");
                };
                self.name(&name_of(&name), span(of.syntax()), env, row)
            }
            Expr::Literal(of) => match literal::constant(of) {
                Some((value, ty)) => Expressed::Value(Term::constant(value), ty),
                None => self.lost(of.syntax(), "a literal"),
            },
            Expr::DynamicLiteral(of) => match literal::dynamic(of) {
                Some(value) => {
                    let value = match value.kind {
                        Is::Null => Constant::Missing,
                        Is::Real(bits) => Constant::Real(f64::from_bits(bits)),
                        _ => Constant::Json(value),
                    };
                    Expressed::Value(Term::constant(value), Type::Dyn)
                }
                None => self.lost(of.syntax(), "dynamic"),
            },
            Expr::StarExpr(_) => Expressed::Value(Term::row(), Type::Dyn),
            Expr::ParenExpr(of) => match of.expr() {
                Some(inner) => self.read(&inner, env, row),
                None => self.lost(of.syntax(), "()"),
            },
            Expr::OrExpr(_) | Expr::AndExpr(_) => self.lost(of.syntax(), "a connective"),
        }
    }

    /// An expression nobody lowers: a box over the whole row. Its type is not
    /// known, so `parse_json` of it has to read a text.
    fn lost(&mut self, node: &SyntaxNode, name: &str) -> Expressed {
        let mut of = self.whole_text(node);
        of.push(BoxArgument::Row);
        Expressed::Value(
            Term::boxed(Boxed::new(name, Why::Unsupported, of)),
            Type::Unknown,
        )
    }

    /// What a name stands for: a column first, as Kusto reads it, then a `let`.
    fn name(&mut self, name: &str, at: ByteSpan, env: &Scope, row: &Row<'_>) -> Expressed {
        if let Some(ty) = row.find(name) {
            return Expressed::Value(Term::field(name, row.side), ty);
        }
        match env.find(name) {
            Some(Bound::Value(term, ty)) => Expressed::Value(term.again(), *ty),
            Some(Bound::Scalar(value, scope, place)) => {
                self.uses(*place);
                let (value, scope) = (value.clone(), scope.clone());
                // `let T = SigninLogs;` is a table: the parser cannot know.
                self.expanded(&format!("let::{name}"), at, |kql| {
                    kql.expr(&value, &scope, &mut Row::nothing())
                })
            }
            Some(Bound::Tabular(..) | Bound::Plan(..)) => {
                let table = self.table_named(name, at, env);
                self.scalar(table)
                    .unwrap_or_else(|| self.undefined(name, at))
            }
            Some(Bound::Function(..)) => self.function(name, at, &[], env, row),
            Some(Bound::Root) | None => Expressed::Value(
                Term::field(name, row.side),
                if row.open {
                    custom(name)
                } else {
                    Type::Unknown
                },
            ),
        }
    }

    /// Something made inside an expansion, or a box where there are too many.
    pub(super) fn expanded(
        &mut self,
        name: &str,
        at: ByteSpan,
        make: impl FnOnce(&mut Self) -> Expressed,
    ) -> Expressed {
        if !self.may_expand() {
            return self.undefined(name.trim_start_matches("let::"), at);
        }
        self.enter(name, at);
        let result = make(self);
        self.s.leave();
        result
    }

    pub(super) fn enter(&mut self, name: &str, at: ByteSpan) {
        self.s.enter(name, at, "query");
    }

    /// The first column of a table's one row.
    /// `None` when nobody knows which that is.
    fn scalar(&mut self, table: Table) -> Option<Expressed> {
        let (name, ty) = table.columns.first().cloned()?;
        let plan = format!("scalar::{}", self.number());
        let plan = self.s.plan(&plan, table.plan, true);
        let term = Term::scalar(plan, &name);
        // No row gives no value, and a string has one.
        let term = if ty == Type::Str {
            Term::call("coalesce", vec![term, Term::text("")])
        } else {
            term
        };
        Some(Expressed::Value(term, ty))
    }

    /// A name of the query that is not lowered: a box with its definition.
    fn undefined(&mut self, name: &str, at: ByteSpan) -> Expressed {
        let mut of = self.called(at);
        of.extend(self.definitions(name, at.start));
        of.push(BoxArgument::Row);
        let of = Boxed::new(name, Why::Unsupported, of);
        let of = Term::boxed(of).at(self.s.place(at), self.s.via());
        Expressed::Value(of, Type::Unknown)
    }

    /// A value as another type, as the profile's row of the pair says.
    pub(super) fn converted(&mut self, term: Term, from: Type, to: Type) -> Term {
        if from == to || to == Type::Unknown || to == Type::Dyn {
            return term;
        }
        // A module's number is whole or not by itself.
        if from.is_whole() && matches!(to, Type::Long | Type::Real) {
            return term;
        }
        if let Some((value, None)) = term.as_constant() {
            let made = match (&value.kind, to) {
                (Is::Null, Type::Str) => Some(Constant::Text(String::new())),
                (Is::Null, _) => Some(Constant::Missing),
                (Is::Str(text), Type::Time) => literal::datetime(text).map(Constant::Time),
                (Is::Str(text), Type::Span) => literal::timespan(text).map(Constant::Duration),
                (Is::Str(text), Type::Int) => {
                    text.parse::<i32>().ok().map(|n| Constant::Int(n.into()))
                }
                (Is::Str(text), Type::Long) => text.parse().ok().map(Constant::Int),
                (Is::Int(n), Type::Str) => Some(Constant::Text(n.to_string())),
                (Is::Str(text), Type::Bool) => match text.to_ascii_lowercase().as_str() {
                    "true" => Some(Constant::Bool(true)),
                    "false" => Some(Constant::Bool(false)),
                    _ => None,
                },
                (Is::Bool(b), Type::Str) => {
                    Some(Constant::Text(if *b { "True" } else { "False" }.to_owned()))
                }
                _ => None,
            };
            if let Some(made) = made {
                return Term::constant(made);
            }
        }
        let from = if from.is_loose() { Type::Dyn } else { from };
        let name = format!("{}::{}", from.name(), to.name());
        self.made("conversion", &name, vec![(term, None)])
    }

    /// The term a row of the profile makes of arguments; a box where it has none.
    pub(super) fn made(
        &mut self,
        of: &str,
        name: &str,
        args: Vec<(Term, Option<Predicate>)>,
    ) -> Term {
        let given: Vec<Given> = args
            .into_iter()
            .map(|(term, test)| Given { term, test })
            .collect();
        let profile = self.s.profile;
        // These splice in all they are given, and would make a call of nothing.
        let empty =
            given.is_empty() && matches!(name, "min_of" | "max_of" | "array_concat" | "set_union");
        // A function that takes several counts of arguments has a row for each.
        let row = profile
            .row(of, &format!("{name}::{}", given.len()))
            .or_else(|| profile.row(of, name));
        if let Some(row) = row.filter(|_| !empty) {
            match (&row.lowers, row.fill(&given)) {
                (Lowers::Term(_), Some(made)) => return Term::from_json(made),
                (Lowers::Test(_), Some(made)) => return Term::bool(Predicate::from_json(made)),
                (Lowers::Box(signature), _) => {
                    let args = given.into_iter().map(Given::argued).collect();
                    return Term::boxed(signature.of(name, args));
                }
                _ => {}
            }
        }
        let known = row.is_some() || of != "function" || self.catalog.function(name).is_some();
        let why = if known {
            Why::Unsupported
        } else {
            self.s.used(format!("function::{name}"));
            Why::Unresolved
        };
        let args = given.into_iter().map(Given::argued).collect();
        Term::boxed(Boxed::new(name, why, args))
    }

    fn negative(&mut self, term: Term, ty: Type) -> Expressed {
        if let Some((value, kind)) = term.as_constant() {
            let minus = match (&value.kind, kind) {
                (Is::Int(n), None) => n.checked_neg().map(Constant::Int),
                (Is::Real(bits), _) => Some(Constant::Real(-f64::from_bits(*bits))),
                _ => None,
            };
            if let Some(minus) = minus {
                return Expressed::Value(Term::constant(minus), ty);
            }
        }
        let (term, ty) = if ty.is_loose() {
            (self.converted(term, ty, Type::Real), Type::Real)
        } else {
            (term, ty)
        };
        Expressed::Value(
            Term::call("multiply", vec![term, Term::constant(Constant::Int(-1))]),
            ty,
        )
    }

    /// `a + b - c`, `a * b / c`, from the left.
    fn chain(
        &mut self,
        parts: impl Iterator<Item = Expr>,
        signs: &[opentide_kql::SyntaxToken],
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Expressed {
        let mut all: Vec<(Term, Type)> = parts.map(|part| self.term(&part, env, row)).collect();
        // Whole numbers add up in any order, so many of them need not nest deep.
        let whole = |(_, ty): &(Term, Type)| ty.is_whole();
        if signs.iter().all(|sign| sign.text() == "+") && all.iter().all(whole) {
            while all.len() > 2 {
                let mut pairs = Vec::with_capacity(all.len().div_ceil(2));
                let mut rest = all.into_iter();
                while let Some(left) = rest.next() {
                    pairs.push(match rest.next() {
                        Some(right) => self.operated(left, "+", right),
                        None => left,
                    });
                }
                all = pairs;
            }
        }
        let mut all = all.into_iter();
        let Some(mut sofar) = all.next() else {
            return Expressed::Value(Term::constant(Constant::Missing), Type::Unknown);
        };
        // Past so many the expression nests too deep, and `expr` makes it a box.
        for (sign, right) in signs.iter().zip(all).take(super::DEEPEST) {
            sofar = self.operated(sofar, sign.text(), right);
        }
        Expressed::Value(sofar.0, sofar.1)
    }

    fn operated(&mut self, left: (Term, Type), sign: &str, right: (Term, Type)) -> (Term, Type) {
        let ((a, at), (b, bt)) = (left, right);
        if at == Type::Unknown || bt == Type::Unknown {
            return self.untyped((a, at), sign, (b, bt));
        }
        // A dynamic value takes part as the number, or the time, it is.
        let loose = |other: Type| match other {
            Type::Time | Type::Span => other,
            Type::Int | Type::Long => Type::Long,
            _ => Type::Real,
        };
        let (a, at) = if at.is_loose() {
            let to = loose(bt);
            (self.converted(a, at, to), to)
        } else {
            (a, at)
        };
        let (b, bt) = if bt.is_loose() {
            let to = loose(at);
            (self.converted(b, bt, to), to)
        } else {
            (b, bt)
        };
        let number = at.or(bt);
        let (name, ty) = match (sign, at, bt) {
            ("+", Type::Time, Type::Span) | ("+", Type::Span, Type::Time) => ("add", Type::Time),
            ("+", Type::Span, Type::Span) => ("add", Type::Span),
            ("-", Type::Time, Type::Time) | ("-", Type::Span, Type::Span) => {
                ("subtract", Type::Span)
            }
            ("-", Type::Time, Type::Span) => ("subtract", Type::Time),
            ("*", Type::Span, n) | ("*", n, Type::Span) if n.is_number() => {
                ("multiply", Type::Span)
            }
            ("/", Type::Span, Type::Span) => ("divide", Type::Real),
            ("/", Type::Span, n) if n.is_number() => ("divide", Type::Span),
            (_, a, b) if a.is_number() && b.is_number() => match sign {
                "+" => ("add", number),
                "-" => ("subtract", number),
                "*" => ("multiply", number),
                "/" => ("divide", number),
                _ => ("modulo", number),
            },
            _ => {
                return (
                    Term::boxed(Boxed::new(
                        sign,
                        Why::Unsupported,
                        vec![BoxArgument::Of(a), BoxArgument::Of(b)],
                    )),
                    Type::Unknown,
                );
            }
        };
        let row = match (name, ty) {
            ("divide", Type::Real) => "divide::real",
            ("divide", Type::Span) => "divide::timespan",
            ("divide", _) => "divide::long",
            (other, _) => other,
        };
        // Nothing divides by a constant that is not 0 and gives no number.
        let plain = whole_of(&b).is_some_and(|n| n != 0)
            || matches!(b.as_constant(), Some((_, Some("duration" | "real"))));
        let row = if row == "divide::real" && plain {
            "divide::real::constant"
        } else {
            row
        };
        (self.made("arithmetic", row, vec![(a, None), (b, None)]), ty)
    }

    /// An operator on a column whose type nobody gave. KQL converts no operand of
    /// one, so the value is what it is: a time, a duration or a number.
    fn untyped(&mut self, left: (Term, Type), sign: &str, right: (Term, Type)) -> (Term, Type) {
        let mut value = |(of, ty): (Term, Type)| match ty {
            Type::Dyn => self.converted(of, ty, Type::Real),
            _ => of,
        };
        let types = (left.1, right.1);
        let (a, b) = (value(left), value(right));
        let (row, ty) = match (sign, types.0, types.1) {
            ("+", Type::Time, _) | ("+", _, Type::Time) => ("add", Type::Time),
            ("-", _, Type::Time) => ("subtract", Type::Span),
            ("+", ..) => ("add", Type::Unknown),
            ("-", ..) => ("subtract", Type::Unknown),
            ("*", Type::Span, _) | ("*", _, Type::Span) => ("multiply", Type::Span),
            ("*", ..) => ("multiply", Type::Unknown),
            ("/", _, Type::Span) => ("divide::real::constant", Type::Real),
            ("/", ..) => ("divide::unknown", Type::Unknown),
            _ => ("modulo", Type::Unknown),
        };
        (self.made("arithmetic", row, vec![(a, None), (b, None)]), ty)
    }

    /// How a test ignores letter case, from what it compares with. On a text of
    /// ASCII, Kusto folds ASCII alone: `contains "kelvin"` is false of a Kelvin
    /// sign. Else it compares lower-case letters one by one, which is Unicode's
    /// simple folding but for a few letters.
    fn folds(&self, values: &[Term]) -> Choice<Case> {
        let texts: Option<Vec<Vec<&str>>> = values.iter().map(texts_of).collect();
        let Some(texts) = texts else {
            return Choice::open(
                &self.s.profile.unknown("letter-case"),
                Case::Ascii,
                Case::Simple,
            );
        };
        let mut all = texts.iter().flatten();
        if all.clone().all(|t| t.is_ascii()) {
            return Choice::of(Case::Ascii);
        }
        if all.all(|t| t.chars().all(folds_simply)) {
            return Choice::of(Case::Simple);
        }
        Choice::open(
            &self.s.profile.unknown("letter-case"),
            Case::Ascii,
            Case::Simple,
        )
    }

    fn comparison(&mut self, of: &ComparisonExpr, env: &Scope, row: &mut Row<'_>) -> Expressed {
        let (Some(lhs), Some(rhs)) = (of.lhs(), of.rhs()) else {
            return self.lost(of.syntax(), "a comparison");
        };
        let written = if of.matches_token().is_some() {
            "matches regex".to_owned()
        } else {
            of.op().map(|t| t.text().to_owned()).unwrap_or_default()
        };
        let (left, lt) = self.term(&lhs, env, row);
        let (right, rt) = self.term(&rhs, env, row);
        let plain = written.trim_start_matches('!').trim_start_matches("not");
        let op = match written.as_str() {
            "==" if on_row(&left) => None,
            "==" | "!=" | "<>" => {
                let test = self.compared(left, lt, Op::Eq(None), right, rt, &written);
                return Expressed::Test(if written == "==" {
                    test
                } else {
                    test.negated()
                });
            }
            "<" => Some(Op::Lt),
            "<=" => Some(Op::Le),
            ">" => Some(Op::Gt),
            ">=" => Some(Op::Ge),
            _ => None,
        };
        if let Some(op) = op {
            return Expressed::Test(self.compared(left, lt, op, right, rt, &written));
        }
        let test = self.on_text(plain, &written, (left, lt), vec![(right, rt)], Quantor::Any);
        test.map_or_else(|| self.lost(of.syntax(), &written), Expressed::Test)
    }

    /// Two values compared. A dynamic one is first converted to the other's type.
    fn compared(
        &mut self,
        left: Term,
        lt: Type,
        op: Op,
        right: Term,
        rt: Type,
        written: &str,
    ) -> Predicate {
        // A bool beside a number is 1 or 0.
        let (left, lt) = if lt == Type::Bool && rt.is_number() {
            (self.converted(left, lt, Type::Long), Type::Long)
        } else {
            (left, lt)
        };
        let (right, rt) = if rt == Type::Bool && lt.is_number() {
            (self.converted(right, rt, Type::Long), Type::Long)
        } else {
            (right, rt)
        };
        // A timespan beside a time counts from the year 1, and none a module holds
        // reaches its first time.
        let early = || Term::constant(Constant::Time(i64::MIN));
        let (left, lt) = if lt == Type::Span && rt == Type::Time {
            (early(), Type::Time)
        } else {
            (left, lt)
        };
        let (right, rt) = if rt == Type::Span && lt == Type::Time {
            (early(), Type::Time)
        } else {
            (right, rt)
        };
        let equal = matches!(op, Op::Eq(_));
        let (left, right) = match (lt.is_loose(), rt.is_loose()) {
            (true, false) => (self.converted(left, lt, beside(rt)), right),
            (false, true) => {
                let right = self.converted(right, rt, beside(lt));
                (left, right)
            }
            (true, true) => (left, right),
            _ if lt == rt || (lt.is_number() && rt.is_number()) => (left, right),
            // A text beside a number or a time is read as one.
            _ if lt == Type::Str => (self.converted(left, lt, beside(rt)), right),
            _ if rt == Type::Str => {
                let right = self.converted(right, rt, beside(lt));
                (left, right)
            }
            _ => (left, right),
        };
        // `null == 1` is false and `null != 1` true, but `null == null` and
        // every order with a null are neither.
        let test = if equal {
            let given = if matches!(written, "!=" | "<>") {
                Truth::True
            } else {
                Truth::False
            };
            let test = Predicate::test(left, op, vec![right], given);
            if lt == Type::Str || rt == Type::Str {
                test
            } else {
                test.both_missing(Truth::Unknown)
            }
        } else {
            Predicate::test(left, op, vec![right], Truth::Unknown)
        };
        let test = if lt.is_loose() || rt.is_loose() {
            test.elements(Elements::Whole)
        } else {
            test
        };
        test.written(written)
    }

    /// A test of a text with a string operator, `plain`, which `written` may
    /// negate. `None` for an operator that is none.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn on_text(
        &mut self,
        plain: &str,
        written: &str,
        tested: (Term, Type),
        values: Vec<(Term, Type)>,
        matching: Quantor,
    ) -> Option<Predicate> {
        let negated = negates(written);
        let missing = if negated { Truth::True } else { Truth::False };
        let ends = |test: Predicate| if negated { test.negated() } else { test };
        let whole_row = on_row(&tested.0);
        // A dynamic value is a list of them, or else its text.
        let listed = matches!(plain, "has_any" | "has_all") || written.ends_with("in~");
        let values: Vec<Term> = values
            .into_iter()
            .map(|(value, ty)| {
                if ty == Type::Unknown || (listed && ty.is_loose()) {
                    value
                } else {
                    self.converted(value, ty, Type::Str)
                }
            })
            .collect();
        let fold = |exact: bool| {
            if exact {
                Choice::of(Case::Exact)
            } else {
                self.folds(&values)
            }
        };
        let words = |part| (Choice::of("letters_digits"), part);
        let (op, searched) = match plain {
            "==" => (Op::Eq(None), false),
            "=~" | "~" => (Op::Eq(Some(fold(false))), false),
            // `like` is an old name of `contains`: `*` and `%` stand for themselves.
            "contains" | "contains_cs" | "containscs" | "like" | "likecs" => (
                Op::Contains(fold(!matches!(plain, "contains" | "like"))),
                true,
            ),
            "startswith" | "startswith_cs" => (Op::Prefix(fold(plain != "startswith")), false),
            "endswith" | "endswith_cs" => (Op::Suffix(fold(plain != "endswith")), false),
            "has" | ":" | "has_cs" | "has_any" | "has_all" => {
                let (tokenizer, part) = words(WordPart::Whole);
                (Op::Word(fold(plain == "has_cs"), tokenizer, part), true)
            }
            "hasprefix" | "hasprefix_cs" => {
                let (tokenizer, part) = words(WordPart::Prefix);
                (Op::Word(fold(plain != "hasprefix"), tokenizer, part), true)
            }
            "hassuffix" | "hassuffix_cs" => {
                let (tokenizer, part) = words(WordPart::Suffix);
                (Op::Word(fold(plain != "hassuffix"), tokenizer, part), true)
            }
            "matches regex" => return Some(self.pattern(tested, values, written)),
            _ => return None,
        };
        // Every text has the empty one as a word.
        let word = matches!(op, Op::Word(..));
        let empty = |of: &Term| texts_of(of).map(|all| all.contains(&""));
        let empty_alone =
            |of: &Term| texts_of(of).is_some_and(|all| all.iter().all(|text| text.is_empty()));
        // A dynamic null has no text to search, and is not a text without letters.
        let present =
            (tested.1 == Type::Dyn && searched && values.iter().any(|v| empty(v) != Some(false)))
                .then(|| Predicate::present(tested.0.again()));
        let found = |test: Predicate| match present {
            Some(present) if negated => Predicate::some_of(vec![Predicate::not(present), test]),
            Some(present) => Predicate::all(vec![present, test]),
            None => test,
        };
        if whole_row {
            // Every row has the empty text in it.
            if searched && values.iter().any(|v| empty(v) == Some(true)) {
                return Some(self.settled(tested, values, !negated).written(written));
            }
            return Some(in_row(tested.0, op, values, negated).written(written));
        }
        let mut values = values;
        let mut or_empty = None;
        if word {
            match matching {
                Quantor::All if values.iter().all(&empty_alone) => {
                    let test = self.settled(tested, Vec::new(), !negated);
                    return Some(found(test.written(written)));
                }
                Quantor::All => values.retain(|v| !empty_alone(v)),
                Quantor::Any if values.iter().any(|v| empty(v) == Some(true)) => {
                    let test = self.settled(tested, values, !negated);
                    return Some(found(test.written(written)));
                }
                Quantor::Any => {
                    let open: Vec<Term> = values
                        .iter()
                        .filter(|v| empty(v).is_none())
                        .map(Term::again)
                        .collect();
                    if !open.is_empty() {
                        or_empty =
                            Some(Predicate::test(Term::text(""), Op::Eq(None), open, missing));
                    }
                }
            }
        }
        let (term, ty) = tested;
        let term = if ty.is_loose() && searched {
            // A search of a dynamic value does not see a fraction in it.
            let plain = values
                .iter()
                .all(|v| texts_of(v).is_some_and(|all| all.into_iter().all(is_plain)));
            let row = if plain {
                "dynamic::search"
            } else {
                "dynamic::search::other"
            };
            self.made("conversion", row, vec![(term, None)])
        } else {
            self.converted(term, ty, Type::Str)
        };
        let test = Predicate::test(term, op, values, missing)
            .matching(matching)
            .written(written);
        Some(found(match or_empty {
            Some(empty) if negated => Predicate::all(vec![ends(test), ends(empty)]),
            Some(empty) => Predicate::some_of(vec![test, empty]),
            None => ends(test),
        }))
    }

    /// A test that gives the same whatever is in the texts it reads. One that is
    /// more than a column or a constant is still read, so that the module has it.
    fn settled(&mut self, tested: (Term, Type), values: Vec<Term>, gives: bool) -> Predicate {
        let literal = if gives { Truth::True } else { Truth::False };
        let values = values.into_iter().map(|value| (value, Type::Str));
        let mut parts: Vec<Predicate> = std::iter::once(tested)
            .chain(values)
            .filter(|(of, _)| !is_plain_value(of))
            .map(|(of, ty)| {
                let of = self.converted(of, ty, Type::Str);
                let every = Op::Contains(Choice::of(Case::Exact));
                let test = Predicate::test(of, every, vec![Term::text("")], literal);
                if gives { test } else { test.negated() }
            })
            .collect();
        match parts.len() {
            0 => Predicate::literal(literal),
            1 => parts.remove(0),
            _ => Predicate::all(parts),
        }
    }

    /// `matches regex`: RE2's grammar, anywhere in the text. A leading `(?i)` is
    /// the letter case.
    fn pattern(&mut self, tested: (Term, Type), mut values: Vec<Term>, written: &str) -> Predicate {
        let whole_row = on_row(&tested.0);
        let mut case = Case::Exact;
        if let [value] = values.as_mut_slice()
            && let Some(text) = text_of(value)
            && let Some(rest) = text.strip_prefix("(?i)")
        {
            case = Case::Simple;
            *value = Term::text(rest);
        }
        let op = Op::Regex(Choice::of(case), Regexes::Re2, "", Whole::Part);
        if whole_row {
            return in_row(tested.0, op, values, false).written(written);
        }
        let term = self.converted(tested.0, tested.1, Type::Str);
        Predicate::test(term, op, values, Truth::False).written(written)
    }

    fn membership(&mut self, of: &InExpr, env: &Scope, row: &mut Row<'_>) -> Expressed {
        let (Some(lhs), Some(set)) = (of.lhs(), of.set()) else {
            return self.lost(of.syntax(), "in");
        };
        let written = of.op().map(|t| t.text().to_owned()).unwrap_or_default();
        let (left, lt) = self.term(&lhs, env, row);
        let values = self.set(&set, env, row);
        let negated = written.starts_with('!');
        let plain = written.trim_start_matches('!');
        let test = match plain {
            "has_any" | "has_all" => {
                let how = if plain == "has_all" {
                    Quantor::All
                } else {
                    Quantor::Any
                };
                self.on_text(plain, &written, (left, lt), values, how)
            }
            "in~" => self.on_text("=~", &written, (left, lt), values, Quantor::Any),
            // Kusto has these as functions only and refuses them as operators,
            // so what one would mean here is not known.
            "has_any_ipv4" | "has_any_ipv4_prefix" => None,
            _ => {
                let to = values
                    .iter()
                    .map(|(_, ty)| *ty)
                    .find(|ty| !ty.is_loose())
                    .map_or(lt, beside);
                let left = if lt.is_loose() || (lt == Type::Str && to != Type::Str) {
                    self.converted(left, lt, to)
                } else {
                    left
                };
                let values = values
                    .into_iter()
                    .map(|(value, ty)| {
                        if ty.is_loose() || ty.is_number() == lt.is_number() {
                            value
                        } else {
                            self.converted(value, ty, beside(lt))
                        }
                    })
                    .collect();
                let missing = if negated { Truth::True } else { Truth::False };
                let test = Predicate::test(left, Op::Eq(None), values, missing).written(&written);
                let test = if lt.is_loose() {
                    test.elements(Elements::Any)
                } else {
                    test
                };
                Some(if negated { test.negated() } else { test })
            }
        };
        test.map_or_else(|| self.lost(of.syntax(), &written), Expressed::Test)
    }

    /// The values of a list: those written, or a table's first column.
    fn set(&mut self, of: &ExpressionList, env: &Scope, row: &mut Row<'_>) -> Vec<(Term, Type)> {
        if let Some(table) = of.tabular_expression() {
            if let Some(value) = self.value_of(&table, env, row) {
                return vec![value];
            }
            let node = table.syntax();
            let table = self.tabular(&table, env);
            return vec![self.column_as_list(table, node)];
        }
        let mut all = Vec::new();
        for one in of.exprs() {
            if let Expr::NameRef(name) = bare(&one)
                && let Some(token) = name.name()
                && row.find(&name_of(&token)).is_none()
                && self.is_table(&name_of(&token), env)
            {
                let at = span(name.syntax());
                let table = self.table_named(&name_of(&token), at, env);
                all.push(self.column_as_list(table, name.syntax()));
            } else {
                all.push(self.term(&one, env, row));
            }
        }
        all
    }

    /// What the grammar reads as a table, as the value it is: a name of a `let`
    /// that is no table, or a call that gives none.
    pub(super) fn value_of(
        &mut self,
        of: &TabularExpression,
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Option<(Term, Type)> {
        if of.tabular_operators().next().is_some() {
            return None;
        }
        match of.tabular_source()?.tabular_primary()? {
            TabularPrimary::TableRef(name) => {
                let at = span(name.syntax());
                let name = name_of(&name.table()?);
                if row.find(&name).is_none()
                    && (env.find(&name).is_none() || self.is_table(&name, env))
                {
                    return None;
                }
                Some(match self.name(&name, at, env, row) {
                    Expressed::Value(term, ty) => (term, ty),
                    Expressed::Test(test) => (Term::bool(test), Type::Bool),
                })
            }
            TabularPrimary::FunctionCall(call) if !self.may_be_table(&call, env) => {
                Some(self.term(&Expr::from(call), env, row))
            }
            TabularPrimary::ScalarSource(of) => {
                let of = of.expr()?;
                if self.table_of(&of, env).is_some() {
                    return None;
                }
                Some(self.term(&of, env, row))
            }
            TabularPrimary::ParenTabular(of) => {
                let of = of.tabular_expression()?;
                self.value_of(&of, env, row)
            }
            _ => None,
        }
    }

    /// Every value of a table's first column, as one list.
    fn column_as_list(&mut self, table: Table, node: &SyntaxNode) -> (Term, Type) {
        let Some((name, ty)) = table.columns.first().cloned() else {
            // No plan reads the table, so the box says what is in it.
            let text = self.whole_text(node);
            let of = Term::boxed(Boxed::new("in", Why::Unsupported, text));
            return (of.at(self.s.place(span(node)), self.s.via()), Type::Dyn);
        };
        let of = Aggregate::new(&name, Agg::Set(Term::field(&name, None)));
        let of = if ty.is_loose() {
            of.with("elements", "each")
        } else {
            of
        };
        let plan = table.plan.group(Keys::None, vec![of], OnEmpty::Row);
        let plan_name = format!("set::{}", self.number());
        let plan = self.s.plan(&plan_name, plan, true);
        (Term::scalar(plan, &name), Type::Dyn)
    }

    /// A call: of a `let`, of something in the profile's rows, or a box.
    fn call(&mut self, of: &FunctionCall, env: &Scope, row: &mut Row<'_>) -> Expressed {
        let Some(token) = of.name() else {
            return self.lost(of.syntax(), "a call");
        };
        let name = name_of(&token);
        let at = span(of.syntax());
        if let Some(Bound::Function(..)) = env.find(&name) {
            let args: Vec<Argument> = of.arguments().collect();
            return self.function(&name, at, &args, env, row);
        }
        let args: Vec<Expr> = of
            .arguments()
            .filter_map(|a| match a {
                Argument::Expr(e) => Some(e),
                Argument::NamedArgument(n) => n.value(),
                _ => None,
            })
            .collect();
        if row.aggregates.is_some()
            && let Some(made) = self.aggregated(&name, of, &args, env, row)
        {
            return made;
        }
        if let Some(made) = self.special(&name, &args, env, row) {
            return made;
        }
        if let Some(made) = self.shaped(&name, &args, env, row) {
            return made;
        }
        let profile = self.s.profile;
        let row_of = profile
            .row("function", &format!("{name}::{}", args.len()))
            .or_else(|| profile.row("function", &name));
        let (takes, gives) =
            row_of.map_or((Vec::new(), None), |r| (r.takes.clone(), r.gives.clone()));
        let wanted = match row_of.map(|r| &r.lowers) {
            Some(Lowers::Term(template) | Lowers::Test(template)) => asks(template).tests,
            _ => Vec::new(),
        };
        let mut passed = Vec::with_capacity(args.len());
        let mut types = Vec::with_capacity(args.len());
        for (n, arg) in args.iter().enumerate() {
            if wanted.contains(&n) {
                let test = self.test(arg, env, row);
                passed.push((Term::constant(Constant::Missing), Some(test)));
                types.push(Type::Bool);
                continue;
            }
            let (term, ty) = self.term(arg, env, row);
            // Only a text is read as JSON: a `dynamic` value stays what it is,
            // a text in it too.
            if matches!(name.as_str(), "parse_json" | "todynamic" | "parsejson")
                && ty == Type::Dyn
                && args.len() == 1
            {
                return Expressed::Value(term, ty);
            }
            let to = takes.get(n).or_else(|| takes.last());
            let to = to.map_or(ty, |to| if to == "any" { ty } else { Type::named(to) });
            // A number that may be whole or not stays what it is.
            let to = if to == Type::Real && ty.is_number() {
                ty
            } else {
                to
            };
            passed.push((self.converted(term, ty, to), None));
            types.push(to);
        }
        let gives = match gives.as_deref() {
            Some("first") => types.first().copied().unwrap_or(Type::Dyn),
            Some("last") => types.last().copied().unwrap_or(Type::Dyn),
            Some("all") => types
                .iter()
                .skip(wanted.len())
                .copied()
                .reduce(Type::or)
                .unwrap_or(Type::Dyn),
            Some(name) => Type::named(name),
            None => Type::Unknown,
        };
        let is_test = matches!(row_of.map(|r| &r.lowers), Some(Lowers::Test(_)));
        let term = self.made("function", &name, passed);
        // A row that is a test gives a test back.
        if is_test && let Some(test) = under(term.draft(), "bool") {
            return Expressed::Test(Predicate::from_json(crate::form::copy(test)));
        }
        let boxed = under(term.draft(), "box").is_some();
        let term = if boxed && gives == Type::Str {
            Term::call("coalesce", vec![term, Term::text("")])
        } else {
            term
        };
        Expressed::Value(term, gives)
    }

    /// The functions whose lowering depends on their arguments.
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each thing the language writes here"
    )]
    fn special(
        &mut self,
        name: &str,
        args: &[Expr],
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        let convert = |to: Type| Some(to);
        let to = match name {
            "tostring" => convert(Type::Str),
            "toint" => convert(Type::Int),
            "tolong" => convert(Type::Long),
            "toreal" | "todouble" | "todecimal" => convert(Type::Real),
            "toguid" => convert(Type::Guid),
            "tobool" | "toboolean" => convert(Type::Bool),
            "todatetime" => convert(Type::Time),
            "totimespan" => convert(Type::Span),
            _ => None,
        };
        if let (Some(to), [arg]) = (to, args) {
            let (term, ty) = self.term(arg, env, row);
            // A whole number does not say whether it fits an `int`.
            let from = if ty == Type::Long && to == Type::Int {
                return Some(Expressed::Value(
                    self.made("conversion", "long::int", vec![(term, None)]),
                    to,
                ));
            } else {
                ty
            };
            // `toreal` reads `nan`, and `todecimal` gives null of it.
            if name == "todecimal" && (from == Type::Str || from.is_loose()) {
                let text = term.again();
                let real = self.converted(term, from, to);
                let made = self.made(
                    "conversion",
                    "text::decimal",
                    vec![(text, None), (real, None)],
                );
                return Some(Expressed::Value(made, to));
            }
            return Some(Expressed::Value(self.converted(term, from, to), to));
        }
        if let ("parse_json" | "todynamic" | "parsejson", [arg]) = (name, args)
            && let Expr::FunctionCall(text) = bare(arg)
            && text.name().is_some_and(|t| name_of(&t) == "tostring")
            && let Some(Argument::Expr(inner)) = text.arguments().next()
            && text.arguments().count() == 1
            && env.find("tostring").is_none()
        {
            // Written for a value that may be a text: the way through one changes
            // nothing else.
            let (term, ty) = self.term(&inner, env, row);
            if ty.is_loose() {
                let made = self.made("conversion", "dynamic::reparsed", vec![(term, None)]);
                return Some(Expressed::Value(made, Type::Dyn));
            }
        }
        match (name, args) {
            ("isempty" | "isnotempty" | "notempty", [arg]) => {
                let (term, ty) = self.term(arg, env, row);
                let row = match ty {
                    Type::Str | Type::Guid => "isempty::string",
                    Type::Dyn | Type::Unknown => "isempty::dynamic",
                    _ => "isempty::other",
                };
                let test = self.made("conversion", row, vec![(term, None)]);
                Some(self.negated_test(test, name != "isempty"))
            }
            ("isnull" | "isnotnull" | "notnull", [arg]) => {
                let (term, ty) = self.term(arg, env, row);
                let row = match ty {
                    // A string never is null, whatever it is.
                    Type::Str if is_plain_value(&term) => {
                        let test = self.made("conversion", "isnull::string", Vec::new());
                        return Some(self.negated_test(test, name != "isnull"));
                    }
                    Type::Str => {
                        let test = self.settled((term, ty), Vec::new(), name != "isnull");
                        return Some(Expressed::Test(test));
                    }
                    Type::Unknown => "isnull::unknown",
                    _ => "isnull::other",
                };
                let test = self.made("conversion", row, vec![(term, None)]);
                Some(self.negated_test(test, name != "isnull"))
            }
            ("now", []) => Some(Expressed::Value(Term::now(), Type::Time)),
            ("now", [offset]) => {
                let offset = self.typed(offset, Type::Span, env, row);
                Some(Expressed::Value(
                    Term::call("add", vec![Term::now(), offset]),
                    Type::Time,
                ))
            }
            ("ago", [offset]) => {
                let offset = self.typed(offset, Type::Span, env, row);
                Some(Expressed::Value(
                    Term::call("subtract", vec![Term::now(), offset]),
                    Type::Time,
                ))
            }
            ("ingestion_time", []) => Some(Expressed::Value(
                Term::field("$arrived", row.side),
                Type::Time,
            )),
            ("case", all) if all.len() >= 3 && all.len() % 2 == 1 => {
                let mut cases = Vec::new();
                let mut kinds = Vec::new();
                for pair in all.as_chunks::<2>().0 {
                    let when = self.test(&pair[0], env, row);
                    let (then, ty) = self.term(&pair[1], env, row);
                    cases.push((when, then));
                    kinds.push(ty);
                }
                let (last, ty) = self.term(all.last()?, env, row);
                kinds.push(ty);
                Some(self.chosen(cases, last, &kinds))
            }
            ("iff" | "iif", [test, then, other]) => {
                let when = self.test(test, env, row);
                let (then, a) = self.term(then, env, row);
                let (other, b) = self.term(other, env, row);
                Some(self.chosen(vec![(when, then)], other, &[a, b]))
            }
            ("coalesce", all) if !all.is_empty() => {
                let (terms, types): (Vec<Term>, Vec<Type>) =
                    all.iter().map(|a| self.term(a, env, row)).unzip();
                let ty = types.iter().copied().reduce(Type::or)?;
                let of = Term::call("coalesce", terms);
                // An empty text is skipped too, and is what is left if all are.
                Some(Expressed::Value(
                    if ty == Type::Str {
                        Term::call("coalesce", vec![of.with("empty", true), Term::text("")])
                    } else {
                        of
                    },
                    ty,
                ))
            }
            ("strcat", all) => {
                let parts = all
                    .iter()
                    .map(|a| self.typed(a, Type::Str, env, row))
                    .collect();
                Some(Expressed::Value(Term::call("concat", parts), Type::Str))
            }
            // With less than two texts to join, the delimiter would be left out.
            ("strcat_delim", [between, rest @ ..]) if rest.len() > 1 => {
                let between = self.typed(between, Type::Str, env, row);
                let mut parts = Vec::new();
                for (n, part) in rest.iter().enumerate() {
                    if n > 0 {
                        parts.push(between.again());
                    }
                    parts.push(self.typed(part, Type::Str, env, row));
                }
                Some(Expressed::Value(Term::call("concat", parts), Type::Str))
            }
            ("round", [value, digits]) => {
                // Read once: a call in a call would double with each level.
                let (value, ty) = self.term(value, env, row);
                let digits = self.term(digits, env, row).0;
                // The digits are a whole number that the query writes.
                if whole_of(&digits).is_none() {
                    return Some(self.not_lowered(name, vec![value, digits], Type::Real));
                }
                let value = if ty.is_number() {
                    value
                } else {
                    self.converted(value, ty, Type::Real)
                };
                let made = self.made("function", name, vec![(value, None), (digits, None)]);
                Some(Expressed::Value(made, Type::Real))
            }
            ("bin" | "floor", [value, width]) => {
                let (value, ty) = self.term(value, env, row);
                let (width, width_ty) = self.term(width, env, row);
                let (value, ty) = if ty == Type::Dyn {
                    (self.converted(value, ty, width_ty), width_ty)
                } else {
                    (value, ty)
                };
                // A text is no width: Kusto refuses it. It takes a time, which no term
                // holds as one.
                let no_width = width
                    .as_constant()
                    .is_some_and(|(of, _)| matches!(of.kind, Is::List(_) | Is::Null));
                if matches!(width_ty, Type::Str | Type::Bool | Type::Time) || no_width {
                    return Some(self.not_lowered(name, vec![value, width], ty));
                }
                let origin = first_bin(&width);
                if ty == Type::Unknown && width_ty == Type::Span {
                    let Some(origin) = origin else {
                        return Some(self.not_lowered(name, vec![value, width], ty));
                    };
                    let given = vec![(value, None), (width, None), (origin, None)];
                    let made = self.made("function", "bin::unknown", given);
                    return Some(Expressed::Value(made, ty));
                }
                // A module's week starts at the epoch, a Thursday, and Kusto's
                // counts from the year 1.
                if ty == Type::Time {
                    let Some(origin) = origin else {
                        return Some(self.not_lowered(name, vec![value, width], ty));
                    };
                    let given = vec![(value, None), (width, None), (origin, None)];
                    let made = self.made("function", "bin::datetime", given);
                    return Some(Expressed::Value(made, ty));
                }
                let given = vec![(value, None), (width, None)];
                Some(Expressed::Value(
                    self.made("function", "bin::other", given),
                    ty,
                ))
            }
            ("column_ifexists" | "columnifexists", [name, other]) => {
                let (name, _) = self.term(name, env, row);
                let name = text_of(&name)?.to_owned();
                match row.find(&name) {
                    Some(ty) => Some(Expressed::Value(Term::field(&name, row.side), ty)),
                    None if !row.open => {
                        let (other, ty) = self.term(other, env, row);
                        Some(Expressed::Value(other, ty))
                    }
                    None => {
                        let (other, ty) = self.term(other, env, row);
                        let why = self.s.profile.unknown("column-exists");
                        Some(Expressed::Value(
                            Term::open(&why, Term::field(&name, row.side), other),
                            ty,
                        ))
                    }
                }
            }
            ("not", [of]) => {
                let test = self.test(of, env, row);
                Some(Expressed::Test(Predicate::not(test)))
            }
            ("row_number" | "prev" | "next" | "row_cumsum", _) => {
                self.windowed(name, args, env, row)
            }
            _ => None,
        }
    }

    /// A box for a call whose arguments are read already.
    fn not_lowered(&self, name: &str, args: Vec<Term>, ty: Type) -> Expressed {
        let args = args.into_iter().map(BoxArgument::Of).collect();
        Expressed::Value(Term::boxed(Boxed::new(name, Why::Unsupported, args)), ty)
    }

    fn negated_test(&self, made: Term, negated: bool) -> Expressed {
        let test = under(made.draft(), "bool").map_or_else(
            || Predicate::truth(made.again()),
            |test| Predicate::from_json(crate::form::copy(test)),
        );
        Expressed::Test(if negated { Predicate::not(test) } else { test })
    }

    /// The first value whose test is true, all of one type.
    fn chosen(&mut self, cases: Vec<(Predicate, Term)>, other: Term, types: &[Type]) -> Expressed {
        // Beside a string, a dynamic value is its text.
        let (cases, other, ty) = if types.contains(&Type::Str) && types.contains(&Type::Dyn) {
            let mut types = types.iter();
            let mut text = |of: Term| match types.next() {
                Some(Type::Dyn) => self.converted(of, Type::Dyn, Type::Str),
                _ => of,
            };
            let cases = cases
                .into_iter()
                .map(|(when, then)| (when, text(then)))
                .collect();
            (cases, text(other), Type::Str)
        } else {
            let ty = types.iter().copied().reduce(Type::or).unwrap_or(Type::Dyn);
            (cases, other, ty)
        };
        Expressed::Value(Term::choose(cases, Some(other)), ty)
    }

    /// The functions that read the rows before and after.
    fn windowed(
        &mut self,
        name: &str,
        args: &[Expr],
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        row.windows.as_ref()?;
        let count = |n: Option<i64>| n.and_then(|n| u32::try_from(n).ok());
        let (agg, ty, otherwise) = match (name, args) {
            ("row_number", []) => (Agg::RowNumber, Type::Long, None),
            ("prev" | "next", [value, rest @ ..]) if rest.len() < 3 => {
                let (term, ty) = self.term(value, env, row);
                let offset = match rest.first() {
                    // A module's offset is 1 at least.
                    Some(n) => count(whole_of(&self.term(n, env, row).0)).filter(|n| *n > 0)?,
                    None => 1,
                };
                let otherwise = match rest.get(1) {
                    Some(other) => return self.beyond(name, (term, ty), offset, other, env, row),
                    None if ty == Type::Str => Some(Term::text("")),
                    None => None,
                };
                (
                    if name == "prev" {
                        Agg::Lag(term, offset)
                    } else {
                        Agg::Lead(term, offset)
                    },
                    ty,
                    otherwise,
                )
            }
            ("row_cumsum", [value]) => {
                let (term, ty) = self.term(value, env, row);
                (Agg::Sum(term), ty, None)
            }
            _ => return None,
        };
        let windows = row.windows.as_mut()?;
        let column = format!("window::{}", windows.len() + 1);
        let of = Aggregate::new(&column, agg);
        let of = if matches!(name, "prev" | "next") {
            of.with("skip_missing", false)
        } else {
            of
        };
        windows.push((column.clone(), of, name == "row_cumsum"));
        let value = Term::field(&column, None);
        Some(Expressed::Value(
            match otherwise {
                Some(other) => Term::call("coalesce", vec![value, other]),
                None => value,
            },
            ty,
        ))
    }

    /// `prev(x, n, y)`: y where there is no such row, which is not where the row
    /// has no x. Whether there is one is asked of the row's number.
    fn beyond(
        &mut self,
        name: &str,
        value: (Term, Type),
        offset: u32,
        other: &Expr,
        env: &Scope,
        row: &mut Row<'_>,
    ) -> Option<Expressed> {
        let (other, _) = self.term(other, env, row);
        let windows = row.windows.as_mut()?;
        let first = windows.len() + 1;
        let (column, there) = (format!("window::{first}"), format!("window::{}", first + 1));
        let same = |of: Term| {
            if name == "prev" {
                Agg::Lag(of, offset)
            } else {
                Agg::Lead(of, offset)
            }
        };
        let of = Aggregate::new(&column, same(value.0)).with("skip_missing", false);
        windows.push((column.clone(), of, false));
        let of = Aggregate::new(&there, same(Term::constant(Constant::Bool(true))))
            .with("skip_missing", false);
        windows.push((there.clone(), of, false));
        let found = Predicate::present(Term::field(&there, None));
        Some(Expressed::Value(
            Term::choose(vec![(found, Term::field(&column, None))], Some(other)),
            value.1,
        ))
    }

    /// A call of a function the query defines, as a value.
    fn function(
        &mut self,
        name: &str,
        at: ByteSpan,
        args: &[Argument],
        env: &Scope,
        row: &Row<'_>,
    ) -> Expressed {
        let Some((definition, scope)) = self.entered(name, args, None, env, row) else {
            return self.undefined(name, at);
        };
        self.expanded(name, at, |kql| match definition.body() {
            Some(LetValue::Expr(body)) => kql.expr(&body, &scope, &mut Row::nothing()),
            Some(LetValue::TabularExpression(body)) => {
                if let Some((term, ty)) = kql.value_of(&body, &scope, &mut Row::nothing()) {
                    return Expressed::Value(term, ty);
                }
                let table = kql.tabular(&body, &scope);
                let made = kql.scalar(table);
                made.unwrap_or_else(|| {
                    let of = kql.lost(body.syntax(), "toscalar");
                    of.at(kql.s.place(span(body.syntax())), kql.s.via())
                })
            }
            _ => Expressed::Value(
                Term::boxed(Boxed::new(name, Why::Unsupported, vec![])),
                Type::Unknown,
            ),
        })
    }

    /// A function's definition with its parameters bound to arguments, and its
    /// own `let`s after them.
    pub(super) fn entered(
        &mut self,
        name: &str,
        args: &[Argument],
        piped: Option<Table>,
        env: &Scope,
        row: &Row<'_>,
    ) -> Option<(opentide_kql::ast::FunctionDefinition, Scope)> {
        let Some(Bound::Function(definition, scope, place)) = env.find(name) else {
            return None;
        };
        let place = *place;
        let definition = definition.clone();
        let mut inner = scope.clone();
        let mut plain = args
            .iter()
            .filter(|a| !matches!(a, Argument::NamedArgument(_)));
        let mut piped = piped;
        let mut unread = Vec::new();
        for parameter in definition.parameters() {
            let parameter_name = name_of(&parameter.name()?);
            if let Some(table) = piped.take() {
                let argument = format!("argument::{}", self.number());
                let argument = self.s.plan(&argument, table.plan, false);
                let bound = Bound::Plan(argument, table.columns, table.open);
                inner = Env::with(&parameter_name, bound, &inner);
                continue;
            }
            let named = args.iter().find_map(|a| match a {
                Argument::NamedArgument(n)
                    if n.name().is_some_and(|t| name_of(&t) == parameter_name) =>
                {
                    n.value()
                }
                _ => None,
            });
            let given = match named {
                Some(value) => Some(value),
                None => match plain.next() {
                    Some(Argument::Expr(value)) => Some(value.clone()),
                    Some(_) => return None,
                    None => parameter.default(),
                },
            };
            let given = given?;
            if !reads(&definition, &parameter_name) {
                let because = "the function does not read this argument";
                unread.push((span(given.syntax()), because));
            }
            if let Some(default) = parameter.default() {
                let at = span(default.syntax());
                if at != span(given.syntax()) {
                    unread.push((at, "a call that gives this argument reads no default"));
                }
            }
            let ty = parameter.r#type();
            let bound = if ty.as_ref().is_some_and(|t| t.table_type().is_some()) {
                let table = self.table_of(&given, env)?;
                let argument = format!("argument::{}", self.number());
                let argument = self.s.plan(&argument, table.plan, false);
                Bound::Plan(argument, table.columns, table.open)
            } else {
                let mut from = Row {
                    columns: row.columns,
                    open: row.open,
                    side: row.side,
                    windows: None,
                    aggregates: None,
                    search: None,
                };
                let (term, got) = self.term(&given, env, &mut from);
                let to = ty
                    .and_then(|t| t.name())
                    .map_or(got, |t| Type::named(t.text()));
                Bound::Value(self.converted(term, got, to), to)
            };
            inner = Env::with(&parameter_name, bound, &inner);
        }
        let known = |name: &str| {
            (definition.parameters()).any(|p| p.name().is_some_and(|t| name_of(&t) == name))
        };
        let stray = args.iter().any(|a| match a {
            Argument::NamedArgument(n) => n.name().is_none_or(|t| !known(&name_of(&t))),
            _ => false,
        });
        if stray || plain.next().is_some() {
            // An argument that is no parameter's: the call does not fit.
            return None;
        }
        let depth = self.s.expansions() + 1;
        for of in definition.let_statements() {
            inner = self.bind(&of, &inner, depth);
        }
        // Used only now: a call whose arguments do not fit reads no body.
        self.uses(place);
        for (at, because) in unread {
            self.s.leave_out(at, because);
        }
        Some((definition, inner))
    }
}

/// Whether a function names a parameter after its list of them. A call by its
/// name is of a function, and a parameter is none.
fn reads(of: &opentide_kql::ast::FunctionDefinition, parameter: &str) -> bool {
    let mut all = of
        .syntax()
        .descendants_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|token| !token.text().trim().is_empty())
        .peekable();
    let mut times = 0;
    while let Some(token) = all.next() {
        let called = (all.peek()).is_some_and(|t| t.kind() == opentide_kql::SyntaxKind::L_PAREN);
        times += usize::from(!called && name_of(&token) == parameter);
    }
    // The list itself has the name once.
    times > 1
}

/// The start of one bin of a width that Kusto counts from the year 1, the one
/// nearest before the epoch.
fn first_bin(width: &Term) -> Option<Term> {
    /// From the start of the year 1 to the epoch.
    const DAYS: i64 = 719_162;
    let (value, Some("duration")) = width.as_constant()? else {
        return None;
    };
    let width = literal::timespan_of(as_text(value)?)?;
    let past = (i128::from(DAYS) * 86_400_000_000_000).checked_rem(i128::from(width))?;
    let at = i64::try_from(-past).ok()?;
    Some(Term::constant(Constant::Time(at)))
}

/// What a dynamic value is converted to beside a value of a type.
const fn beside(ty: Type) -> Type {
    match ty {
        Type::Int => Type::Long,
        Type::Guid => Type::Str,
        other => other,
    }
}

/// A custom table's column says its type in its name.
pub(super) fn custom(name: &str) -> Type {
    match name.rsplit_once('_').map(|(_, suffix)| suffix) {
        Some("s") => Type::Str,
        Some("d") => Type::Real,
        Some("b") => Type::Bool,
        Some("t") => Type::Time,
        Some("g") => Type::Guid,
        _ if name == "TimeGenerated" => Type::Time,
        _ => Type::Unknown,
    }
}

/// Whether Unicode's simple folding joins a letter with just those that Kusto's
/// lower case joins it with.
fn folds_simply(c: char) -> bool {
    if c.is_ascii() {
        return !matches!(c, 'k' | 'K' | 's' | 'S');
    }
    let mut lower = c.to_lowercase();
    let (Some(low), None) = (lower.next(), lower.next()) else {
        return false;
    };
    let mut upper = low.to_uppercase();
    let (Some(up), None) = (upper.next(), upper.next()) else {
        return false;
    };
    // The letters that share their capital with another small one.
    !matches!(
        low,
        'σ' | 'ς' | 'μ' | 'å' | 'ω' | 'β' | 'ε' | 'θ' | 'ι' | 'κ' | 'π' | 'ρ' | 'φ' | 'ṡ'
    ) && (up == c || low == c)
}

/// One group of a pattern's first match, `""` without one.
pub(super) fn captured(pattern: &str, group: &Json, text: Term) -> Term {
    let (case, pattern) = match pattern.strip_prefix("(?i)") {
        Some(rest) => (Case::Simple, rest),
        None => (Case::Exact, pattern),
    };
    captured_by(pattern, case, group, text)
}

/// The same, its letter case given.
pub(super) fn captured_by(pattern: &str, case: Case, group: &Json, text: Term) -> Term {
    let of = Term::call("capture", vec![text])
        .with("pattern", pattern)
        .with("dialect", Regexes::Re2)
        .with("case", case)
        .with("group", crate::form::copy(group));
    Term::call("coalesce", vec![of, Term::text("")])
}

/// A plan of one row without columns: what a `print` has below it.
pub(super) fn one_row() -> Plan {
    Plan::values(
        vec!["$one".to_owned()],
        vec![vec![Term::constant(Constant::Int(1))]],
    )
}
