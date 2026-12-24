//! A filter as a predicate: its connectives, which keep the query's shape, and
//! its terms.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_core::ByteSpan;
use opentide_exabeam::SyntaxToken;
use opentide_exabeam::ast::{self, Expr};
use opentide_exabeam::check::{parse_ip, unescape};
use opentide_parse::ast::AstNode;

use crate::form::{Argument, Boxed, Constant, Op, Plan, Predicate, Term, Value, Why, list, text};
use crate::seal::Connective;
use crate::words::{As, Case, Depends, Repeats, Truth};

use super::value::{Column, Holds, How, Leaf, Scalar, number};
use super::{Lowering, span};

/// How deep connectives may nest in a predicate, a `not` counting two, before
/// the rest is a box. The module's checker recurses once a level, and in a
/// debug build about twenty levels fill a stack of 1 MB.
const DEEPEST_FILTER: usize = 12;

/// One end of a range.
enum End {
    /// `*`: no end on this side.
    Open,
    /// A value, and what both sides are compared as.
    At(As, Term),
}

/// What a call is given. The tree's list begins with the function's name.
fn arguments(call: &ast::Call) -> Vec<SyntaxToken> {
    call.arguments()
        .into_iter()
        .skip(1)
        .filter(|token| token.text() != ",")
        .collect()
}

/// What a group stands for.
pub(super) fn ungroup(mut expr: Expr) -> Expr {
    while let Expr::Group(group) = &expr {
        match group.expr() {
            Some(inner) => expr = inner,
            None => break,
        }
    }
    expr
}

/// Which connective an expression is, where it is a chain.
fn chain(expr: &Expr) -> Option<Connective> {
    match expr {
        Expr::AndExpression(_) => Some(Connective::All),
        Expr::OrExpression(_) => Some(Connective::Any),
        _ => None,
    }
}

/// A part of a chain, and whether no page says how it is joined to the one
/// before it.
pub(super) struct Operand {
    pub expr: Expr,
    pub unsaid: bool,
}

/// The parts of a chain: those of a chain of the same kind inside it are its
/// own, whatever the parentheses.
pub(super) fn operands(expr: &Expr, of: Connective) -> Vec<Operand> {
    let mut out = Vec::new();
    gather(expr, of, false, &mut out);
    out
}

fn gather(expr: &Expr, of: Connective, unsaid: bool, out: &mut Vec<Operand>) {
    let mut unsaid = unsaid;
    let mut said = false;
    let mut before_free = false;
    let mut first = true;
    for part in expr.syntax().children_with_tokens() {
        if let Some(token) = part.as_token() {
            said |= token.text().eq_ignore_ascii_case("and");
            continue;
        }
        let Some(written) = part.into_node().and_then(Expr::cast) else {
            continue;
        };
        let free = matches!(written, Expr::FreeText(_));
        if !first {
            unsaid = of == Connective::All && !said && !(free && before_free);
        }
        first = false;
        said = false;
        before_free = free;
        let part = ungroup(written);
        if chain(&part) == Some(of) {
            gather(&part, of, unsaid, out);
        } else {
            out.push(Operand { expr: part, unsaid });
        }
    }
}

impl Lowering<'_> {
    /// A filter as a predicate, with its place.
    pub(super) fn predicate(&mut self, expr: Expr, depth: usize) -> Predicate {
        let expr = ungroup(expr);
        let at = span(expr.syntax());
        let nests = chain(&expr).is_some() || matches!(expr, Expr::NotExpression(_));
        if nests && depth >= DEEPEST_FILTER {
            let written = self.text(at);
            let made = self.unread(
                "nested filter",
                Why::Unsupported,
                vec![Argument::Of(Term::text(written))],
                at,
            );
            return self.placed(made, at);
        }
        let made = match &expr {
            Expr::AndExpression(_) => self.all(&expr, at, depth),
            Expr::OrExpression(_) => {
                let parts = operands(&expr, Connective::Any)
                    .into_iter()
                    .map(|part| self.predicate(part.expr, depth + 1))
                    .collect();
                Predicate::some_of(parts)
            }
            Expr::NotExpression(not) => {
                match not
                    .term()
                    .and_then(|term| Expr::cast(term.syntax().clone()))
                {
                    Some(term) => {
                        let term = self.predicate(term, depth + 2);
                        Predicate::not(Predicate::settle(term))
                    }
                    None => self.unread_term("NOT", Why::Unsupported, at),
                }
            }
            Expr::FieldTerm(term) => self.field_term(term, at),
            Expr::ContextTerm(term) => self.context_term(term, at),
            Expr::Call(call) => self.call_term(call, at),
            Expr::FreeText(free) => match free.text() {
                Some(token) => self.free_text(token.text(), at),
                None => self.unread_term("free text", Why::Unsupported, at),
            },
            Expr::Group(_) => self.unread_term("group", Why::Unsupported, at),
        };
        self.placed(made, at)
    }

    /// `AND`, written or not. Where two terms stand side by side and no page
    /// says what that is, it may also be `OR`.
    fn all(&mut self, expr: &Expr, at: ByteSpan, depth: usize) -> Predicate {
        let parts = operands(expr, Connective::All);
        let unsaid: Vec<bool> = parts.iter().map(|part| part.unsaid).collect();
        let before = self.adjacent;
        let made: Vec<Predicate> = parts
            .into_iter()
            .map(|part| self.predicate(part.expr, depth + 1))
            .collect();
        if !unsaid.contains(&true) {
            return Predicate::all(made);
        }
        // Each reading writes every part, so an open reading inside another
        // would double with each level.
        if self.adjacent != before {
            let written = self.text(at);
            return self.unread(
                "adjacent terms",
                Why::Unsupported,
                vec![Argument::Of(Term::text(written))],
                at,
            );
        }
        self.adjacent += 1;
        let mut groups: Vec<Vec<Predicate>> = Vec::new();
        for (part, unsaid) in made.iter().zip(&unsaid) {
            match groups.last_mut() {
                Some(group) if !unsaid => group.push(part.again()),
                _ => groups.push(vec![part.again()]),
            }
        }
        let either = groups
            .into_iter()
            .map(|mut group| {
                if group.len() == 1 {
                    group.remove(0)
                } else {
                    self.placed(Predicate::all(group), at)
                }
            })
            .collect();
        let either = self.placed(Predicate::some_of(either), at);
        let both = self.placed(Predicate::all(made), at);
        Predicate::open(&self.profile.unknown("adjacent"), both, either)
    }

    fn field_term(&mut self, term: &ast::FieldTerm, at: ByteSpan) -> Predicate {
        let Some(name) = term.field_name().and_then(|n| n.word_token()) else {
            return self.unread_term("field", Why::Unsupported, at);
        };
        let column = self.column(name.text());
        let operator = term
            .comparison()
            .or_else(|| term.operator())
            .map(|t| t.text().to_owned())
            .unwrap_or_default();
        let scalar = term.scalar().map(|t| Scalar::read(t.text()));
        match (operator.as_str(), scalar, term.value()) {
            ("!=", ..) => self.unread_term("!=", Why::Unresolved, at),
            (">" | ">=" | "<" | "<=", Some(value), _) => {
                self.comparison(&column, &operator, &value, at)
            }
            (":" | "=" | "==", Some(value), None) => {
                let leaf = self.scalar(&column, &operator, &value, at);
                self.leaf(&column, leaf)
            }
            (":" | "=" | "==", None, Some(ast::Value::List(items))) => {
                self.list(&column, &operator, &items, at)
            }
            (":" | "=" | "==", None, Some(ast::Value::Range(range))) => {
                self.range(&column, &range, at)
            }
            (":" | "=" | "==", None, Some(ast::Value::Call(call))) => {
                self.field_call(&column, &call, at)
            }
            _ => self.unread_term("field", Why::Unsupported, at),
        }
    }

    fn scalar(&mut self, column: &Column, operator: &str, value: &Scalar, at: ByteSpan) -> Leaf {
        if operator == "==" {
            self.exactly(column, value, at)
        } else {
            self.loosely(column, value, at)
        }
    }

    fn comparison(
        &mut self,
        column: &Column,
        operator: &str,
        value: &Scalar,
        at: ByteSpan,
    ) -> Predicate {
        let op = match operator {
            ">" => Op::Gt,
            ">=" => Op::Ge,
            "<" => Op::Lt,
            _ => Op::Le,
        };
        // The guide writes a bound of a time as milliseconds, and as a date in
        // a range only.
        if column.holds == Holds::Time && value.param().is_none() {
            return match Self::bound(column, value) {
                Some(End::At(As::Time, bound)) => {
                    let test = Predicate::test(column.term(), op, vec![bound], Truth::False);
                    self.tested(column, test.converted(As::Time))
                }
                _ => self.unread_term(operator, Why::Unsupported, at),
            };
        }
        let bound = match value.param() {
            Some(name) => self
                .each
                .as_deref()
                .is_some_and(|each| each.eq_ignore_ascii_case(name))
                .then(|| Term::param("v")),
            None => number(&value.literal()).map(Term::constant),
        };
        match bound {
            Some(bound) if column.holds != Holds::Time => {
                let test = Predicate::test(column.term(), op, vec![bound], Truth::False);
                self.tested(column, test.converted(As::Number))
            }
            _ => self.unread_term(operator, Why::Unsupported, at),
        }
    }

    /// `field:(a, b)`: any of its values.
    fn list(
        &mut self,
        column: &Column,
        operator: &str,
        items: &ast::List,
        at: ByteSpan,
    ) -> Predicate {
        let mut leaves: Vec<Leaf> = items
            .items()
            .iter()
            .filter(|item| item.text() != ",")
            .map(|item| {
                let value = Scalar::read(item.text());
                self.scalar(column, operator, &value, at)
            })
            .collect();
        if leaves.len() == 1
            && let Some(one) = leaves.pop()
        {
            return self.leaf(column, one);
        }
        let same = match leaves.first() {
            Some(Leaf::Test(how, _)) => {
                let how = *how;
                leaves
                    .iter()
                    .all(|leaf| matches!(leaf, Leaf::Test(other, _) if *other == how))
                    .then_some(how)
            }
            _ => None,
        };
        if let Some(how) = same {
            let values = leaves
                .into_iter()
                .filter_map(|leaf| match leaf {
                    Leaf::Test(_, value) => Some(value),
                    Leaf::Other(_) => None,
                })
                .collect();
            return self.test(column, how, values);
        }
        // Values tested alike share one test; the others stand beside it.
        let mut grouped: Vec<(How, Vec<Term>)> = Vec::new();
        let mut others = Vec::new();
        for leaf in leaves {
            match leaf {
                Leaf::Test(how, value) => match grouped.iter_mut().find(|(h, _)| *h == how) {
                    Some((_, values)) => values.push(value),
                    None => grouped.push((how, vec![value])),
                },
                Leaf::Other(predicate) => others.push(self.placed(predicate, at)),
            }
        }
        let mut any: Vec<Predicate> = Vec::new();
        for (how, values) in grouped {
            let test = self.test(column, how, values);
            any.push(self.placed(test, at));
        }
        any.extend(others);
        if any.len() == 1 {
            return any.remove(0);
        }
        Predicate::some_of(any)
    }

    fn range(&mut self, column: &Column, range: &ast::Range, at: ByteSpan) -> Predicate {
        let open = range.open().is_some_and(|t| t.text() == "{");
        let close = range.close().is_some_and(|t| t.text() == "}");
        let bounds: Vec<Scalar> = range
            .bounds()
            .iter()
            .filter(|t| !t.text().eq_ignore_ascii_case("to"))
            .map(|t| Scalar::read(t.text()))
            .collect();
        match bounds.as_slice() {
            [block] if !open && !close => {
                let written = block.literal();
                let v4 = written
                    .split_once('/')
                    .and_then(|(address, _)| parse_ip(address))
                    .is_some_and(|address| address.is_ipv4());
                if !v4 {
                    return self.unread_term("CIDR", Why::Unsupported, at);
                }
                let test = Predicate::test(
                    column.term(),
                    Op::Cidr,
                    vec![Term::text(&written)],
                    Truth::False,
                );
                self.tested(column, test.converted(As::Ip))
            }
            [low, high] if open == close => {
                let low = Self::bound(column, low);
                let high = Self::bound(column, high);
                let (Some(low), Some(high)) = (low, high) else {
                    return self.unread_term("range", Why::Unsupported, at);
                };
                match (&low, &high) {
                    (End::Open, End::Open) => {
                        return self.unread_term("range", Why::Unsupported, at);
                    }
                    (End::At(low, _), End::At(high, _))
                        if std::mem::discriminant(low) != std::mem::discriminant(high) =>
                    {
                        return self.unread_term("range", Why::Unsupported, at);
                    }
                    _ => {}
                }
                let inside = self.between(column, &low, &high, false, at);
                if !open {
                    return inside;
                }
                // The text of the guide has braces leave the ends out, and its
                // table has them keep them.
                let without = self.between(column, &low, &high, true, at);
                let (without, inside) = (self.placed(without, at), self.placed(inside, at));
                Predicate::open(&self.profile.unknown("braces"), without, inside)
            }
            _ => self.unread_term("range", Why::Unsupported, at),
        }
    }

    /// Between two ends, of which one at least is a value.
    fn between(
        &self,
        column: &Column,
        low: &End,
        high: &End,
        without_ends: bool,
        at: ByteSpan,
    ) -> Predicate {
        let mut tests = Vec::new();
        for (end, above) in [(low, true), (high, false)] {
            let End::At(kind, value) = end else {
                continue;
            };
            let op = match (above, without_ends) {
                (true, true) => Op::Gt,
                (true, false) => Op::Ge,
                (false, true) => Op::Lt,
                (false, false) => Op::Le,
            };
            let test = Predicate::test(column.term(), op, vec![value.again()], Truth::False);
            tests.push(self.tested(column, test.converted(*kind)));
        }
        if tests.len() == 1 {
            return tests.remove(0);
        }
        Predicate::all(
            tests
                .into_iter()
                .map(|test| self.placed(test, at))
                .collect(),
        )
    }

    /// One end of a range, `None` for what is not read.
    fn bound(column: &Column, written: &Scalar) -> Option<End> {
        let value = written.literal();
        if value == "*" {
            return Some(End::Open);
        }
        let time = column.holds == Holds::Time;
        if let Some(of) = number(&value) {
            return match of {
                // Milliseconds since 1970.
                Constant::Int(at) if time && value.len() >= 10 => at
                    .checked_mul(1_000_000)
                    .map(|at| End::At(As::Time, Term::constant(Constant::Time(at)))),
                _ if time => None,
                of => Some(End::At(As::Number, Term::constant(of))),
            };
        }
        if parse_ip(&value).is_some_and(|address| address.is_ipv4()) {
            return Some(End::At(As::Ip, Term::constant(Constant::Ip(value))));
        }
        zoned(&value).map(|at| End::At(As::Time, Term::text(&at)))
    }

    /// `field:RGX("…")` and the other three.
    fn field_call(&mut self, column: &Column, call: &ast::Call, at: ByteSpan) -> Predicate {
        let name = call.word_token().map(|t| t.text().to_ascii_uppercase());
        let arguments = arguments(call);
        let (Some(name), [argument]) = (name, arguments.as_slice()) else {
            return self.unread_term("function", Why::Unresolved, at);
        };
        let pattern = Scalar::read(argument.text()).body;
        match name.as_str() {
            "RGX" => self.regex(column, &pattern, Some(Case::Exact), at),
            "RGXI" => self.regex(column, &pattern, Some(Case::Simple), at),
            "WLD" => self.wld(column, &pattern, Case::Exact, at),
            "WLDI" => self.wld(column, &pattern, Case::Simple, at),
            _ => self.unread_term(&name, Why::Unresolved, at),
        }
    }

    /// A function that stands alone.
    fn call_term(&mut self, call: &ast::Call, at: ByteSpan) -> Predicate {
        let name = call
            .word_token()
            .map(|t| t.text().to_ascii_uppercase())
            .unwrap_or_default();
        let arguments = arguments(call);
        match (name.as_str(), arguments.as_slice()) {
            ("RGX" | "RGXI" | "WLD" | "WLDI", [argument]) => {
                // "Searches for records that have a raw log that matches": the
                // fields of an event need not have the raw log.
                let pattern = Scalar::read(argument.text()).body;
                self.unread(
                    &name,
                    Why::Unsupported,
                    vec![Argument::Row, Argument::Of(Term::text(&pattern))],
                    at,
                )
            }
            _ => {
                let written = self.text(at);
                self.unread(
                    &name,
                    Why::Unresolved,
                    vec![Argument::Row, Argument::Of(Term::text(written))],
                    at,
                )
            }
        }
    }

    /// `field IN "Table"."Column"`: whether the table has a row whose column is
    /// the value.
    fn context_term(&mut self, term: &ast::ContextTerm, at: ByteSpan) -> Predicate {
        let name = term.field_name().and_then(|n| n.word_token());
        let mut names = term
            .context_tables()
            .filter_map(|table| table.string_token())
            .map(|token| unescape(&Scalar::read(token.text()).body));
        let (Some(name), Some(table)) = (name, names.next()) else {
            return self.unread_term("IN", Why::Unsupported, at);
        };
        let key = names.next();
        if names.next().is_some() || table.is_empty() || key.as_deref() == Some("") {
            return self.unread_term("IN", Why::Unsupported, at);
        }
        let column = self.column(name.text());
        self.table(&table, key.as_deref(), at);
        // Without a column it is the key column of the table, which whoever
        // made the table chose and named.
        let looked = match &key {
            Some(key) => Term::field(key, None),
            None => {
                let mut of = Boxed::new("key column", Why::Unresolved, vec![Argument::Row]);
                of.reads = Some(Depends::Args);
                of.same_answer = Some(Repeats::Always);
                Term::boxed(of)
            }
        };
        let looked = looked.at(self.session.place(at), self.session.via());
        let same = Predicate::test(
            looked,
            Op::Eq(Some(Case::Simple.into())),
            vec![Term::param("v")],
            Truth::False,
        );
        let rows = Plan::reference(&table, key.into_iter().collect());
        let rows = self.placed_plan(rows, at);
        let rows = rows.filter(self.placed(same, at));
        let rows = self.placed_plan(rows, at);
        let found = self.counted(rows, at).with(
            "params",
            list(vec![list(vec![text("v"), column.term().json()])]),
        );
        let found = found.at(self.session.place(at), self.session.via());
        Predicate::test(
            found,
            Op::Gt,
            vec![Term::constant(Constant::Int(0))],
            Truth::False,
        )
    }

    /// How many rows a plan has, as a value.
    pub(super) fn counted(&mut self, rows: Plan, at: ByteSpan) -> Term {
        let count = crate::form::Aggregate::new("n", crate::form::Agg::Rows)
            .at(self.session.place(at), self.session.via());
        let rows = rows.group(
            crate::form::Keys::None,
            vec![count],
            crate::words::OnEmpty::Row,
        );
        let rows = self.placed_plan(rows, at);
        Term::scalar(rows, "n")
    }
}

/// A time of RFC 3339 with its zone, or in UTC where it is written without one.
fn zoned(written: &str) -> Option<String> {
    let shape = |text: &str, pattern: &str| {
        text.len() == pattern.len()
            && text.bytes().zip(pattern.bytes()).all(|(c, p)| {
                if p == b'0' {
                    c.is_ascii_digit()
                } else {
                    c.eq_ignore_ascii_case(&p)
                }
            })
    };
    if !shape(written.get(..19)?, "0000-00-00T00:00:00") {
        return None;
    }
    let mut rest = written.get(19..)?;
    if let Some(fraction) = rest.strip_prefix('.') {
        let after = fraction.trim_start_matches(|c: char| c.is_ascii_digit());
        if after.len() == fraction.len() {
            return None;
        }
        rest = after;
    }
    let zone = rest.eq_ignore_ascii_case("z")
        || rest
            .strip_prefix(['+', '-'])
            .is_some_and(|z| shape(z, "00:00"));
    if zone {
        Some(written.to_owned())
    } else if rest.is_empty() {
        Some(format!("{written}Z"))
    } else {
        None
    }
}
