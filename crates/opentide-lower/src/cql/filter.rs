//! Filters: field filters, free text, regular expressions and the connectives.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use opentide_core::ByteSpan;
use opentide_cql::SyntaxKind;
use opentide_cql::ast;
use opentide_parse::ast::AstNode;

use crate::form::{Argument, Boxed, Choice, Constant, From, Op, Predicate, Term, Why};
use crate::words::{As, Case, Dialect, Span, Truth, Wildcards};

use super::text::{self, Pattern};
use super::{Columns, DEPTH, Event, Flow, KEPT, Lowerer};

/// The column that holds the event as it was sent.
pub(super) const RAW: &str = "@rawstring";

/// A filter as a predicate, with the columns its named groups add.
pub(super) struct Cond {
    pub test: Predicate,
    pub extracts: Vec<(String, Term)>,
}

impl Cond {
    pub(super) fn of(test: Predicate) -> Self {
        Self {
            test,
            extracts: Vec::new(),
        }
    }
}

/// A test of texts. A field of LogScale holds a text, also where the event was
/// sent with a number, so a value of another type is read as its text.
pub(super) fn text_test(of: Term, op: Op, values: Vec<Term>, missing: Truth) -> Predicate {
    Predicate::test(of, op, values, missing).converted(As::Str)
}

/// A filter without the parentheses around it.
pub(super) fn unparen(mut filter: ast::Filter) -> ast::Filter {
    while let ast::Filter::ParenthesizedFilter(around) = &filter {
        let Some(inner) = around.filter() else { break };
        filter = inner;
    }
    filter
}

/// The parts of a chain of one connective, whatever its parentheses.
pub(super) fn flatten(chain: &ast::Filter) -> Vec<ast::Filter> {
    let same = chain.syntax().kind();
    let mut out = Vec::new();
    let mut todo = vec![chain.clone()];
    while let Some(next) = todo.pop() {
        let next = unparen(next);
        let children: Option<Vec<ast::Filter>> = match &next {
            ast::Filter::AndFilter(and) if same == SyntaxKind::AND_FILTER => {
                Some(and.filters().collect())
            }
            ast::Filter::OrFilter(or) if same == SyntaxKind::OR_FILTER => {
                Some(or.filters().collect())
            }
            _ => None,
        };
        match children {
            Some(children) => todo.extend(children.into_iter().rev()),
            None => out.push(next),
        }
    }
    out
}

/// A regular expression as the module writes it.
pub(super) struct Regexp {
    /// With its named groups as plain ones.
    pub pattern: String,
    pub insensitive: bool,
    pub flags: &'static str,
    /// The named groups, by their numbers.
    pub groups: Vec<(String, u32)>,
}

/// Reads a pattern and its flags; `None` for one that refers back to a named
/// group, which plain groups cannot say.
pub(super) fn regexp(source: &str, flags: &str) -> Option<Regexp> {
    let (source, inline) = match source.strip_prefix("(?i)") {
        Some(rest) => (rest, true),
        None => (source, false),
    };
    let (pattern, groups) = named_groups(source)?;
    Some(Regexp {
        pattern,
        insensitive: inline || flags.contains('i'),
        flags: match (flags.contains('m'), flags.contains('d')) {
            (true, true) => "ms",
            (true, false) => "m",
            (false, true) => "s",
            (false, false) => "",
        },
        groups,
    })
}

/// The pattern with `(?<name>` written `(`, and the number of each name.
fn named_groups(source: &str) -> Option<(String, Vec<(String, u32)>)> {
    let mut out = String::with_capacity(source.len());
    let mut groups = Vec::new();
    let mut count = 0_u32;
    let mut classes = 0_usize;
    let mut rest = source;
    while let Some(c) = rest.chars().next() {
        rest = rest.get(c.len_utf8()..).unwrap_or_default();
        out.push(c);
        match c {
            '\\' => {
                let Some(next) = rest.chars().next() else {
                    break;
                };
                if next == 'k' && classes == 0 {
                    return None;
                }
                out.push(next);
                rest = rest.get(next.len_utf8()..).unwrap_or_default();
            }
            '[' => classes += 1,
            ']' => classes = classes.saturating_sub(1),
            '(' if classes == 0 => {
                let named = rest
                    .strip_prefix("?P<")
                    .or_else(|| rest.strip_prefix("?<"))
                    .filter(|r| !r.starts_with(['=', '!']));
                if let Some((name, after)) = named.and_then(|r| r.split_once('>')) {
                    count = count.saturating_add(1);
                    groups.push((name.to_owned(), count));
                    rest = after;
                } else if !rest.starts_with('?') {
                    count = count.saturating_add(1);
                }
            }
            _ => {}
        }
    }
    Some((out, groups))
}

/// The pattern and flags of a regex literal.
pub(super) fn literal_regexp(query: &str, of: &ast::Regex) -> Option<Regexp> {
    let pattern = of.pattern().map_or("", |p| {
        query
            .get(usize::from(p.syntax().text_range().start())..)
            .and_then(|r| r.get(..usize::from(p.syntax().text_range().len())))
            .unwrap_or_default()
    });
    let flags = of.flags().map_or("", |f| text::text(query, f.syntax()));
    regexp(pattern, flags)
}

/// A number as a constant, or the text where it is none.
pub(super) fn number(of: &str) -> Term {
    if let Ok(whole) = of.parse::<i64>() {
        return Term::constant(Constant::Int(whole));
    }
    match of.parse::<f64>() {
        Ok(real) if text::is_number(of) && real.is_finite() => Term::constant(Constant::Real(real)),
        _ => Term::text(of),
    }
}

/// The default of `?{name=default}`.
pub(super) fn parameter_default(query: &str, of: &ast::QueryParameter) -> Option<String> {
    let value = of.default()?.value()?;
    Some(text::unquote(text::text(query, value.syntax())))
}

impl Lowerer<'_> {
    /// A stage that is a filter.
    pub(super) fn filter_step(&mut self, filter: &ast::Filter, flow: &mut Flow) {
        let at = text::span(unparen(filter.clone()).syntax());
        let cond = self.condition(filter, &flow.cols);
        self.node(flow, at, |plan| plan.filter(cond.test));
        self.extract(flow, cond.extracts, at);
    }

    /// The columns of named groups, added to each row.
    pub(super) fn extract(&mut self, flow: &mut Flow, extracts: Vec<(String, Term)>, at: ByteSpan) {
        if extracts.is_empty() {
            return;
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        for (name, term) in extracts {
            match set.iter_mut().find(|(n, _)| *n == name) {
                Some((_, first)) => {
                    *first = self.at(Term::call("coalesce", vec![first.again(), term]), at);
                }
                None => set.push((name, term)),
            }
        }
        for (name, term) in &mut set {
            let old = self.at(Term::field(name, None), at);
            *term = self.at(Term::call("coalesce", vec![term.again(), old]), at);
            flow.cols.set(name, false);
        }
        self.node(flow, at, |plan| plan.map(set));
    }

    /// A predicate of which only the text is known.
    pub(super) fn boxed_test(&self, at: ByteSpan, name: &str, why: Why) -> Predicate {
        let text = self.query.get(at.start..at.end).unwrap_or_default();
        let of = Boxed::new(name, why, vec![Argument::Of(Term::text(text))]);
        let term = self.at(Term::boxed(of), at);
        self.at(Predicate::truth(term), at)
    }

    /// A filter as a predicate.
    pub(super) fn condition(&mut self, filter: &ast::Filter, cols: &Columns) -> Cond {
        let filter = unparen(filter.clone());
        let at = text::span(filter.syntax());
        if self.depth >= DEPTH {
            return Cond::of(self.boxed_test(at, "filter", Why::Unsupported));
        }
        self.depth += 1;
        let cond = match &filter {
            ast::Filter::AndFilter(_) | ast::Filter::OrFilter(_) => {
                let mut tests = Vec::new();
                let mut extracts = Vec::new();
                for part in flatten(&filter) {
                    let cond = self.condition(&part, cols);
                    tests.push(cond.test);
                    extracts.extend(cond.extracts);
                }
                let test = if filter.syntax().kind() == SyntaxKind::AND_FILTER {
                    Predicate::all(tests)
                } else {
                    Predicate::some_of(tests)
                };
                Cond { test, extracts }
            }
            ast::Filter::NotFilter(not) => match not.operand() {
                // A test that is negated adds no column.
                Some(operand) => {
                    let bare = unparen(operand.clone());
                    let of = text::span(bare.syntax());
                    // It is two nodes, so it counts for two.
                    self.depth += 1;
                    let inner = self.condition(&operand, cols).test;
                    self.depth -= 1;
                    // A `not` under a `not` has two values already, and one
                    // node less keeps a long chain of them shallow.
                    let inner = if matches!(bare, ast::Filter::NotFilter(_)) {
                        inner
                    } else {
                        self.at(Predicate::settle(inner), of)
                    };
                    Cond::of(Predicate::not(inner))
                }
                None => Cond::of(self.boxed_test(at, "not", Why::Unsupported)),
            },
            ast::Filter::ParenthesizedFilter(_) => {
                Cond::of(self.boxed_test(at, "filter", Why::Unsupported))
            }
            ast::Filter::FieldFilter(field) => self.field_filter(field, cols, at),
            ast::Filter::FreeText(free) => self.free_text(free, cols, at),
            ast::Filter::Boolean(of) => {
                Cond::of(Predicate::literal(if of.true_token().is_some() {
                    Truth::True
                } else {
                    Truth::False
                }))
            }
        };
        self.depth -= 1;
        Cond {
            test: self.at(cond.test, at),
            extracts: cond.extracts,
        }
    }

    /// Whether ignoring case folds A to Z or all of Unicode.
    pub(super) fn case(&self, insensitive: bool, unknown: &str) -> Choice<Case> {
        if insensitive {
            Choice::open(&self.profile.unknown(unknown), Case::Ascii, Case::Simple)
        } else {
            Case::Exact.into()
        }
    }

    /// A test by a regular expression, anywhere in the value.
    pub(super) fn regex_test(&self, of: Term, re: &Regexp, missing: Truth) -> Predicate {
        let flags: &'static str = re.flags;
        text_test(
            of,
            Op::Regex(
                self.case(re.insensitive, "regex_case"),
                Dialect::Java,
                flags,
                Span::Part,
            ),
            vec![Term::text(&re.pattern)],
            missing,
        )
    }

    /// What a named group of an expression takes from a value.
    pub(super) fn capture(&self, of: Term, re: &Regexp, group: u32) -> Term {
        let term = Term::call("capture", vec![of])
            .with("pattern", re.pattern.as_str())
            .with("dialect", "java")
            .with("group", group)
            .with("case", self.case(re.insensitive, "regex_case"));
        if re.flags.is_empty() {
            term
        } else {
            term.with("flags", re.flags)
        }
    }

    /// The columns an expression adds, from a value read anew for each.
    pub(super) fn captures(
        &self,
        of: &dyn Fn() -> Term,
        re: &Regexp,
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        re.groups
            .iter()
            .map(|(name, group)| {
                let from = self.at(of(), at);
                (name.clone(), self.at(self.capture(from, re, *group), at))
            })
            .collect()
    }

    fn field_filter(&mut self, filter: &ast::FieldFilter, cols: &Columns, at: ByteSpan) -> Cond {
        let (Some(field), Some(operator), Some(value)) =
            (filter.field(), filter.operator(), filter.value())
        else {
            return Cond::of(self.boxed_test(at, "filter", Why::Unsupported));
        };
        if matches!(
            field,
            ast::FilterOperand::Regex(_) | ast::FilterOperand::QueryParameter(_)
        ) {
            return Cond::of(self.boxed_test(at, "filter", Why::Dynamic));
        }
        let name = text::field_name(self.query, field.syntax());
        let name_at = text::span(field.syntax());
        let value_at = text::span(value.syntax());
        let operator = operator.text().to_ascii_lowercase();
        let negated = operator == "!=";
        match value {
            ast::FilterOperand::Regex(of) => {
                let regex = literal_regexp(self.query, &of);
                let (Some(re), "=" | "!=") = (regex, operator.as_str()) else {
                    return Cond::of(self.boxed_test(at, "regex", Why::Unsupported));
                };
                let read = self.read(&name, cols, name_at).0;
                let missing = if negated { Truth::True } else { Truth::False };
                let mut test = self.regex_test(read, &re, missing);
                if negated {
                    test = test.negated();
                }
                let extracts = if negated {
                    Vec::new()
                } else {
                    let source = |of: &Self| of.read(&name, cols, name_at).0;
                    self.captures(&|| source(self), &re, at)
                };
                Cond {
                    test: test.written(&operator),
                    extracts,
                }
            }
            ast::FilterOperand::QueryParameter(of) => {
                Cond::of(self.parameter_filter(&name, &operator, &of, cols, at))
            }
            _ => {
                let value = text::unquote(text::text(self.query, value.syntax()));
                Cond::of(self.compare(&name, &operator, &value, cols, (at, name_at, value_at)))
            }
        }
    }

    /// `field op value`, the value being written.
    pub(super) fn compare(
        &mut self,
        name: &str,
        operator: &str,
        value: &str,
        cols: &Columns,
        (at, name_at, value_at): (ByteSpan, ByteSpan, ByteSpan),
    ) -> Predicate {
        let negated = operator == "!=";
        let (read, numeric) = self.read(name, cols, name_at);
        let missing = if negated { Truth::True } else { Truth::False };
        let constant = |of: Term| self.at(of, value_at);
        let test = match operator {
            "=" | "!=" => {
                let pattern = text::pattern(value);
                if pattern == Pattern::Any {
                    let there = self.at(Predicate::present(read), at);
                    return if negated {
                        Predicate::not(there).written(operator)
                    } else {
                        there.written(operator)
                    };
                }
                self.equals(read, numeric, pattern, value_at, missing)
            }
            "like" => {
                if value.contains('*') {
                    let glob = text::glob(&format!("*{value}*"));
                    text_test(
                        read,
                        Op::Glob(Case::Exact.into(), Wildcards::Star),
                        vec![constant(Term::text(&glob))],
                        Truth::False,
                    )
                } else {
                    text_test(
                        read,
                        Op::Contains(Case::Exact.into()),
                        vec![constant(Term::text(value))],
                        Truth::False,
                    )
                }
            }
            "<" | "<=" | ">" | ">=" => {
                let op = match operator {
                    "<" => Op::Lt,
                    "<=" => Op::Le,
                    ">" => Op::Gt,
                    _ => Op::Ge,
                };
                Predicate::test(read, op, vec![constant(number(value))], Truth::False)
                    .converted(As::Number)
            }
            _ => return self.boxed_test(at, "filter", Why::Unsupported),
        };
        let test = if negated { test.negated() } else { test };
        test.written(operator)
    }

    /// A value against a pattern that asks more than that there is one.
    fn equals(
        &self,
        read: Term,
        numeric: bool,
        pattern: Pattern,
        at: ByteSpan,
        missing: Truth,
    ) -> Predicate {
        let (op, value) = match pattern {
            Pattern::Exact(exact) => return self.exact(read, numeric, &exact, at, missing),
            Pattern::Prefix(part) => (Op::Prefix(Case::Exact.into()), part),
            Pattern::Suffix(part) => (Op::Suffix(Case::Exact.into()), part),
            Pattern::Contains(part) => (Op::Contains(Case::Exact.into()), part),
            Pattern::Glob(glob) => (Op::Glob(Case::Exact.into(), Wildcards::Star), glob),
            Pattern::Any => return Predicate::present(read),
        };
        let value = self.at(Term::text(&value), at);
        text_test(read, op, vec![value], missing)
    }

    /// A value equal to a written one. Whether two writings of one number are
    /// equal is not settled, so a number against a field of unknown type is a
    /// comparison as text or as numbers.
    fn exact(
        &self,
        read: Term,
        numeric: bool,
        exact: &str,
        at: ByteSpan,
        missing: Truth,
    ) -> Predicate {
        let as_number = text::is_number(exact);
        let value = if as_number && numeric {
            number(exact)
        } else {
            Term::text(exact)
        };
        let value = self.at(value, at);
        let test = Predicate::test(read, Op::Eq(None), vec![value], missing);
        match (as_number, numeric) {
            (true, true) => test.converted(As::Number),
            (true, false) => test.converted(Choice::open(
                &self.profile.unknown("number_equality"),
                As::Str,
                As::Number,
            )),
            (false, true) => test.converted(As::Str),
            (false, false) => test,
        }
    }

    /// `field op ?name`.
    fn parameter_filter(
        &mut self,
        name: &str,
        operator: &str,
        parameter: &ast::QueryParameter,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        let default = parameter_default(self.query, parameter);
        match operator {
            "=" | "!=" | "like" => {
                // Without a value the parameter is `*`.
                let negated = operator == "!=";
                let read = self.read(name, cols, at).0;
                let star = self.at(Term::text("*"), at);
                let any = text_test(
                    read,
                    Op::Glob(Case::Exact.into(), Wildcards::Star),
                    vec![star],
                    if negated { Truth::True } else { Truth::False },
                )
                .from(From::Default);
                let any = self.at(if negated { any.negated() } else { any }, at);
                match default {
                    Some(default) if default != "*" => {
                        let stated = self.compare(name, operator, &default, cols, (at, at, at));
                        let stated = self.at(stated.from(From::Default), at);
                        Predicate::open(&self.profile.unknown("parameter_default"), stated, any)
                    }
                    _ => any,
                }
            }
            "<" | "<=" | ">" | ">=" => {
                let op = match operator {
                    "<" => Op::Lt,
                    "<=" => Op::Le,
                    ">" => Op::Gt,
                    _ => Op::Ge,
                };
                let read = self.read(name, cols, at).0;
                let value = self.at(Term::any(&self.profile.unknown("parameter_value")), at);
                Predicate::test(read, op, vec![value], Truth::False)
                    .converted(As::Number)
                    .written(operator)
            }
            _ => self.boxed_test(at, "filter", Why::Unsupported),
        }
    }

    /// The values of the event a row was made from, where they are still there.
    pub(super) fn event(&self, cols: &Columns, at: ByteSpan) -> Option<Term> {
        let term = match cols.event {
            Event::Row => {
                self.everything(cols);
                Term::row()
            }
            Event::Kept => Term::field(KEPT, None),
            Event::Lost => return None,
        };
        Some(self.at(term, at))
    }

    /// A text searched for in the event.
    pub(super) fn contains_row(&self, row: Term, value: &str, at: ByteSpan) -> Predicate {
        let core = value.trim_matches('*');
        if core.is_empty() {
            return Predicate::literal(Truth::True);
        }
        let (op, value) = if core.contains('*') {
            (
                Op::Glob(Case::Exact.into(), Wildcards::Star),
                text::glob(&format!("*{core}*")),
            )
        } else {
            (Op::Contains(Case::Exact.into()), core.to_owned())
        };
        let value = self.at(Term::text(&value), at);
        text_test(row, op, vec![value], Truth::False)
    }

    fn free_text(&mut self, free: &ast::FreeText, cols: &Columns, at: ByteSpan) -> Cond {
        // A search for anything is met by every row, whatever it holds.
        if let Some(value) = free.value() {
            let written = match &value {
                ast::FreeTextValue::QueryParameter(of) => {
                    parameter_default(self.query, of).unwrap_or_else(|| "*".to_owned())
                }
                ast::FreeTextValue::Regex(_) => String::new(),
                other => text::unquote(text::text(self.query, other.syntax())),
            };
            if !written.is_empty() && written.trim_matches('*').is_empty() {
                return Cond::of(Predicate::literal(Truth::True));
            }
        }
        // After a stage that makes other rows there is no event to search.
        let Some(row) = self.event(cols, at) else {
            return Cond::of(self.boxed_test(at, "free text", Why::Unsupported));
        };
        match free.value() {
            Some(ast::FreeTextValue::Regex(of)) => {
                let Some(re) = literal_regexp(self.query, &of) else {
                    return Cond::of(self.boxed_test(at, "regex", Why::Unsupported));
                };
                let test = self.regex_test(row, &re, Truth::False);
                let extracts = self.free_captures(&re, at);
                Cond { test, extracts }
            }
            Some(ast::FreeTextValue::QueryParameter(of)) => {
                let any = self.at(Predicate::literal(Truth::True), at);
                Cond::of(match parameter_default(self.query, &of) {
                    Some(default) if default != "*" => {
                        let stated = self.contains_row(row, &default, at);
                        let stated = self.at(stated.from(From::Default), at);
                        Predicate::open(&self.profile.unknown("parameter_default"), stated, any)
                    }
                    _ => any,
                })
            }
            Some(value) => {
                let value = text::unquote(text::text(self.query, value.syntax()));
                Cond::of(self.contains_row(row, &value, at))
            }
            None => Cond::of(self.boxed_test(at, "free text", Why::Unsupported)),
        }
    }

    /// The named groups of a free-text expression, which come from
    /// `@rawstring` where it matches there.
    fn free_captures(&self, re: &Regexp, at: ByteSpan) -> Vec<(String, Term)> {
        let raw = || Term::field(RAW, None);
        self.captures(&raw, re, at)
            .into_iter()
            .map(|(name, captured)| {
                let test = self.regex_test(self.at(raw(), at), re, Truth::False);
                let test = self.at(test, at);
                let elsewhere = self.at(Term::any(&self.profile.unknown("free_text_capture")), at);
                let term = Term::choose(vec![(test, captured)], Some(elsewhere));
                (name, self.at(term, at))
            })
            .collect()
    }
}
