//! Filters: field filters, free text, regular expressions and the connectives.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::reading::{self, Asks, Compared, Operand, Sign};

use vstd::prelude::verus_verify;

use crate::form::{Argument, Boxed, Choice, Constant, From, Op, Predicate, Term, Why};
use crate::words::{As, Case, Dialect, Span, Truth, Wildcards};

use super::text::{self, Pattern};
use super::{Columns, DEPTH, Event, Flow, KEPT, Lowerer};

/// The column that holds the event as it was sent.
pub(super) const RAW: &str = "@rawstring";

/// A filter as a predicate, with the columns its named groups add.
#[verus_verify]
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
pub(super) fn literal_regexp(of: &reading::Regex) -> Option<Regexp> {
    regexp(&of.pattern, &of.flags)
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

impl Lowerer<'_> {
    /// A stage that is a filter.
    pub(super) fn filter_step(&mut self, filter: &reading::Filter, flow: &mut Flow) {
        let at = filter.at;
        let cond = self.tested(filter, &flow.cols);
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
    pub(super) fn condition(&mut self, filter: &reading::Filter, cols: &Columns) -> Cond {
        let at = filter.at;
        if self.depth >= DEPTH {
            return Cond::of(self.boxed_test(at, "filter", Why::Unsupported));
        }
        self.depth += 1;
        let cond = match &filter.is {
            Asks::And(parts) | Asks::Or(parts) => {
                let mut tests = Vec::new();
                let mut extracts = Vec::new();
                for part in parts {
                    let cond = self.condition(part, cols);
                    tests.push(cond.test);
                    extracts.extend(cond.extracts);
                }
                let test = if matches!(filter.is, Asks::And(_)) {
                    Predicate::all(tests)
                } else {
                    Predicate::some_of(tests)
                };
                Cond { test, extracts }
            }
            // A test that is negated adds no column.
            Asks::Not(operand) => {
                let of = operand.at;
                // It is two nodes, so it counts for two.
                self.depth += 1;
                let inner = self.condition(operand, cols).test;
                self.depth -= 1;
                // A `not` under a `not` has two values already, and one
                // node less keeps a long chain of them shallow.
                let inner = if matches!(operand.is, Asks::Not(_)) {
                    inner
                } else {
                    self.at(Predicate::settle(inner), of)
                };
                Cond::of(Predicate::not(inner))
            }
            Asks::Field(field) => self.field_filter(field, cols, at),
            Asks::Free(value) => self.free_text(value, cols, at),
            Asks::Bool(is) => Cond::of(Predicate::literal(if *is {
                Truth::True
            } else {
                Truth::False
            })),
            Asks::Deep | Asks::Broken => Cond::of(self.boxed_test(at, "filter", Why::Unsupported)),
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

    fn field_filter(&mut self, filter: &Compared, cols: &Columns, at: ByteSpan) -> Cond {
        let Some(name) = &filter.field else {
            return Cond::of(self.boxed_test(at, "filter", Why::Dynamic));
        };
        let name_at = filter.field_at;
        let value_at = filter.value_at;
        let sign = filter.sign;
        let negated = sign == Sign::Ne;
        match &filter.value {
            Operand::Regex(of) => {
                let regex = literal_regexp(of);
                let (Some(re), Sign::Eq | Sign::Ne) = (regex, sign) else {
                    return Cond::of(self.boxed_test(at, "regex", Why::Unsupported));
                };
                let read = self.read(name, cols, name_at).0;
                let missing = if negated { Truth::True } else { Truth::False };
                let mut test = self.regex_test(read, &re, missing);
                if negated {
                    test = test.negated();
                }
                let extracts = if negated {
                    Vec::new()
                } else {
                    let source = |of: &Self| of.read(name, cols, name_at).0;
                    self.captures(&|| source(self), &re, at)
                };
                Cond {
                    test: test.written(sign.as_str()),
                    extracts,
                }
            }
            Operand::Parameter(of) => Cond::of(self.parameter_filter(name, sign, of, cols, at)),
            Operand::Text(value) => {
                Cond::of(self.compare(name, sign, value, cols, (at, name_at, value_at)))
            }
        }
    }

    /// `field op value`, the value being written.
    pub(super) fn compare(
        &mut self,
        name: &str,
        sign: Sign,
        value: &str,
        cols: &Columns,
        (at, name_at, value_at): (ByteSpan, ByteSpan, ByteSpan),
    ) -> Predicate {
        let negated = sign == Sign::Ne;
        let (read, numeric) = self.read(name, cols, name_at);
        let missing = if negated { Truth::True } else { Truth::False };
        let constant = |of: Term| self.at(of, value_at);
        let test = match sign {
            Sign::Eq | Sign::Ne => {
                let pattern = text::pattern(value);
                if pattern == Pattern::Any {
                    let there = self.at(Predicate::present(read), at);
                    return if negated {
                        Predicate::not(there).written(sign.as_str())
                    } else {
                        there.written(sign.as_str())
                    };
                }
                self.equals(read, numeric, pattern, value_at, missing)
            }
            Sign::Like => {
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
            Sign::Lt | Sign::Le | Sign::Gt | Sign::Ge => {
                let op = match sign {
                    Sign::Lt => Op::Lt,
                    Sign::Le => Op::Le,
                    Sign::Gt => Op::Gt,
                    _ => Op::Ge,
                };
                Predicate::test(read, op, vec![constant(number(value))], Truth::False)
                    .converted(As::Number)
            }
        };
        let test = if negated { test.negated() } else { test };
        test.written(sign.as_str())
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
            (false, _) => test.converted(As::Str),
        }
    }

    /// `field op ?name`.
    fn parameter_filter(
        &mut self,
        name: &str,
        sign: Sign,
        parameter: &reading::Parameter,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        let default = parameter.default.as_deref();
        match sign {
            Sign::Eq | Sign::Ne | Sign::Like => {
                // Without a value the parameter is `*`.
                let negated = sign == Sign::Ne;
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
                        let stated = self.compare(name, sign, default, cols, (at, at, at));
                        let stated = self.at(stated.from(From::Default), at);
                        Predicate::open(&self.profile.unknown("parameter_default"), stated, any)
                    }
                    _ => any,
                }
            }
            Sign::Lt | Sign::Le | Sign::Gt | Sign::Ge => {
                let op = match sign {
                    Sign::Lt => Op::Lt,
                    Sign::Le => Op::Le,
                    Sign::Gt => Op::Gt,
                    _ => Op::Ge,
                };
                let read = self.read(name, cols, at).0;
                let value = self.at(Term::any(&self.profile.unknown("parameter_value")), at);
                Predicate::test(read, op, vec![value], Truth::False)
                    .converted(As::Number)
                    .written(sign.as_str())
            }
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

    fn free_text(&mut self, value: &Operand, cols: &Columns, at: ByteSpan) -> Cond {
        // A search for anything is met by every row, whatever it holds.
        let written = match value {
            Operand::Parameter(of) => of.default.as_deref().unwrap_or("*"),
            Operand::Regex(_) => "",
            Operand::Text(other) => other,
        };
        if !written.is_empty() && written.trim_matches('*').is_empty() {
            return Cond::of(Predicate::literal(Truth::True));
        }
        // After a stage that makes other rows there is no event to search.
        let Some(row) = self.event(cols, at) else {
            return Cond::of(self.boxed_test(at, "free text", Why::Unsupported));
        };
        match value {
            Operand::Regex(of) => {
                let Some(re) = literal_regexp(of) else {
                    return Cond::of(self.boxed_test(at, "regex", Why::Unsupported));
                };
                let test = self.regex_test(row, &re, Truth::False);
                let extracts = self.free_captures(&re, at);
                Cond { test, extracts }
            }
            Operand::Parameter(of) => {
                let any = self.at(Predicate::literal(Truth::True), at);
                Cond::of(match of.default.as_deref() {
                    Some(default) if default != "*" => {
                        let stated = self.contains_row(row, default, at);
                        let stated = self.at(stated.from(From::Default), at);
                        Predicate::open(&self.profile.unknown("parameter_default"), stated, any)
                    }
                    _ => any,
                })
            }
            Operand::Text(value) => Cond::of(self.contains_row(row, value, at)),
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
