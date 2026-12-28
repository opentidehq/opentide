//! Filters: field filters, free text, regular expressions and the connectives.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::reading::{self, Asks, Compared, Operand, Sign};

use crate::form::{From, Op, Predicate, Term, Why};
use crate::words::{As, Case, Truth, Wildcards};

pub(super) use super::compared::{number, text_test};
pub(super) use super::patterns::{Regexp, literal_regexp, regexp};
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

impl Lowerer<'_> {
    /// A stage that is a filter.
    pub(super) fn filter_step(&mut self, filter: &reading::Filter, flow: &mut Flow) {
        let at = filter.at;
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

    /// A filter as a predicate.
    pub(super) fn condition(&mut self, filter: &reading::Filter, cols: &Columns) -> Cond {
        let at = filter.at;
        if self.depth >= DEPTH {
            return Cond::of(self.boxed_test(at, "filter", Why::Unsupported, cols));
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
            Asks::Deep | Asks::Broken => {
                Cond::of(self.boxed_test(at, "filter", Why::Unsupported, cols))
            }
        };
        self.depth -= 1;
        Cond {
            test: self.at(cond.test, at),
            extracts: cond.extracts,
        }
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
            return Cond::of(self.boxed_test(at, "filter", Why::Dynamic, cols));
        };
        let name_at = filter.field_at;
        let value_at = filter.value_at;
        let sign = filter.sign;
        let negated = sign == Sign::Ne;
        match &filter.value {
            Operand::Regex(of) => {
                let regex = literal_regexp(of);
                let (Some(re), Sign::Eq | Sign::Ne) = (regex, sign) else {
                    return Cond::of(self.boxed_test(at, "regex", Why::Unsupported, cols));
                };
                let read = self.read(name, cols, name_at).0;
                let test = self.found_by(read, &re, negated, cols);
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
    // unproved(pending #5245)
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
                match pattern {
                    Pattern::Exact(exact) => self.exact(read, numeric, &exact, negated, value_at),
                    part => self.equals_part(read, &part, negated, value_at),
                }
            }
            Sign::Like => self.like(read, value, value_at),
            Sign::Lt | Sign::Le | Sign::Gt | Sign::Ge => {
                self.order_written(read, sign, value, value_at)
            }
        };
        test.written(sign.as_str())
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
                        self.either_test("parameter_default", stated, any, cols, at)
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
                let value = self.at(Term::any(&self.unknown("parameter_value")), at);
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
            return Cond::of(self.boxed_test(at, "free text", Why::Unsupported, cols));
        };
        match value {
            Operand::Regex(of) => {
                let Some(re) = literal_regexp(of) else {
                    return Cond::of(self.boxed_test(at, "regex", Why::Unsupported, cols));
                };
                let test = self.found_by(row, &re, false, cols);
                let extracts = self.free_captures(&re, at);
                Cond { test, extracts }
            }
            Operand::Parameter(of) => {
                let any = self.at(Predicate::literal(Truth::True), at);
                Cond::of(match of.default.as_deref() {
                    Some(default) if default != "*" => {
                        let stated = self.contains_row(row, default, at);
                        let stated = self.at(stated.from(From::Default), at);
                        self.either_test("parameter_default", stated, any, cols, at)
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
                let elsewhere = self.at(Term::any(&self.unknown("free_text_capture")), at);
                let term = Term::choose(vec![(test, captured)], Some(elsewhere));
                (name, self.at(term, at))
            })
            .collect()
    }
}
