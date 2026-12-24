//! A clause with a field: its value, its group of values, a comparison, a
//! range, and `CIDR(…)`.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes
//! out of it is what `crate::seal` lets through

use opentide_core::ByteSpan;
use opentide_datadog::Profile as Surface;
use opentide_datadog::ast::{self, FieldValue, ValueExpr};

use crate::form::{Choice, Constant, Op, Predicate, Term, Value, Why, list};
use crate::seal::Connective;
use crate::words::{As, Case, Dialect, Span, Truth};

use super::scan::{self, Num, Operand, Written};
use super::{DEEP, Lowering, one_of, span};

/// What a clause reads.
pub(super) enum Target {
    /// One column: an attribute, a tag, a calculated field.
    Column(String),
    /// Every value of the event: `*:`.
    All,
}

impl Target {
    /// The column of a name. A name that starts with `$` is written with two,
    /// since one is a module's own.
    pub(super) fn column(name: &str) -> Self {
        if name.starts_with('$') {
            Self::Column(format!("${name}"))
        } else {
            Self::Column(name.to_owned())
        }
    }
}

/// The reserved attributes. Any other bare name is a tag's key.
const RESERVED: [&str; 7] = [
    "device", "host", "message", "service", "source", "status", "trace_id",
];

fn is_tag(name: &str) -> bool {
    !name.starts_with(['@', '#']) && !RESERVED.contains(&name)
}

/// A value of a field that is a term or a phrase.
enum Leaf {
    /// A text, with or without wildcards.
    Plain(Written),
    /// `*`: the field is there.
    Presence,
    /// A value, then `!` and more, which Datadog reads as NOT.
    Bang(Written),
    /// A form that the APIs refuse, or that no page describes.
    Odd,
}

fn value_span(of: &ValueExpr) -> ByteSpan {
    match of {
        ValueExpr::ValueOrExpr(of) => span(of),
        ValueExpr::ValueAndExpr(of) => span(of),
        ValueExpr::ValueNotExpr(of) => span(of),
        ValueExpr::ValueGroup(of) => span(of),
        ValueExpr::Term(of) => span(of),
        ValueExpr::Phrase(of) => span(of),
        ValueExpr::Comparison(of) => span(of),
        ValueExpr::Range(of) => span(of),
    }
}

fn bare_value(mut of: ValueExpr) -> ValueExpr {
    while let ValueExpr::ValueGroup(group) = &of {
        match group.value_expr() {
            Some(inner) => of = inner,
            None => break,
        }
    }
    of
}

/// The parts of a chain of one connective among values.
fn value_chain(first: Vec<ValueExpr>, or: bool) -> Vec<ValueExpr> {
    let mut left = first;
    left.reverse();
    let mut parts = Vec::new();
    while let Some(one) = left.pop() {
        let one = bare_value(one);
        let mut more: Vec<ValueExpr> = match &one {
            ValueExpr::ValueOrExpr(of) if or => of.value_exprs().collect(),
            ValueExpr::ValueAndExpr(of) if !or => of.value_exprs().collect(),
            _ => {
                parts.push(one);
                continue;
            }
        };
        more.reverse();
        left.append(&mut more);
    }
    parts
}

/// The group of values of a clause, without its parentheses.
fn group_of(clause: &ast::FieldClause) -> Option<ValueExpr> {
    match clause.value()? {
        FieldValue::ValueGroup(group) => group.value_expr().map(bare_value),
        _ => None,
    }
}

fn exists_word(target: &Target) -> Option<&str> {
    match target {
        Target::Column(name) if name == "_exists_" || name == "_missing_" => Some(name),
        _ => None,
    }
}

impl Lowering<'_> {
    fn leaf(&self, of: &ValueExpr, target: &Target) -> Option<Leaf> {
        if !matches!(of, ValueExpr::Term(_) | ValueExpr::Phrase(_)) {
            return None;
        }
        let written = scan::written(self.source(value_span(of)));
        // A list of tags holds `key:value`.
        let colon = written.colon && !matches!(target, Target::Column(name) if name == "tags");
        Some(if written.stars {
            Leaf::Presence
        } else if written.fuzzy || written.minus || colon || written.bangs.first() == Some(&0) {
            Leaf::Odd
        } else if written.bangs.is_empty() {
            Leaf::Plain(written)
        } else {
            Leaf::Bang(written)
        })
    }

    /// The texts of values that make one test with several values.
    fn plain(&self, parts: &[ValueExpr], target: &Target) -> Option<Vec<Written>> {
        parts
            .iter()
            .map(|part| match self.leaf(part, target) {
                Some(Leaf::Plain(written)) => Some(written),
                _ => None,
            })
            .collect()
    }

    /// Says the connectives among the values of a clause. The outermost one is
    /// where the clause is: the clause as a whole is what an operator around
    /// it takes.
    pub(super) fn outline_values(&mut self, clause: &ast::FieldClause) {
        let (Some(field), Some(group)) = (clause.field(), group_of(clause)) else {
            return;
        };
        let (target, _) = self.target(&field);
        if exists_word(&target).is_some() {
            return;
        }
        let mut left = vec![(group, span(clause))];
        while let Some((one, at)) = left.pop() {
            let (what, parts) = match &one {
                ValueExpr::ValueOrExpr(of) => {
                    let parts = value_chain(of.value_exprs().collect(), true);
                    if self.plain(&parts, &target).is_some() {
                        continue;
                    }
                    (Connective::Any, parts)
                }
                ValueExpr::ValueAndExpr(of) => (
                    Connective::All,
                    value_chain(of.value_exprs().collect(), false),
                ),
                ValueExpr::ValueNotExpr(of) => {
                    let parts = of.operand().map(bare_value).into_iter().collect();
                    (Connective::Not, parts)
                }
                _ => continue,
            };
            let of: Vec<ByteSpan> = parts
                .iter()
                .map(|p| self.session.place(value_span(p)))
                .collect();
            let at = self.session.place(at);
            self.session.connective(at, what, &of);
            left.extend(parts.into_iter().map(|p| {
                let at = value_span(&p);
                (p, at)
            }));
        }
    }

    pub(super) fn clause(
        &mut self,
        clause: &ast::FieldClause,
        at: ByteSpan,
        depth: usize,
    ) -> Predicate {
        let (Some(field), Some(value)) = (clause.field(), clause.value()) else {
            return self.boxed("field", Why::Closed, at);
        };
        let (target, quoted) = self.target(&field);
        let value = match value {
            FieldValue::ValueGroup(group) => match group.value_expr() {
                Some(inner) => bare_value(inner),
                None => return self.boxed("field", Why::Closed, at),
            },
            FieldValue::Term(of) => ValueExpr::Term(of),
            FieldValue::Phrase(of) => ValueExpr::Phrase(of),
            FieldValue::Comparison(of) => ValueExpr::Comparison(of),
            FieldValue::Range(of) => ValueExpr::Range(of),
        };
        if let Some(word) = exists_word(&target) {
            return self.existence(word, &value, at);
        }
        let meets = self.values(value, &target, at, depth);
        if !quoted {
            return meets;
        }
        let why = self.unknown("quoted_field", None);
        let nothing = self.at(Predicate::literal(Truth::False), at);
        self.at(Predicate::open(&why, meets, nothing), at)
    }

    /// `_exists_:field` and `_missing_:field`.
    fn existence(&self, word: &str, value: &ValueExpr, at: ByteSpan) -> Predicate {
        if !matches!(value, ValueExpr::Term(_) | ValueExpr::Phrase(_)) {
            return self.boxed("_exists_", Why::Unsupported, at);
        }
        let written = scan::written(self.source(value_span(value)));
        let Target::Column(name) = Target::column(&written.text) else {
            return self.boxed("_exists_", Why::Unsupported, at);
        };
        if written.wild {
            // Which fields that would be is in no page.
            return self.boxed("_exists_", Why::Closed, at);
        }
        let present = self.by_key(&name, at, |name| {
            let field = self.term_at(Term::field(name, None), value_span(value));
            self.at(Predicate::present(field), at)
        });
        if word == "_exists_" {
            return present;
        }
        let why = self.unknown("missing_word", None);
        let absent = self.not(present, at);
        let tag = self.attribute("_missing_", &[written], at);
        self.at(Predicate::open(&why, absent, tag), at)
    }

    fn values(&mut self, of: ValueExpr, target: &Target, at: ByteSpan, depth: usize) -> Predicate {
        let connective = matches!(
            of,
            ValueExpr::ValueOrExpr(_) | ValueExpr::ValueAndExpr(_) | ValueExpr::ValueNotExpr(_)
        );
        if connective && depth >= DEEP {
            return self.boxed("group", Why::Unsupported, at);
        }
        match &of {
            ValueExpr::ValueOrExpr(or) => {
                let parts = value_chain(or.value_exprs().collect(), true);
                if let Some(all) = self.plain(&parts, target) {
                    return self.matches(target, &all, at);
                }
                let parts = self.each(parts, target, depth);
                self.at(Predicate::some_of(parts), at)
            }
            ValueExpr::ValueAndExpr(and) => {
                let parts = value_chain(and.value_exprs().collect(), false);
                let parts = self.each(parts, target, depth);
                self.at(Predicate::all(parts), at)
            }
            ValueExpr::ValueNotExpr(not) => match not.operand() {
                Some(operand) => {
                    let operand = bare_value(operand);
                    let inner = value_span(&operand);
                    let meets = self.values(operand, target, inner, depth + 2);
                    self.not(meets, at)
                }
                None => self.boxed("not", Why::Closed, at),
            },
            ValueExpr::Comparison(of) => self.comparison(of, target, at),
            ValueExpr::Range(of) => self.range(of, target, at),
            ValueExpr::Term(_) | ValueExpr::Phrase(_) => match self.leaf(&of, target) {
                Some(Leaf::Plain(written)) => self.matches(target, &[written], at),
                Some(Leaf::Presence) => self.presence(target, at),
                Some(Leaf::Bang(written)) => self.bang(target, &written, at),
                Some(Leaf::Odd) | None => self.boxed("value", Why::Closed, at),
            },
            // `bare_value` took the parentheses.
            ValueExpr::ValueGroup(_) => self.boxed("group", Why::Closed, at),
        }
    }

    fn each(&mut self, parts: Vec<ValueExpr>, target: &Target, depth: usize) -> Vec<Predicate> {
        parts
            .into_iter()
            .map(|part| {
                let at = value_span(&part);
                self.values(part, target, at, depth + 1)
            })
            .collect()
    }

    fn presence(&self, target: &Target, at: ByteSpan) -> Predicate {
        match target {
            Target::All => self.at(Predicate::literal(Truth::True), at),
            Target::Column(name) => self.by_key(name, at, |name| {
                let field = self.term_at(Term::field(name, None), at);
                let meets = self
                    .row("value", "presence", vec![field])
                    .unwrap_or_else(|| Predicate::present(Term::field(name, None)));
                self.at(meets, at)
            }),
        }
    }

    /// `value!rest`: the value, and not the free text after the `!`.
    fn bang(&self, target: &Target, written: &Written, at: ByteSpan) -> Predicate {
        let Some((value, rest)) = scan::around_bang(written) else {
            return self.boxed("!", Why::Closed, at);
        };
        let has = if value.stars {
            self.presence(target, at)
        } else {
            self.matches(target, &[value], at)
        };
        let free = self.free(&rest, false, at);
        let not = self.not(free, at);
        self.at(Predicate::all(vec![has, not]), at)
    }

    /// A test of a tag, whose key in another letter case may be another tag.
    fn by_key(&self, name: &str, at: ByteSpan, test: impl Fn(&str) -> Predicate) -> Predicate {
        let as_written = test(name);
        if !is_tag(name) || !name.chars().any(char::is_uppercase) {
            return as_written;
        }
        let why = self.unknown("tag_key_case", None);
        let lower = test(&name.to_lowercase());
        self.at(Predicate::open(&why, as_written, lower), at)
    }

    /// Whether what a clause reads is one of some texts.
    fn matches(&self, target: &Target, values: &[Written], at: ByteSpan) -> Predicate {
        let without = self.matches_text(target, values, at);
        if values.iter().all(|v| v.kept.is_none()) {
            return without;
        }
        // Quotes glued to a term group its text, or are characters of it.
        let why = self.unknown("glued_quotes", None);
        let kept: Vec<Written> = values.iter().map(Written::with_quotes).collect();
        let with = self.matches_text(target, &kept, at);
        self.at(Predicate::open(&why, without, with), at)
    }

    fn matches_text(&self, target: &Target, values: &[Written], at: ByteSpan) -> Predicate {
        match target {
            Target::All => self.search(values, at),
            Target::Column(name) if name == "message" => {
                // Nobody says whether this searches words or compares.
                let why = self.unknown("message_search", None);
                let words = self.message(values, at);
                let whole = self.attribute(name, values, at);
                self.at(Predicate::open(&why, words, whole), at)
            }
            Target::Column(name) => self.attribute(name, values, at),
        }
    }

    /// A column compared, as text, with some values.
    fn attribute(&self, name: &str, values: &[Written], at: ByteSpan) -> Predicate {
        self.by_key(name, at, |name| self.column(name, values, at))
    }

    /// The letter case a column's values compare with, where it is open.
    fn value_case(&self, name: &str, values: &[Written]) -> Option<Choice<Case>> {
        let any = |of: fn(char) -> bool| values.iter().any(|v| v.text.chars().any(of));
        let why = if name == "status" && any(char::is_uppercase) {
            // Datadog writes a status in lower case.
            "status_case"
        } else if is_tag(name) && any(|c| c.is_uppercase() || c.is_lowercase()) {
            "tag_case"
        } else {
            return None;
        };
        let why = self.unknown(why, None);
        Some(Choice::open(&why, Case::Exact, Case::Simple))
    }

    fn column(&self, name: &str, values: &[Written], at: ByteSpan) -> Predicate {
        let wild = values.iter().any(|v| v.wild);
        let constant = |v: &Written| {
            let of = if wild { &v.pattern } else { &v.text };
            self.term_at(Term::text(of), at)
        };
        let field = self.term_at(Term::field(name, None), at);
        let row = if wild { "wildcard" } else { "exact" };
        let first = values.first().map_or_else(|| Term::text(""), constant);
        let Some(mut test) = self.row("value", row, vec![field, first]) else {
            return self.boxed("value", Why::Unsupported, at);
        };
        test = test.with(
            "values",
            list(values.iter().map(|v| constant(v).json()).collect()),
        );
        if let Some(case) = self.value_case(name, values) {
            test = test.with("case", case);
        }
        let test = self.at(test, at);
        if !values.iter().any(|v| v.question) {
            return test;
        }
        // `?` for a letter or a digit is not said.
        let why = self.unknown("question_mark", None);
        let patterns = values
            .iter()
            .map(|v| self.term_at(Term::text(&scan::regex(&v.pattern, ".*", r"[\W_]")), at))
            .collect();
        let field = self.term_at(Term::field(name, None), at);
        let special = Predicate::test(
            field,
            Op::Regex(
                self.value_case(name, values).unwrap_or(Case::Exact.into()),
                Dialect::Re2,
                "s",
                Span::Whole,
            ),
            patterns,
            Truth::False,
        )
        .converted(As::Str);
        let special = self.at(special, at);
        self.at(Predicate::open(&why, test, special), at)
    }

    fn comparison(&self, of: &ast::Comparison, target: &Target, at: ByteSpan) -> Predicate {
        let Target::Column(name) = target else {
            return self.boxed("comparison", Why::Closed, at);
        };
        let (Some(operator), Some(term)) = (of.operator(), of.term()) else {
            return self.boxed("comparison", Why::Closed, at);
        };
        let op = match operator.text() {
            ">" => Sign::Gt,
            ">=" => Sign::Ge,
            "<" => Sign::Lt,
            _ => Sign::Le,
        };
        let bound = Bound::new(op, self.source(span(&term)), span(&term));
        self.bounded(name, &[bound], at)
    }

    fn range(&self, of: &ast::Range, target: &Target, at: ByteSpan) -> Predicate {
        let Target::Column(name) = target else {
            return self.boxed("range", Why::Closed, at);
        };
        let (Some(lower), Some(upper)) = (of.lower(), of.upper()) else {
            return self.boxed("range", Why::Closed, at);
        };
        let low = if of.l_curly_token().is_some() {
            Sign::Gt
        } else {
            Sign::Ge
        };
        let high = if of.r_curly_token().is_some() {
            Sign::Lt
        } else {
            Sign::Le
        };
        let bounds: Vec<Bound> = [(low, span(&lower)), (high, span(&upper))]
            .into_iter()
            .filter(|(_, at)| self.source(*at) != "*")
            .map(|(sign, at)| Bound::new(sign, self.source(at), at))
            .collect();
        if bounds.is_empty() {
            return self.presence(target, at);
        }
        self.bounded(name, &bounds, at)
    }

    /// A column within one bound or two. Where the column has several values,
    /// one of them is within both.
    fn bounded(&self, name: &str, bounds: &[Bound], at: ByteSpan) -> Predicate {
        self.by_key(name, at, |name| self.column_within(name, bounds, at))
    }

    fn column_within(&self, name: &str, bounds: &[Bound], at: ByteSpan) -> Predicate {
        let text = bounds
            .iter()
            .any(|b| matches!(b.operand, Operand::Other(_)));
        let number = bounds
            .iter()
            .any(|b| matches!(b.operand, Operand::Number(_)));
        let within = |reads: &[Reading]| self.within(name, bounds, reads, at);
        if text {
            let why = self.unknown("range_of_text", None);
            let as_text = within(&[Reading::Text]);
            let as_number = within(&[Reading::Number]);
            return self.at(Predicate::open(&why, as_text, as_number), at);
        }
        if number {
            // What becomes of a text is the facet's to say.
            let why = self.unknown("facet_type", Some(name));
            let as_number = within(&[Reading::Number]);
            let numbers_only = within(&[Reading::AsItIs]);
            let as_text = within(&[Reading::AsItIs, Reading::Text]);
            let any = one_of(&why, vec![as_number, numbers_only, as_text]);
            return self.at(any, at);
        }
        within(&[Reading::Number])
    }

    /// Whether one value is within all bounds, in one of some readings.
    fn within(&self, name: &str, bounds: &[Bound], reads: &[Reading], at: ByteSpan) -> Predicate {
        let field = self.term_at(Term::field(name, None), at);
        let several = bounds.len() > 1;
        let of = if several {
            self.term_at(Term::element("e"), at)
        } else {
            field.again()
        };
        let every = |mut tests: Vec<Predicate>, of: fn(Vec<Predicate>) -> Predicate| {
            if tests.len() == 1 {
                tests.remove(0)
            } else {
                self.at(of(tests), at)
            }
        };
        let read = reads
            .iter()
            .map(|read| {
                let tests = bounds
                    .iter()
                    .map(|bound| self.test(name, of.again(), bound, *read, at))
                    .collect();
                every(tests, Predicate::all)
            })
            .collect();
        let meets = every(read, Predicate::some_of);
        if !several {
            return meets;
        }
        let some = self.at(Predicate::some(field, "e", meets), at);
        self.at(Predicate::settle(some), at)
    }

    fn test(&self, name: &str, of: Term, bound: &Bound, read: Reading, at: ByteSpan) -> Predicate {
        let as_number = read == Reading::Number;
        let (value, number) = match &bound.operand {
            Operand::Number(_) if read == Reading::Text => (Term::text(&bound.text), false),
            Operand::Number(n) => (Term::constant(n.constant()), as_number),
            // A time unit is read in a search, in the unit of the measure, and
            // matches nothing in a rule: there the text is no number.
            Operand::Duration(text, n, unit) => match self.surface {
                Surface::Rule => (Term::text(text), true),
                Surface::Search => (self.measured(name, *n, *unit), true),
            },
            Operand::Other(text) => (Term::text(text), as_number),
        };
        let value = self.term_at(value, bound.at);
        let op = match bound.sign {
            Sign::Gt => Op::Gt,
            Sign::Ge => Op::Ge,
            Sign::Lt => Op::Lt,
            Sign::Le => Op::Le,
        };
        let mut test = Predicate::test(of, op, vec![value], Truth::False);
        if number {
            test = test.converted(As::Number);
        }
        self.at(test, at)
    }

    /// A number with a time unit, in the unit of the field's measure: one of
    /// those that a measure has, or no value where it has none. Every number of
    /// one field has the same.
    fn measured(&self, name: &str, n: Num, unit: i64) -> Term {
        let why = self.unknown("facet_unit", Some(name));
        let mut of: Vec<_> = scan::MEASURES
            .iter()
            .map(|measure| Term::constant(scan::in_measure(n, unit, *measure).constant()).json())
            .collect();
        of.push(Term::constant(Constant::Missing).json());
        let none = || Term::constant(Constant::Missing);
        Term::open(&why, none(), none()).with("open", list(of))
    }

    pub(super) fn cidr(&self, of: &ast::CidrCall, at: ByteSpan) -> Predicate {
        let Some(field) = of.field() else {
            return self.boxed("CIDR", Why::Closed, at);
        };
        let (Target::Column(name), _) = self.target(&field) else {
            return self.boxed("CIDR", Why::Closed, at);
        };
        let blocks: Vec<Term> = of
            .cidr_blocks()
            .map(|block| {
                let at = span(&block);
                self.term_at(Term::text(&scan::plain(self.source(at))), at)
            })
            .collect();
        let Some(first) = blocks.first().map(Term::again) else {
            return self.boxed("CIDR", Why::Closed, at);
        };
        let field = self.term_at(Term::field(&name, None), at);
        let Some(test) = self.row("value", "cidr", vec![field, first]) else {
            return self.boxed("CIDR", Why::Unsupported, at);
        };
        let blocks = list(blocks.into_iter().map(Value::json).collect());
        self.at(test.with("values", blocks), at)
    }
}

/// How the two sides of a comparison are read.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reading {
    /// Both as numbers.
    Number,
    /// As they are: a text is not a number.
    AsItIs,
    /// The bound as a text, which only a text compares with.
    Text,
}

#[derive(Clone, Copy)]
enum Sign {
    Gt,
    Ge,
    Lt,
    Le,
}

struct Bound {
    sign: Sign,
    operand: Operand,
    /// The operand as a text.
    text: String,
    at: ByteSpan,
}

impl Bound {
    fn new(sign: Sign, source: &str, at: ByteSpan) -> Self {
        Self {
            sign,
            operand: scan::operand(source),
            text: scan::plain(source),
            at,
        }
    }
}
