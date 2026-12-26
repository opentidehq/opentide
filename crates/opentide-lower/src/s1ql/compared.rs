//! Comparisons of a value with literals and with another value, and the searches of
//! `message`.
//!
//! What is proved: each is true of an event exactly when `meaning` says so.
use opentide_core::ByteSpan;
use opentide_s1ql::reading::{Against, Form, Literal, Part, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::kind::{Kind, kind_of, number, too_long, written};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::place::Lower;
use crate::form::{Constant, Op, Predicate, Term, Why};
use crate::placed::{any, both, literal, not, present, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, value_in, worth};
use crate::words::{Dialect, Span, Truth};

/// What a comparison is of.
#[verus_verify]
pub struct Subject {
    /// Its value, a time being one.
    pub term: Term,
    /// What it is known to be.
    pub kind: Option<Kind>,
    /// Whether it is a field of the event, which a quoted number is converted for.
    pub own: bool,
}

verus! {

impl Subject {
    /// The subject it is, with this value.
    pub open spec fn of(self, v: Value) -> meaning::Subject {
        meaning::Subject { v, kind: self.kind, own: self.own }
    }
}

} // verus!

#[verus_verify]
impl Lower<'_, '_> {
    /// The operator of the definition that an operator is.
    #[verus_verify(external_body)]
    fn op(&self, sign: Sign) -> Op {
        match sign {
            Sign::Lt => Op::Lt,
            Sign::Le => Op::Le,
            Sign::Gt => Op::Gt,
            Sign::Ge => Op::Ge,
            Sign::In(false) => Op::Eq(Some(self.folding(false))),
            Sign::Contains(exact) => Op::Contains(self.folding(exact)),
            Sign::Prefix(exact) => Op::Prefix(self.folding(exact)),
            Sign::Suffix(exact) => Op::Suffix(self.folding(exact)),
            Sign::Matches(exact) => Op::Regex(self.folding(exact), Dialect::Java, "", Span::Part),
            _ => Op::Eq(None),
        }
    }

    /// The time that a number of nanoseconds is.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            value_in(of) matches Some(v) ==> self.gives(r, |q: Asked| meaning::moment(q.env, v)),
    )]
    fn moment(&self, of: Constant, at: ByteSpan) -> Term {
        let number = self.constant(of, at);
        let time = Term::call("cast", vec![number])
            .with("to", "time")
            .with("unit", "1ns");
        term(self.s, time, at)
    }

    /// Whether no page says if a literal equals a text of its digits.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|v: Value| r == meaning::asks_digits(#[trigger] of.of(v), sign, *literal),
    )]
    fn asks_digits(of: &Subject, sign: Sign, literal: &Literal) -> bool {
        matches!(literal, Literal::Number(_))
            && of.own
            && !matches!(sign, Sign::Lt | Sign::Le | Sign::Gt | Sign::Ge)
            && !matches!(of.kind, Some(Kind::Number | Kind::Time))
    }

    /// Adds what a literal may be against a subject.
    #[verus_verify(external_body)]
    fn stands_for(
        &self,
        of: &Subject,
        sign: Sign,
        literal: &Literal,
        digits: bool,
        values: &mut Vec<Term>,
        at: ByteSpan,
    ) {
        match literal {
            Literal::Text(text) => match (number(text), of.kind) {
                (Some(n), Some(Kind::Time)) if of.own => values.push(self.moment(n, at)),
                (Some(n), Some(Kind::Number)) if of.own => values.push(self.constant(n, at)),
                (Some(n), None) if of.own => {
                    values.push(self.text(text, at));
                    values.push(self.constant(n, at));
                }
                _ => values.push(self.text(text, at)),
            },
            Literal::Number(text) => {
                let Some(n) = number(text) else { return };
                if matches!(of.kind, Some(Kind::Time)) {
                    values.push(self.moment(n, at));
                    return;
                }
                values.push(self.constant(n, at));
                if digits && Self::asks_digits(of, sign, literal) {
                    values.push(self.text(text, at));
                }
            }
            Literal::Bool(is) => values.push(self.constant(Constant::Bool(*is), at)),
            Literal::Null => {}
        }
    }

    /// The test of a subject against what some literals stand for.
    #[verus_verify(external_body)]
    fn equals(
        &self,
        of: &Subject,
        sign: Sign,
        literals: &[(Literal, ByteSpan)],
        digits: bool,
        at: ByteSpan,
    ) -> Predicate {
        let mut values = Vec::new();
        let mut i = 0;
        while i < literals.len() {
            let (literal, below) = &literals[i];
            self.stands_for(of, sign, literal, digits, &mut values, *below);
            i += 1;
        }
        let negated = matches!(sign, Sign::Ne);
        if values.is_empty() {
            return literal(self.s, negated, at);
        }
        let missing = if negated { Truth::True } else { Truth::False };
        let test = Predicate::test(of.term.again(), self.op(sign), values, missing);
        put(self.s, if negated { test.negated() } else { test }, at)
    }

    /// `contains`, `matches`, `starts_with`, `ends_with`: of texts.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) && worth(w, of.term, here, v) ==> true_when(
                    w, r, here,
                    meaning::text_meets(q, of.of(v), sign, literals@.map_values(|x: (Literal, ByteSpan)| x.0), at),
                ),
    )]
    fn text_test(
        &self,
        of: &Subject,
        sign: Sign,
        literals: &[(Literal, ByteSpan)],
        at: ByteSpan,
    ) -> Predicate {
        if matches!(of.kind, Some(Kind::Time))
            || of.own && matches!(of.kind, Some(Kind::Number | Kind::Bool))
        {
            // "A number is not matched."
            return literal(self.s, false, at);
        }
        let mut texts = Vec::new();
        let mut long = false;
        for (value, below) in literals {
            let Literal::Text(text) = value else {
                return self.boxed_so("contains", Why::Unsupported, at);
            };
            long = long || matches!(sign, Sign::Matches(_)) && too_long(text);
            texts.push(self.text(text, *below));
        }
        if long {
            return self.boxed_so("matches", Why::Closed, at);
        }
        let test = Predicate::test(of.term.again(), self.op(sign), texts, Truth::False);
        put(self.s, test, at)
    }

    /// A comparison with literals.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v)]
                self.fits(q, w, here) && worth(w, of.term, here, v) ==> true_when(
                    w, r, here,
                    meaning::literal_meets(q, of.of(v), sign, literals@.map_values(|x: (Literal, ByteSpan)| x.0), at),
                ),
    )]
    fn with_literals(
        &self,
        of: &Subject,
        sign: Sign,
        literals: &[(Literal, ByteSpan)],
        at: ByteSpan,
    ) -> Predicate {
        let mut asks = false;
        for (literal, _) in literals {
            if written(literal).is_none() {
                return self.boxed_so("number", Why::Unsupported, at);
            }
            asks = asks || Self::asks_digits(of, sign, literal);
        }
        if matches!(
            sign,
            Sign::Contains(_) | Sign::Matches(_) | Sign::Prefix(_) | Sign::Suffix(_)
        ) {
            return self.text_test(of, sign, literals, at);
        }
        let strict = self.equals(of, sign, literals, false, at);
        if !asks {
            return strict;
        }
        let lenient = self.equals(of, sign, literals, true, at);
        self.either("number-against-text", strict, lenient, at)
    }

    /// A comparison with an expression, which has this value.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, value, here, u)]
                self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, value, here, u) ==> true_when(
                    w, r, here,
                    meaning::value_meets(q, of.of(v), sign, kind, u, at),
                ),
    )]
    fn with_value(
        &self,
        of: &Subject,
        sign: Sign,
        kind: Option<Kind>,
        value: Term,
        at: ByteSpan,
    ) -> Predicate {
        if matches!(sign, Sign::Matches(_)) {
            // The pattern of a field.
            return self.boxed_so("matches", Why::Unsupported, at);
        }
        let left = of.term.again();
        // Two times are compared as they are.
        let both_times = matches!(of.kind, Some(Kind::Time)) && matches!(kind, Some(Kind::Time));
        let (left, value) = if both_times {
            (left, value)
        } else {
            (
                self.computed(of.kind, left, at),
                self.computed(kind, value, at),
            )
        };
        let values = vec![value.again()];
        let test = Predicate::test(left.again(), self.op(sign), values, Truth::False);
        let test = put(self.s, test, at);
        if !matches!(sign, Sign::Eq | Sign::Ne) {
            return test;
        }
        // "Two absent ones are equal."
        let a_absent = self.absent(left, at);
        let b_absent = self.absent(value, at);
        let absent = both(self.s, a_absent, b_absent, at);
        let equal = any(self.s, vec![test, absent], at);
        if matches!(sign, Sign::Ne) {
            return not(self.s, equal, at);
        }
        equal
    }

    /// Whether a value is absent.
    fn absent(&self, of: Term, at: ByteSpan) -> Predicate {
        let is = present(self.s, of, at);
        not(self.s, is, at)
    }

    /// A comparison of a subject. `value` is what an expression has that it is with.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value, u: Value|
                #![trigger self.fits(q, w, here), worth(w, of.term, here, v), worth(w, *value, here, u)]
                self.fits(q, w, here) && worth(w, of.term, here, v) && worth(w, *value, here, u) ==> true_when(
                    w, r, here,
                    meaning::meets(q, of.of(v), sign, *with, u, at),
                ),
    )]
    pub fn meets(
        &self,
        of: &Subject,
        sign: Sign,
        with: &Against,
        value: &Term,
        at: ByteSpan,
    ) -> Predicate {
        let with = match with {
            Against::List(literals) => return self.with_literals(of, sign, literals, at),
            Against::Part(with) => with,
        };
        match &with.says {
            Says::Star => match sign {
                Sign::Eq => present(self.s, of.term.again(), at),
                Sign::Ne => self.boxed_so("!= *", Why::Closed, at),
                _ => self.boxed_so("*", Why::Unsupported, at),
            },
            Says::Literal(Literal::Null) => match sign {
                Sign::Ne => present(self.s, of.term.again(), at),
                Sign::Eq => self.boxed_so("== null", Why::Closed, at),
                _ => self.boxed_so("null", Why::Unsupported, at),
            },
            Says::Literal(one) => self.with_literals(of, sign, &[(one.clone(), with.at)], at),
            Says::Other(Form::Subquery) => self.boxed_so("subquery", Why::Unsupported, at),
            _ => self.with_value(of, sign, kind_of(with), value.again(), at),
        }
    }

    /// What SentinelOne finds with an operator that it does not read. `None` for one that
    /// it reads.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) ==> match (r, meaning::refused(q, sign, at)) {
                (Some(is), Some(so)) => true_when(w, is, here, so),
                (None, None) => true,
                _ => false,
            },
    )]
    pub fn refused(&self, sign: Sign, at: ByteSpan) -> Option<Predicate> {
        Some(match sign {
            Sign::Legacy | Sign::NotIn => literal(self.s, false, at),
            Sign::EqAnycase => self.boxed_so("=:anycase", Why::Closed, at),
            Sign::Not => self.boxed_so("not", Why::Closed, at),
            Sign::Modified => self.boxed_so("modifier", Why::Unsupported, at),
            _ => return None,
        })
    }

    /// A search that names no field: `message` contains the text.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures self.finds(r, |q: Asked| meaning::searched(q, word@)))]
    fn searched(&self, word: &str, at: ByteSpan) -> Predicate {
        let message = self.read("message", at);
        let op = Op::Contains(self.folding(false));
        let test = Predicate::test(message, op, vec![self.text(word, at)], Truth::False);
        put(self.s, test, at)
    }

    /// `$"…"`: `message` matches the text as written.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures self.finds(r, |q: Asked| meaning::pattern_found(q, pattern@, at)))]
    pub fn pattern(&self, pattern: &str, at: ByteSpan) -> Predicate {
        if too_long(pattern) {
            return self.boxed_so("matches", Why::Closed, at);
        }
        let message = self.read("message", at);
        let op = self.op(Sign::Matches(false));
        let test = Predicate::test(message, op, vec![self.text(pattern, at)], Truth::False);
        put(self.s, test, at)
    }

    /// A field or a literal that stands alone in a filter.
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures self.finds(r, |q: Asked| meaning::word_found(q, *of)))]
    pub fn word(&self, of: &Part) -> Predicate {
        let written = super::place::source(self.query, of.at);
        match &of.says {
            Says::Field(word) | Says::Literal(Literal::Text(word)) => self.searched(word, of.at),
            Says::Literal(Literal::Number(_)) => self.searched(written, of.at),
            _ => self.boxed_so(written, Why::Closed, of.at),
        }
    }
}
