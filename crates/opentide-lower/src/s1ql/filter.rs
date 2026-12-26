//! A whole filter: the connectives, and the value of each expression.
//!
//! What is proved: a filter is true of an event exactly when `meaning` says so.
use opentide_s1ql::reading::{Against, Form, Literal, Math, Part, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
use vstd::prelude::*;

use super::compared::Subject;
use super::kind::{Kind, is_condition, kind_of, maybe_nan, number, plain, side, written};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::numbers::numbered;
use super::place::Lower;
use crate::form::{Constant, Predicate, Term, Why};
use crate::placed::{all, any, not, term};

/// Whether a divisor is a number other than 0, as written.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r ==> forall|q: Asked| !meaning::is_zero(#[trigger] meaning::made(q, *of)),
)]
fn is_nonzero(of: &Part) -> bool {
    match &of.says {
        Says::Literal(Literal::Number(digits)) => match number(digits) {
            Some(Constant::Int(n)) => n != 0,
            Some(Constant::Real(x)) => x != 0.0,
            _ => false,
        },
        _ => false,
    }
}

/// The name of the box of a form that a module does not say.
#[verus_spec(r => ensures r@ == meaning::form_name(of))]
const fn form_name(of: Form) -> &'static str {
    match of {
        Form::Deep => "nesting",
        Form::Each => "any",
        Form::Lambda => "func",
        Form::Subquery => "subquery",
        Form::Where => "where",
        Form::Method => "method",
        Form::Broken => "expression",
    }
}

#[verus_verify]
impl Lower<'_, '_> {
    /// The value of an expression, a time being one.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            self.gives(r, |q: Asked| meaning::kept(q, *of)),
        decreases *of, 3nat, 0nat,
    )]
    fn kept(&self, of: &Part) -> Term {
        let condition = match &of.says {
            Says::Any(parts) => {
                let mut every = true;
                let mut i = 0;
                while every && i < parts.len() {
                    every = is_condition(&parts[i]);
                    i += 1;
                }
                every
            }
            _ => is_condition(of),
        };
        if condition {
            self.bool(self.holds(of, false), of.at)
        } else {
            self.made(of)
        }
    }

    /// The value of an expression that is computed with.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            self.gives(r, |q: Asked| meaning::value(q, *of)),
        decreases *of, 4nat, 0nat,
    )]
    fn value(&self, of: &Part) -> Term {
        let kept = self.kept(of);
        self.computed(kind_of(of), kept, of.at)
    }

    /// An operand of arithmetic: one that is arithmetic itself is missing where it is no
    /// number, since that is what a number is made of here.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) ==> numbered(w, r, here, meaning::value(q, *of)),
        decreases *of, 5nat, 0nat,
    )]
    fn number(&self, of: &Part) -> Term {
        match &of.says {
            Says::Math(a, op, b) if matches!(kind_of(of), Some(Kind::Number)) => {
                let (ka, kb) = (side(a), side(b));
                let (a, b) = (self.number(a), self.number(b));
                self.computed_by(ka, a, *op, kb, b, of.at)
            }
            _ => self.value(of),
        }
    }

    /// The value of an expression that is no condition by itself.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            self.gives(r, |q: Asked| meaning::made(q, *of)),
        decreases *of, 1nat, 0nat,
    )]
    fn made(&self, of: &Part) -> Term {
        let at = of.at;
        match &of.says {
            Says::Any(parts) => self.first_true(parts.as_slice(), of),
            Says::Minus(of) => {
                let made = self.number(of);
                self.negative(plain(kind_of(of)), made, at)
            }
            Says::Math(a, op, b) => {
                let (ka, kb) = (side(a), side(b));
                // `+` reads a text too.
                let sum = matches!(op, Math::Plus) && !matches!(kind_of(of), Some(Kind::Number));
                let nonzero = is_nonzero(b);
                let (a, b) = if sum {
                    (self.value(a), self.value(b))
                } else {
                    (self.number(a), self.number(b))
                };
                self.math(ka, a, *op, kb, b, nonzero, at)
            }
            Says::Choose(when, a, b) => {
                let when = self.holds(when, false);
                let (a, b) = (self.value(a), self.value(b));
                self.choose(when, a, b, at)
            }
            Says::Call(f, name, args) => {
                let terms = self.values(args.as_slice());
                let time = if args.len() == 2 {
                    self.kept(&args[0])
                } else {
                    self.read("timestamp", at)
                };
                self.call(*f, name, args.as_slice(), terms, time, at)
            }
            Says::Path(of, keys) => {
                let made = self.value(of);
                self.under(made, keys.as_slice(), at)
            }
            Says::Field(name) => self.read(name, at),
            Says::Literal(of) => match written(of) {
                Some(of) => self.constant(of, at),
                None => self.boxed("number", Why::Unsupported, at),
            },
            Says::Star => self.boxed("*", Why::Closed, at),
            Says::Each(..) => self.boxed("any", Why::Closed, at),
            Says::Shortcut | Says::Refused => {
                self.boxed(super::place::source(self.query, at), Why::Closed, at)
            }
            Says::Other(form) => self.boxed(form_name(*form), Why::Unsupported, at),
            // A condition, which `kept` does not ask for.
            Says::All(_) | Says::Not(_) | Says::Compare(..) | Says::Pattern(_) => {
                self.constant(Constant::Missing, at)
            }
        }
    }

    /// `a || b` as a value: the first that is true, else the last.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Any(them) && them@ == parts@,
        ensures
            self.gives(r, |q: Asked| meaning::first_true(q, *of, 0)),
        decreases *of, 0nat, 0nat,
    )]
    fn first_true(&self, parts: &[Part], of: &Part) -> Term {
        let mut values = Vec::new();
        let mut i = 0;
        while i < parts.len() {
            let part = &parts[i];
            let value = self.value(part);
            values.push(if i + 1 == parts.len() {
                value
            } else {
                self.if_true(maybe_nan(part), value, part.at)
            });
            i += 1;
        }
        self.first(values, of.at)
    }

    /// The values of some expressions.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r.len() == of.len(),
            forall|i: int| 0 <= i < of.len() ==> self.gives(#[trigger] r[i], |q: Asked| meaning::value(q, of[i])),
    )]
    fn values(&self, of: &[Part]) -> Vec<Term> {
        let mut made = Vec::new();
        let mut i = 0;
        while i < of.len() {
            made.push(self.value(&of[i]));
            i += 1;
        }
        made
    }

    /// Whether an event meets each of some parts.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r.len() == parts.len(),
            forall|i: int| 0 <= i < parts.len() ==> self.finds(#[trigger] r[i], |q: Asked| meaning::holds(q, parts[i], alone)),
    )]
    fn each(&self, parts: &[Part], alone: bool) -> Vec<Predicate> {
        let mut made = Vec::new();
        let mut i = 0;
        while i < parts.len() {
            made.push(self.holds(&parts[i], alone));
            i += 1;
        }
        made
    }

    /// Whether an event meets an expression. `alone` says whether a field or a literal
    /// by itself is a search.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            self.finds(r, |q: Asked| meaning::holds(q, *of, alone)),
        decreases *of, 2nat, 0nat,
    )]
    pub fn holds(&self, of: &Part, alone: bool) -> Predicate {
        let at = of.at;
        match &of.says {
            Says::All(parts) => all(self.s, self.each(parts.as_slice(), alone), at),
            Says::Any(parts) => any(self.s, self.each(parts.as_slice(), alone), at),
            Says::Not(of) => not(self.s, self.holds(of, alone), at),
            Says::Compare(left, sign, with) => self.compared(left, *sign, with, of),
            Says::Pattern(pattern) => self.pattern(pattern, at),
            Says::Star | Says::Each(..) | Says::Shortcut | Says::Other(_) => {
                let made = self.made(of);
                self.so(made, at)
            }
            _ => {
                if alone && matches!(of.says, Says::Field(_) | Says::Literal(_) | Says::Refused) {
                    return self.word(of);
                }
                // A function that is a test is true where its test is.
                if let Says::Call(f, _, args) = &of.says
                    && let Some(is) = self.tested(*f, args, &self.values(args.as_slice()), at)
                {
                    return is;
                }
                let made = self.made(of);
                let value = self.computed(kind_of(of), made, at);
                self.truthy(maybe_nan(of), value, at)
            }
        }
    }

    /// A comparison.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            of.says matches Says::Compare(a, s, b) && *a == *left && s == sign && b == *with,
        ensures
            self.finds(r, |q: Asked| meaning::holds(q, *of, false)),
    )]
    fn compared(&self, left: &Part, sign: Sign, with: &Against, of: &Part) -> Predicate {
        let at = of.at;
        if let Some(found) = self.refused(sign, at) {
            return found;
        }
        let value = match with {
            Against::Part(with) => self.kept(with),
            Against::List(_) => self.constant(Constant::Missing, at),
        };
        match &left.says {
            Says::Each(every, fields) => {
                let mut made = Vec::new();
                let mut i = 0;
                while i < fields.len() {
                    let of = self.subject(&fields[i]);
                    made.push(self.meets(&of, sign, with, &value, at));
                    i += 1;
                }
                if *every {
                    all(self.s, made, at)
                } else {
                    any(self.s, made, at)
                }
            }
            Says::Shortcut => {
                self.boxed_so(super::place::source(self.query, left.at), Why::Closed, at)
            }
            Says::Star => {
                if !matches!(sign, Sign::Contains(_) | Sign::Matches(_)) {
                    return self.boxed_so("*", Why::Closed, at);
                }
                let of = Subject {
                    term: term(self.s, Term::row(), left.at),
                    kind: None,
                    own: false,
                };
                self.meets(&of, sign, with, &value, at)
            }
            _ => self.meets(&self.subject(left), sign, with, &value, at),
        }
    }

    /// What a comparison is of.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            self.gives(r.term, |q: Asked| meaning::kept(q, *of)),
            r.kind == meaning::kind_of(*of),
            r.own == (of.says is Field),
    )]
    fn subject(&self, of: &Part) -> Subject {
        Subject {
            term: self.kept(of),
            kind: kind_of(of),
            own: matches!(of.says, Says::Field(_)),
        }
    }
}
