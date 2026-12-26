//! Arithmetic, which gives `NaN` where a side is no number, `+` of texts, and the truth
//! of a value.
//!
//! What is proved: each gives what `meaning` says of the values it is given.
use opentide_core::ByteSpan;
use opentide_s1ql::reading::Math;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::kind::{Kind, Side};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
use crate::form::{Choice, Constant, Op, Predicate, Term};
use crate::placed::{any, both, literal, present, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
use crate::words::{As, Elements, Truth};

/// What arithmetic gives where there is no number. A module has no such number, and a
/// null is something else: `NaN` is there.
const NAN: &str = "NaN";

/// What dividing by zero gives.
const INFINITY: &str = "Infinity";

verus! {

/// Whether arithmetic reads two values alike: `NaN` as nothing, since what is made of
/// either is `NaN`.
pub open spec fn same_number(a: Value, b: Value) -> bool {
    opentide_semantics::number::operand(opentide_semantics::value::one(a))
        == opentide_semantics::number::operand(opentide_semantics::value::one(b))
}

/// The first of some values that is there.
pub open spec fn first_there(of: Seq<Value>) -> Value
    decreases of.len(),
{
    if of.len() == 0 {
        Value::Missing
    } else if !(of[0] is Missing) {
        of[0]
    } else {
        first_there(of.skip(1))
    }
}

/// Whether a term has a value that arithmetic reads as this one.
pub open spec fn numbered(w: World, of: Term, here: Scope, v: Value) -> bool {
    exists|u: Value| #[trigger] worth(w, of, here, u) && same_number(u, v)
}

} // verus!

#[verus_verify]
impl Lower<'_, '_> {
    /// An operand of arithmetic: missing where it is not known to be a number and is
    /// none.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, meaning::operand(kind, v)),
    )]
    fn operand(&self, kind: Option<Kind>, of: Term, at: ByteSpan) -> Term {
        if matches!(kind, Some(Kind::Number | Kind::Time)) {
            return of;
        }
        let shared = self.share(of, "$number", at);
        let read = term(self.s, Term::call("type_of", vec![shared.read.again()]), at);
        let kinds = vec![self.text("int", at), self.text("real", at)];
        let is = put(
            self.s,
            Predicate::test(read, Op::Eq(None), kinds, Truth::False),
            at,
        );
        let made = Term::choose(vec![(is, shared.read.again())], None);
        self.unshare(shared, term(self.s, made, at), at)
    }

    /// `NaN` where there is nothing.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, meaning::or_nan(v)),
    )]
    pub fn or_nan(&self, of: Term, at: ByteSpan) -> Term {
        let nan = self.text(NAN, at);
        term(self.s, Term::call("coalesce", vec![of, nan]), at)
    }

    /// Whether an operand of `+` is a text. `None` where it is known not to be one.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            side.kind != Some(Kind::Text),
        ensures
            r is None ==> forall|v: Value| !#[trigger] meaning::is_text(side, v),
            r matches Some(is) ==> forall|w: World, here: Scope, v: Value| #[trigger] worth(w, *of, here, v) ==> true_when(w, is, here, meaning::is_text(side, v)),
    )]
    fn is_text(&self, side: Side, of: &Term, at: ByteSpan) -> Option<Predicate> {
        if side.kind.is_some() {
            return None;
        }
        let read = term(self.s, Term::call("type_of", vec![of.again()]), at);
        let string = vec![self.text("string", at)];
        let is = Predicate::test(read, Op::Eq(None), string, Truth::False);
        let is = put(self.s, is, at);
        if !side.nan {
            return Some(is);
        }
        let none = vec![self.text(NAN, at), self.text(INFINITY, at)];
        let word = Predicate::test(of.again(), Op::Eq(None), none, Truth::False)
            .elements(Elements::Whole)
            .negated();
        Some(both(self.s, is, put(self.s, word, at), at))
    }

    /// Two texts put together.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, a, here, u), worth(w, b, here, v)]
                self.fits(q, w, here) && worth(w, a, here, u) && worth(w, b, here, v) ==> worth(w, r, here, meaning::joined(q, u, v)),
    )]
    fn joined(&self, a: Term, b: Term, at: ByteSpan) -> Term {
        let missing = Choice::open(&self.unknown("null-in-text"), "spread", "null");
        let made = Term::call("concat", vec![a, b]).with("missing", missing);
        term(self.s, made, at)
    }

    /// The function of an operator, of what two values are as numbers: missing where it is
    /// none, and where it divides by 0. Arithmetic reads either way alike, so an operand
    /// that is itself arithmetic is this.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        requires
            op is Plus ==> ka.kind == Some(Kind::Number) && kb.kind == Some(Kind::Number),
        ensures
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, a, here, u), numbered(w, b, here, v)]
                self.fits(q, w, here) && numbered(w, a, here, u) && numbered(w, b, here, v) ==> numbered(w, r, here, meaning::math(q, ka, u, op, kb, v)),
    )]
    pub fn computed_by(
        &self,
        ka: Side,
        a: Term,
        op: Math,
        kb: Side,
        b: Term,
        at: ByteSpan,
    ) -> Term {
        let (a, b) = (self.operand(ka.kind, a, at), self.operand(kb.kind, b, at));
        self.raw(a, op, b, at)
    }

    /// The function of an operator, of two operands.
    #[verus_verify(external_body)]
    fn raw(&self, a: Term, op: Math, b: Term, at: ByteSpan) -> Term {
        let made = match op {
            Math::Plus => Term::call("add", vec![a, b]),
            Math::Minus => Term::call("subtract", vec![a, b]),
            Math::Times => Term::call("multiply", vec![a, b]),
            Math::Over => Term::call("divide", vec![a, b]).with("result", "real"),
            Math::Rest => {
                // No page says which way a negative number divides.
                let result = Choice::open(&self.unknown("remainder-sign"), "truncate", "floor");
                Term::call("modulo", vec![a, b]).with("result", result)
            }
        };
        term(self.s, made, at)
    }

    /// `a op b`. `nonzero` says that `b` is known not to be 0.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            // `+` of what may be a text reads just that, and the rest reads what is the same
            // number.
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, a, here, u), numbered(w, b, here, v)]
                self.fits(q, w, here) && numbered(w, a, here, u) && numbered(w, b, here, v) && (nonzero ==> !meaning::is_zero(v))
                    && (op is Plus ==> ka.kind == Some(Kind::Number) && kb.kind == Some(Kind::Number)) ==> worth(w, r, here, meaning::math(q, ka, u, op, kb, v)),
            forall|q: Asked, w: World, here: Scope, u: Value, v: Value|
                #![trigger self.fits(q, w, here), worth(w, a, here, u), worth(w, b, here, v)]
                self.fits(q, w, here) && worth(w, a, here, u) && worth(w, b, here, v) && (nonzero ==> !meaning::is_zero(v)) ==> worth(w, r, here, meaning::math(q, ka, u, op, kb, v)),
    )]
    pub fn math(
        &self,
        ka: Side,
        a: Term,
        op: Math,
        kb: Side,
        b: Term,
        nonzero: bool,
        at: ByteSpan,
    ) -> Term {
        match op {
            Math::Plus => self.plus(ka, a, kb, b, at),
            Math::Over if !nonzero => self.over(ka, a, kb, b, at),
            _ => {
                let made = self.computed_by(ka, a, op, kb, b, at);
                self.or_nan(made, at)
            }
        }
    }

    /// `a + b`: the two put together where one is a text, else their sum.
    #[verus_verify(external_body)]
    fn plus(&self, ka: Side, a: Term, kb: Side, b: Term, at: ByteSpan) -> Term {
        if matches!(ka.kind, Some(Kind::Text)) || matches!(kb.kind, Some(Kind::Text)) {
            return self.joined(a, b, at);
        }
        if ka.kind.is_some() && kb.kind.is_some() {
            let made = self.computed_by(ka, a, Math::Plus, kb, b, at);
            return self.or_nan(made, at);
        }
        let a = self.share(a, "$left", at);
        let b = self.share(b, "$right", at);
        let text = match (self.is_text(ka, &a.read, at), self.is_text(kb, &b.read, at)) {
            (Some(one), Some(other)) => any(self.s, vec![one, other], at),
            (Some(one), None) | (None, Some(one)) => one,
            (None, None) => literal(self.s, false, at),
        };
        let joined = self.joined(a.read.again(), b.read.again(), at);
        let sum = self.computed_by(ka, a.read.again(), Math::Plus, kb, b.read.again(), at);
        let sum = self.or_nan(sum, at);
        let made = term(self.s, Term::choose(vec![(text, joined)], Some(sum)), at);
        let made = self.unshare(b, made, at);
        self.unshare(a, made, at)
    }

    /// `a / b`: the text `Infinity` where `b` is 0 and `a` a number.
    #[verus_verify(external_body)]
    fn over(&self, ka: Side, a: Term, kb: Side, b: Term, at: ByteSpan) -> Term {
        let a = self.operand(ka.kind, a, at);
        let b = self.operand(kb.kind, b, at);
        let a = self.share(a, "$left", at);
        let b = self.share(b, "$right", at);
        let zero = vec![self.constant(Constant::Int(0), at)];
        let zero = Predicate::test(b.read.again(), Op::Eq(None), zero, Truth::False);
        let zero = put(self.s, zero.converted(As::Number), at);
        let number = term(self.s, Term::call("abs", vec![a.read.again()]), at);
        let number = present(self.s, number, at);
        let infinity = Term::choose(vec![(number, self.text(INFINITY, at))], None);
        let infinity = term(self.s, infinity, at);
        let quotient = self.raw(a.read.again(), Math::Over, b.read.again(), at);
        let made = Term::choose(vec![(zero, infinity)], Some(quotient));
        let made = self.or_nan(term(self.s, made, at), at);
        let made = self.unshare(b, made, at);
        self.unshare(a, made, at)
    }

    /// `-x`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), numbered(w, of, here, v)]
                self.fits(q, w, here) && numbered(w, of, here, v) ==> worth(w, r, here, meaning::negative(q, kind, v)),
    )]
    pub fn negative(&self, kind: Option<Kind>, of: Term, at: ByteSpan) -> Term {
        let zero = self.constant(Constant::Int(0), at);
        let of = self.operand(kind, of, at);
        let made = self.raw(zero, Math::Minus, of, at);
        self.or_nan(made, at)
    }

    /// Whether a value is true: null, false, 0, an empty text and, where it may be one,
    /// `NaN` are not. A list of several values is none of these.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, meaning::truthy(nan, v)),
    )]
    pub fn truthy(&self, nan: bool, of: Term, at: ByteSpan) -> Predicate {
        self.none_of(true, nan, of, at)
    }

    /// Whether a value is there and is none of these: 0, false, and where asked for an
    /// empty text and `NaN`.
    #[verus_verify(external_body)]
    fn none_of(&self, empty: bool, nan: bool, of: Term, at: ByteSpan) -> Predicate {
        let mut falsy = Vec::new();
        if empty {
            falsy.push(self.text("", at));
        }
        falsy.push(self.constant(Constant::Int(0), at));
        falsy.push(self.constant(Constant::Bool(false), at));
        if nan {
            falsy.push(self.text(NAN, at));
        }
        let test = Predicate::test(of, Op::Eq(None), falsy, Truth::False)
            .elements(Elements::Whole)
            .negated();
        put(self.s, test, at)
    }

    /// `bool(x)`: whether an empty text is true the references differ on.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value|
                #![trigger self.fits(q, w, here), worth(w, of, here, v)]
                self.fits(q, w, here) && worth(w, of, here, v) ==> true_when(w, r, here, meaning::truthy_bool(q, nan, v)),
    )]
    pub fn truthy_bool(&self, nan: bool, of: Term, at: ByteSpan) -> Predicate {
        let strict = self.none_of(true, nan, of.again(), at);
        let loose = self.none_of(false, nan, of, at);
        self.either("empty-text-truth", strict, loose, at)
    }

    /// A value where it is true, else nothing.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, if meaning::truthy(nan, v) { v } else { Value::Missing }),
    )]
    pub fn if_true(&self, nan: bool, of: Term, at: ByteSpan) -> Term {
        let shared = self.share(of, "$value", at);
        let is = self.truthy(nan, shared.read.again(), at);
        let made = term(
            self.s,
            Term::choose(vec![(is, shared.read.again())], None),
            at,
        );
        self.unshare(shared, made, at)
    }

    /// A condition as a value.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, so: bool| #[trigger] true_when(w, of, here, so) ==> worth(w, r, here, Value::Bool(so)),
    )]
    pub fn bool(&self, of: Predicate, at: ByteSpan) -> Term {
        term(self.s, Term::bool(of), at)
    }

    /// The first of some that is there.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, vs: Seq<Value>| #[trigger] all_worth(w, of@, here, vs) ==> worth(w, r, here, first_there(vs)),
    )]
    pub fn first(&self, of: Vec<Term>, at: ByteSpan) -> Term {
        term(self.s, Term::call("coalesce", of), at)
    }

    /// One value where a condition holds, else another.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, so: bool, u: Value, v: Value|
                #![trigger true_when(w, when, here, so), worth(w, a, here, u), worth(w, b, here, v)]
                true_when(w, when, here, so) && worth(w, a, here, u) && worth(w, b, here, v) ==> worth(w, r, here, if so { u } else { v }),
    )]
    pub fn choose(&self, when: Predicate, a: Term, b: Term, at: ByteSpan) -> Term {
        term(self.s, Term::choose(vec![(when, a)], Some(b)), at)
    }

    /// What a value has under some keys, one after another.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r, here, meaning::under(w.env, v, keys@.map_values(|k: String| k@))),
    )]
    pub fn under(&self, of: Term, keys: &[String], at: ByteSpan) -> Term {
        let mut made = of;
        let mut i = 0;
        while i < keys.len() {
            let key = self.text(&keys[i], at);
            made = term(self.s, Term::call("get", vec![made, key]), at);
            i += 1;
        }
        made
    }
}
