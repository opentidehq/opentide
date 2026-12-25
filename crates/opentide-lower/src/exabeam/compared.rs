//! Comparisons, ranges and networks.
//!
//! What is proved: each test is true of a row exactly when `meaning` says that the
//! field has a value there.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::Sign;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, key, one};
use vstd::prelude::*;

use super::column::{Column, Holds};
use super::glyphs::{Scalar, is, lower};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, some_value, stands_as};
use super::numbers::{Bound, End, before_slash, end, is_ipv4, number};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::place::{asks_so, beside_one, each_worth, value_given};
use crate::form::{Op, Predicate, Term, Why};
use crate::placed::{both, literal};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, true_when, worth};
use crate::words::As;
#[cfg(verus_keep_ghost)]
use crate::words::Case;

verus! {

/// A test of this operator, letter case and conversion, with nothing else said.
pub open spec fn asked(op: means::Op, case: means::Choice<Case>, to: Option<As>) -> means::Test {
    means::Test {
        test: means::Term::Now,
        op,
        values: Seq::empty(),
        matches: means::Choice::Set(opentide_semantics::words::Quantor::Any),
        case,
        convert: match to {
            Some(to) => Some(means::Choice::Set(to)),
            None => None,
        },
        elements: means::Choice::Set(opentide_semantics::words::Elements::Any),
        negated: means::Choice::Set(false),
        missing: means::Choice::Set(opentide_semantics::truth::Truth::False),
        both_missing: means::Choice::Set(opentide_semantics::truth::Truth::False),
    }
}

/// Beside one value is beside that one.
pub proof fn lemma_beside_single(w: World, p: means::Test, v: Value, of: Value)
    ensures
        beside_one(w, p, v, seq![of]) == (compare(w.env, w.module.tokenizers, p, v, of) is True),
{
    assert(seq![of][0] == of);
}

/// A list of one has the key of its element.
proof fn lemma_key_one(v: Value)
    ensures
        key(one(v)) == key(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_key_one(items[0]);
        }
    }
}

/// The operator of a comparison.
spec fn ordering(sign: Sign) -> means::Op {
    match sign {
        Sign::Gt => means::Op::Gt,
        Sign::Ge => means::Op::Ge,
        Sign::Lt => means::Op::Lt,
        _ => means::Op::Le,
    }
}

/// A comparison of a module says how a value stands to a bound.
proof fn lemma_stands(w: World, sign: Sign, to: As, v: Value, bound: Value)
    requires
        sign is Gt || sign is Ge || sign is Lt || sign is Le,
    ensures
        compare(
            w.env,
            w.module.tokenizers,
            asked(ordering(sign), means::Choice::Set(Case::Exact), Some(to)),
            v,
            bound,
        ) is True == stands_as(to, sign, v, bound),
{
    opentide_semantics::value::lemma_one_is_settled(v);
    opentide_semantics::value::lemma_one_is_settled(bound);
    let p = asked(ordering(sign), means::Choice::Set(Case::Exact), Some(to));
    if let Some((a, b)) = opentide_semantics::test::converted(Some(to), one(v), one(bound)) {
        lemma_key_one(a);
        lemma_key_one(b);
        assert(key(opentide_semantics::test::folded(Case::Exact, a)) == key(a));
        assert(key(opentide_semantics::test::folded(Case::Exact, b)) == key(b));
    }
}

/// Whether the two ends of a range give a range: not both open, and not of two
/// types.
spec fn clash_of(low: meaning::End, high: meaning::End) -> bool {
    (low is Open && high is Open) || (low is At && high is At && low->At_0 != high->At_0)
}

} // verus!

/// The operator of a query as a box is named.
#[verus_spec(r => ensures r@ == meaning::sign_text(sign))]
fn sign_name(sign: Sign) -> &'static str {
    match sign {
        Sign::Loose => ":",
        Sign::Exact => "==",
        Sign::Unequal => "!=",
        Sign::Gt => ">",
        Sign::Ge => ">=",
        Sign::Lt => "<",
        Sign::Le => "<=",
    }
}

/// Whether two ends are read as the same type.
#[verus_spec(r => ensures r == (a == b))]
fn same_type(a: As, b: As) -> bool {
    matches!(
        (a, b),
        (As::Number, As::Number)
            | (As::Str, As::Str)
            | (As::Bool, As::Bool)
            | (As::Time, As::Time)
            | (As::Ip, As::Ip)
            | (As::Auto, As::Auto)
    )
}

/// Whether two ends give no range.
#[verus_spec(r => ensures r == clash_of(low.means(), high.means()))]
fn clash(low: &End, high: &End) -> bool {
    match (low, high) {
        (End::Open, End::Open) => true,
        (End::At(low, _), End::At(high, _)) => !same_type(*low, *high),
        _ => false,
    }
}

/// The value a bound of a range is, as a term.
#[verus_spec(r =>
    requires
        !(of is Given),
    ensures
        forall|w: World, s: Scope| #[trigger] worth(w, r, s, of.means(Value::Missing)),
        !(one(of.means(Value::Missing)) is List),
)]
fn bound_term(of: &Bound) -> Term {
    match of {
        Bound::Number(n) => {
            let constant = n.constant();
            let r = Term::constant(constant);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, of.means(Value::Missing)) by {
                    lemma_constant_worth(w, constant, r, s);
                }
            }
            r
        }
        Bound::Time(at) => {
            let constant = crate::form::Constant::Time(*at);
            let r = Term::constant(constant);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, of.means(Value::Missing)) by {
                    lemma_constant_worth(w, constant, r, s);
                }
            }
            r
        }
        Bound::Text(text) => {
            let r = Term::text(text);
            proof! {
                assert forall|w: World, s: Scope| #[trigger] worth(w, r, s, of.means(Value::Missing)) by {
                    lemma_text_worth(w, r, s, text@);
                }
            }
            r
        }
        // Ruled out by what the function requires.
        Bound::Given => Term::text(""),
    }
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A test of a field against one value, true of what `is` says wherever the
    /// comparison of the test says it.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, p: means::Test, bound: Value, is: spec_fn(Value) -> bool|
                #![trigger self.fits(q, w, s), worth(w, value, s, bound), asks_so(p, op, to), some_value(q, of.means(), is)]
                self.fits(q, w, s) && worth(w, value, s, bound) && !(one(bound) is List) && asks_so(p, op, to)
                    && (forall|v: Value| (#[trigger] compare(w.env, w.module.tokenizers, p, v, bound) is True) == is(v))
                    ==> true_when(w, r, s, some_value(q, of.means(), is)),
    )]
    pub(super) fn against(
        &self,
        of: &Column,
        op: Op,
        to: Option<As>,
        value: Term,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost (made, asks) = (value, op); }
        let values = vec![value];
        proof_decl! { let ghost given = values@; }
        let r = self.test(of, op, to, values, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, p: means::Test, bound: Value, is: spec_fn(Value) -> bool|
                #![trigger self.fits(q, w, s), worth(w, made, s, bound), asks_so(p, asks, to), some_value(q, of.means(), is)]
                self.fits(q, w, s) && worth(w, made, s, bound) && !(one(bound) is List) && asks_so(p, asks, to)
                    && (forall|v: Value| (#[trigger] compare(w.env, w.module.tokenizers, p, v, bound) is True) == is(v))
                implies true_when(w, r, s, some_value(q, of.means(), is)) by {
                let vs = seq![bound];
                assert(given[0] == made);
                assert(each_worth(w, given, s, vs));
                let so = |v: Value| beside_one(w, p, v, vs);
                assert forall|v: Value| #[trigger] so(v) == is(v) by {
                    lemma_beside_single(w, p, v, bound);
                }
                assert(so =~= is);
            }
        }
        r
    }

    /// Whether a value of a field stands so to a bound.
    #[verus_spec(r =>
        requires
            sign is Gt || sign is Ge || sign is Lt || sign is Le,
        ensures
            forall|q: Asked, w: World, s: Scope, bound: Value|
                #![trigger self.fits(q, w, s), worth(w, value, s, bound)]
                self.fits(q, w, s) && worth(w, value, s, bound) && !(one(bound) is List)
                    ==> true_when(w, r, s, some_value(q, of.means(), |v: Value| stands_as(to, sign, v, bound))),
    )]
    fn stands(&self, of: &Column, sign: Sign, to: As, value: Term, at: ByteSpan) -> Predicate {
        let op = match sign {
            Sign::Gt => Op::Gt,
            Sign::Ge => Op::Ge,
            Sign::Lt => Op::Lt,
            _ => Op::Le,
        };
        proof_decl! { let ghost (made, asks) = (value, op); }
        let r = self.against(of, op, Some(to), value, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, bound: Value|
                #![trigger self.fits(q, w, s), worth(w, made, s, bound)]
                self.fits(q, w, s) && worth(w, made, s, bound) && !(one(bound) is List)
                implies true_when(w, r, s, some_value(q, of.means(), |v: Value| stands_as(to, sign, v, bound))) by {
                let p = asked(ordering(sign), means::Choice::Set(Case::Exact), Some(to));
                assert(asks_so(p, asks, Some(to)));
                let is = |v: Value| stands_as(to, sign, v, bound);
                assert forall|v: Value| (#[trigger] compare(w.env, w.module.tokenizers, p, v, bound) is True) == is(v) by {
                    lemma_stands(w, sign, to, v, bound);
                }
                assert(true_when(w, r, s, some_value(q, of.means(), is)));
            }
        }
        r
    }

    /// Whether the `FOREACH` around the filter is one of this name.
    #[verus_spec(r =>
        ensures
            r == (self.each matches Some(field) && meaning::lower(field@) == meaning::lower(name@)),
    )]
    fn loops_over(&self, name: &str) -> bool {
        match self.each {
            Some(field) => {
                let small = lower(name);
                is(field, &small)
            }
            None => false,
        }
    }

    /// `field:>5`.
    #[verus_spec(r =>
        requires
            sign is Gt || sign is Ge || sign is Lt || sign is Le,
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_compared(q, of.means(), sign, value@, at)),
    )]
    pub fn comparison(&self, of: &Column, sign: Sign, value: &str, at: ByteSpan) -> Predicate {
        let written = Scalar::read(value);
        // A bound of a time is milliseconds or a date, and of any other a number.
        let time = matches!(of.holds, Holds::Time);
        if let Some(name) = written.parameter() {
            if !time && self.loops_over(&name) {
                let given = self.given(at);
                proof_decl! { let ghost made = given; }
                let r = self.stands(of, sign, As::Number, given, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::is_compared(q, of.means(), sign, value@, at)) by {
                        assert(worth(w, made, s, value_given(q)));
                        assert(meaning::given(q, name@) == Some(value_given(q)));
                    }
                }
                return r;
            }
        } else if time {
            if let Some(End::At(As::Time, bound)) = end(of.holds, &written) {
                let value_of_it = bound_term(&bound);
                proof_decl! { let ghost made = value_of_it; }
                let r = self.stands(of, sign, As::Time, value_of_it, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::is_compared(q, of.means(), sign, value@, at)) by {
                        assert(of.means().holds == of.holds);
                        assert(meaning::end_of(of.means(), written.token@) == Some(meaning::End::At(As::Time, bound.means(Value::Missing))));
                        assert(worth(w, made, s, bound.means(Value::Missing)));
                    }
                }
                return r;
            }
        } else if let Some(n) = number(&written.text) {
            let constant = n.constant();
            let value_of_it = Term::constant(constant);
            proof_decl! { let ghost made = value_of_it; }
            let r = self.stands(of, sign, As::Number, value_of_it, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::is_compared(q, of.means(), sign, value@, at)) by {
                    lemma_constant_worth(w, constant, made, s);
                    assert(worth(w, made, s, n.means()));
                }
            }
            return r;
        }
        let r = self.boxed(sign_name(sign), Why::Unsupported, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::is_compared(q, of.means(), sign, value@, at)) by {
                assert(of.means().holds == of.holds);
            }
        }
        r
    }

    /// Whether a field is on one side of an end that is a value.
    #[verus_spec(r =>
        requires
            sign is Gt || sign is Ge || sign is Lt || sign is Le,
            !(bound is Given),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                ==> true_when(w, r, s, meaning::is_beside(q, of.means(), sign, meaning::End::At(to, bound.means(Value::Missing)))),
    )]
    fn beside_end(
        &self,
        of: &Column,
        sign: Sign,
        to: As,
        bound: &Bound,
        at: ByteSpan,
    ) -> Predicate {
        let value = bound_term(bound);
        proof_decl! { let ghost made = value; }
        let r = self.stands(of, sign, to, value, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                implies true_when(w, r, s, meaning::is_beside(q, of.means(), sign, meaning::End::At(to, bound.means(Value::Missing)))) by {
                assert(worth(w, made, s, bound.means(Value::Missing)));
            }
        }
        r
    }

    /// Between two ends, with or without them.
    #[verus_spec(r =>
        requires
            low.known(),
            high.known(),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                ==> true_when(w, r, s,
                    meaning::is_beside(q, of.means(), if without { Sign::Gt } else { Sign::Ge }, low.means())
                        && meaning::is_beside(q, of.means(), if without { Sign::Lt } else { Sign::Le }, high.means())),
    )]
    fn between(
        &self,
        of: &Column,
        low: &End,
        high: &End,
        without: bool,
        at: ByteSpan,
    ) -> Predicate {
        let (above, below) = if without {
            (Sign::Gt, Sign::Lt)
        } else {
            (Sign::Ge, Sign::Le)
        };
        match (low, high) {
            (End::At(low_as, low_bound), End::At(high_as, high_bound)) => {
                let first = self.beside_end(of, above, *low_as, low_bound, at);
                let second = self.beside_end(of, below, *high_as, high_bound, at);
                proof_decl! { let ghost (a, b) = (first, second); }
                let r = both(self.s, first, second, at);
                proof! {
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                        implies true_when(w, r, s, meaning::is_beside(q, of.means(), above, low.means())
                            && meaning::is_beside(q, of.means(), below, high.means())) by {
                        let x = meaning::is_beside(q, of.means(), above, low.means());
                        let y = meaning::is_beside(q, of.means(), below, high.means());
                        assert(true_when(w, a, s, x));
                        assert(true_when(w, b, s, y));
                    }
                }
                r
            }
            (End::At(to, bound), End::Open) => self.beside_end(of, above, *to, bound, at),
            (End::Open, End::At(to, bound)) => self.beside_end(of, below, *to, bound, at),
            (End::Open, End::Open) => literal(self.s, true, at),
        }
    }

    /// `field:[a TO b]`, and `field:[a]` for a block.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::is_in_range(q, of.means(), open, close, bounds@, at)),
    )]
    pub fn range(
        &self,
        of: &Column,
        open: bool,
        close: bool,
        bounds: &[String],
        at: ByteSpan,
    ) -> Predicate {
        if bounds.len() == 1 && !open && !close {
            return self.network(of, &bounds[0], at);
        }
        if bounds.len() != 2 || open != close {
            return self.boxed("range", Why::Unsupported, at);
        }
        let low = Scalar::read(&bounds[0]);
        let high = Scalar::read(&bounds[1]);
        let (first, second) = (end(of.holds, &low), end(of.holds, &high));
        proof! {
            assert(of.means().holds == of.holds);
            assert(meaning::end_of(of.means(), low.token@) == (match first { Some(end) => Some(end.means()), None => None }));
            assert(meaning::end_of(of.means(), high.token@) == (match second { Some(end) => Some(end.means()), None => None }));
        }
        let (Some(low), Some(high)) = (first, second) else {
            return self.boxed("range", Why::Unsupported, at);
        };
        if clash(&low, &high) {
            return self.boxed("range", Why::Unsupported, at);
        }
        if !open {
            return self.between(of, &low, &high, false, at);
        }
        // The text of the guide has braces leave the ends out, and its table has
        // them keep them.
        let without = self.between(of, &low, &high, true, at);
        let with = self.between(of, &low, &high, false, at);
        proof_decl! { let ghost (a, b) = (without, with); }
        let r = self.either("braces", without, with, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s)
                implies true_when(w, r, s, meaning::is_in_range(q, of.means(), open, close, bounds@, at)) by {
                let x = meaning::is_beside(q, of.means(), Sign::Gt, low.means()) && meaning::is_beside(q, of.means(), Sign::Lt, high.means());
                let y = meaning::is_beside(q, of.means(), Sign::Ge, low.means()) && meaning::is_beside(q, of.means(), Sign::Le, high.means());
                assert(true_when(w, a, s, x));
                assert(true_when(w, b, s, y));
            }
        }
        r
    }

    /// `field:[a]`: whether a value is in a block of IPv4.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, {
                let block = meaning::text_of(written@);
                if meaning::before_slash(block) is Some && meaning::is_ipv4(meaning::before_slash(block)->0) {
                    some_value(q, of.means(), |v: Value| opentide_semantics::test::in_network(one(v), Value::Str(block)) is True)
                } else {
                    meaning::unsaid(q, "CIDR"@, at)
                }
            }),
    )]
    fn network(&self, of: &Column, written: &str, at: ByteSpan) -> Predicate {
        let block = Scalar::read(written);
        let v4 = match before_slash(&block.text) {
            Some(address) => is_ipv4(&address),
            None => false,
        };
        if !v4 {
            return self.boxed("CIDR", Why::Unsupported, at);
        }
        let value = Term::text(&block.text);
        let op = Op::Cidr;
        proof_decl! { let ghost (made, asks) = (value, op); }
        let r = self.against(of, op, None, value, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s,
                some_value(q, of.means(), |v: Value| opentide_semantics::test::in_network(one(v), Value::Str(block.text@)) is True)) by {
                lemma_text_worth(w, made, s, block.text@);
                let p = asked(means::Op::Cidr, means::Choice::Set(Case::Exact), None);
                assert(asks_so(p, asks, None));
                let bound = Value::Str(block.text@);
                let is = |v: Value| opentide_semantics::test::in_network(one(v), Value::Str(block.text@)) is True;
                assert forall|v: Value| (#[trigger] compare(w.env, w.module.tokenizers, p, v, bound) is True) == is(v) by {
                    opentide_semantics::value::lemma_one_is_settled(v);
                }
                assert(true_when(w, r, s, some_value(q, of.means(), is)));
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use opentide_exabeam::reading::Sign;

    use super::{clash, sign_name};
    use crate::exabeam::numbers::{Bound, End};
    use crate::words::As;

    #[test]
    fn a_box_is_named_as_the_query_writes_the_operator() {
        for (sign, name) in [
            (Sign::Gt, ">"),
            (Sign::Ge, ">="),
            (Sign::Lt, "<"),
            (Sign::Le, "<="),
        ] {
            assert_eq!(sign_name(sign), name);
        }
    }

    #[test]
    fn two_open_ends_or_two_types_give_no_range() {
        let at = |to| End::At(to, Bound::Text("x".to_owned()));
        for (low, high, clashes) in [
            (End::Open, End::Open, true),
            (at(As::Ip), at(As::Time), true),
            (at(As::Ip), at(As::Ip), false),
            (End::Open, at(As::Number), false),
            (at(As::Time), End::Open, false),
        ] {
            assert_eq!(clash(&low, &high), clashes);
        }
    }
}
