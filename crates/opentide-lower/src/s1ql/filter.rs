//! A whole filter: the connectives, and the value of each expression.
//!
//! What is proved: a filter is true of an event exactly when `meaning` says so, and each
//! of its expressions has the value that `meaning` gives it.
use opentide_core::ByteSpan;
use opentide_s1ql::reading::{Against, Form, Function, Literal, Math, Over, Part, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, key, listed, two_to};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

use super::calls::characters;
use super::compared::Subject;
use super::kind::{Kind, is_condition, kind_of, maybe_nan, number, plain, side, written};
#[cfg(verus_keep_ghost)]
use super::lists::{answered, filtered, lasting};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::numbers::{first_there, lemma_gives_throughout, numbered, throughout};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::place::{asked_of, hidden};
#[cfg(verus_keep_ghost)]
use super::shared::inner;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, over_each};
use crate::form::{Constant, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::placed::each_when;
use crate::placed::{all, any, not, term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, lemma_row_gives, true_when, worth};

verus! {

/// Where an element is given a name that a query can write, what is asked with it fits
/// the scope of that element.
proof fn lemma_fits_element(
    lower: Lower<'_, '_>,
    q: Asked,
    w: World,
    here: Scope,
    at: Scope,
    n: nat,
    name: Seq<char>,
    v: Value,
)
    requires
        lower.fits(q, w, here),
        alike(at, here),
        !hidden(name),
    ensures
        lower.fits(meaning::with(q, name, v), w, at.element(n, name, v)),
{
    let more = meaning::with(q, name, v);
    let there = at.element(n, name, v);
    assert(asked_of(more.elements, there.elements)) by {
        assert forall|k: Seq<char>| #[trigger]
            more.elements.contains_key(k) <==> there.elements.contains_key(k) && !hidden(k) by {
            if k != name {
                assert(q.elements.contains_key(k) <==> here.elements.contains_key(k) && !hidden(k));
            }
        }
        assert forall|k: Seq<char>| #[trigger]
            more.elements.contains_key(k) implies more.elements[k] == there.elements[k] by {
            if k != name {
                assert(q.elements.contains_key(k));
            }
        }
    }
}

/// The first elements, as the function makes each.
#[verifier::spinoff_prover]
proof fn lemma_made_of_each(
    q: Asked,
    all: Seq<Value>,
    name: Seq<char>,
    asked: Part,
    f: spec_fn(Value) -> Value,
    first: nat,
)
    requires
        first <= all.len(),
        forall|e: Value| #[trigger] f(e) == meaning::value(meaning::with(q, name, e), asked),
    ensures
        meaning::made_of_each(q, asked, name, all, first) =~= all.take(first as int).map_values(f),
    decreases first,
{
    hide(meaning::computed);
    hide(meaning::kind_of);
    hide(meaning::called);
    hide(meaning::math);
    hide(meaning::negative);
    hide(meaning::written);
    hide(meaning::under);
    hide(meaning::read_column);
    hide(meaning::element);
    hide(meaning::side);
    hide(meaning::form_name);
    hide(meaning::unsaid);
    hide(meaning::unsaid_so);
    hide(meaning::meets_one);
    hide(meaning::tested);
    hide(meaning::meets);
    if first > 0 {
        let last = (first - 1) as nat;
        lemma_made_of_each(q, all, name, asked, f, last);
        assert(all.take(first as int).map_values(f) =~= all.take(last as int).map_values(f).push(
            f(all[last as int]),
        ));
        assert(f(all[first - 1]) == meaning::value(meaning::with(q, name, all[first - 1]), asked));
    }
}

/// The first elements, as the condition holds for each.
#[verifier::spinoff_prover]
proof fn lemma_said_of_each(
    q: Asked,
    all: Seq<Value>,
    name: Seq<char>,
    asked: Part,
    hold: spec_fn(Value) -> bool,
    first: nat,
)
    requires
        first <= all.len(),
        forall|e: Value| #[trigger]
            hold(e) == meaning::holds(meaning::with(q, name, e), asked, false),
    ensures
        meaning::said_of_each(q, asked, name, all, first) =~= Seq::new(
            first,
            |i: int| Value::Bool(hold(all[i])),
        ),
    decreases first,
{
    hide(meaning::computed);
    hide(meaning::kind_of);
    hide(meaning::called);
    hide(meaning::math);
    hide(meaning::negative);
    hide(meaning::written);
    hide(meaning::under);
    hide(meaning::read_column);
    hide(meaning::element);
    hide(meaning::side);
    hide(meaning::form_name);
    hide(meaning::unsaid);
    hide(meaning::unsaid_so);
    hide(meaning::meets_one);
    hide(meaning::tested);
    hide(meaning::meets);
    if first > 0 {
        let last = (first - 1) as nat;
        lemma_said_of_each(q, all, name, asked, hold, last);
        assert(Seq::new(first, |i: int| Value::Bool(hold(all[i]))) =~= Seq::new(
            last,
            |i: int| Value::Bool(hold(all[i])),
        ).push(Value::Bool(hold(all[last as int]))));
        assert(hold(all[first - 1]) == meaning::holds(
            meaning::with(q, name, all[first - 1]),
            asked,
            false,
        ));
    }
}

/// A function of one element over a list is what `meaning` says of the list's value.
proof fn lemma_over(q: Asked, of: Part)
    requires
        of.says matches Says::Over(_, _, n, _) && !hidden(n@),
    ensures
        of.says matches Says::Over(d, l, n, a) && meaning::made(q, of) == meaning::over_all(
            q,
            *a,
            n@,
            d,
            meaning::value(q, *l),
            of.at,
        ),
{
    hide(meaning::computed);
    hide(meaning::kind_of);
    hide(meaning::called);
    hide(meaning::math);
    hide(meaning::negative);
    hide(meaning::written);
    hide(meaning::under);
    hide(meaning::read_column);
    hide(meaning::element);
    hide(meaning::side);
    hide(meaning::form_name);
    hide(meaning::unsaid);
    hide(meaning::unsaid_so);
    hide(meaning::meets_one);
    hide(meaning::tested);
    hide(meaning::meets);

}

/// Values that are all there are what is there of them.
proof fn lemma_all_present(of: Seq<Value>)
    requires
        !of.contains(Value::Missing),
    ensures
        present(of) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i] is Missing) by {
            assert(rest[i] == of[i]);
        }
        assert(of.contains(of.last()));
        lemma_all_present(rest);
        assert(rest.push(of.last()) =~= of);
    } else {
        assert(present(of) =~= of);
    }
}

/// What the function makes of each element is what `meaning` asks of them: a box where it
/// makes nothing of one.
proof fn lemma_each(
    q: Asked,
    v: Value,
    name: Seq<char>,
    asked: Part,
    f: spec_fn(Value) -> Value,
    none: spec_fn(Value) -> bool,
    at: ByteSpan,
)
    requires
        forall|e: Value| #[trigger] f(e) == meaning::value(meaning::with(q, name, e), asked),
        forall|e: Value| #[trigger] none(e) == (f(e) is Missing),
    ensures
        meaning::over_all(q, asked, name, Over::Map, v, at) == if answered(false, v, none) {
            meaning::unsaid(q, "array_map"@, at)
        } else {
            over_each(v, f)
        },
{
    hide(meaning::computed);
    hide(meaning::kind_of);
    hide(meaning::called);
    hide(meaning::math);
    hide(meaning::negative);
    hide(meaning::written);
    hide(meaning::under);
    hide(meaning::read_column);
    hide(meaning::element);
    hide(meaning::side);
    hide(meaning::form_name);
    hide(meaning::unsaid);
    hide(meaning::unsaid_so);
    hide(meaning::meets_one);
    hide(meaning::tested);
    hide(meaning::meets);
    let all = listed(v);
    lemma_made_of_each(q, all, name, asked, f, all.len());
    assert(all.take(all.len() as int) =~= all);
    let made = all.map_values(f);
    if made.contains(Value::Missing) {
        let i = choose|i: int| 0 <= i < made.len() && made[i] == Value::Missing;
        assert(none(all[i]));
    } else {
        lemma_all_present(made);
        assert forall|i: int| 0 <= i < all.len() implies !none(#[trigger] all[i]) by {
            assert(made[i] == f(all[i]));
            assert(made.contains(made[i]));
        }
    }
}

/// Whether something holds for an element of no list: nothing, or false.
spec fn no_array(q: Asked) -> Value {
    if meaning::other(q, "no-array"@) {
        Value::Bool(false)
    } else {
        Value::Missing
    }
}

/// What is said of some element, of every one, and what is kept of them, is what
/// `meaning` asks of them.
proof fn lemma_answered(
    q: Asked,
    v: Value,
    name: Seq<char>,
    asked: Part,
    hold: spec_fn(Value) -> bool,
    at: ByteSpan,
)
    requires
        forall|e: Value| #[trigger]
            hold(e) == meaning::holds(meaning::with(q, name, e), asked, false),
    ensures
        v is Missing ==> meaning::over_all(q, asked, name, Over::All, v, at) == no_array(q)
            && meaning::over_all(q, asked, name, Over::Any, v, at) == no_array(q),
        !(v is Missing) ==> meaning::over_all(q, asked, name, Over::All, v, at) == Value::Bool(
            answered(true, v, hold),
        ) && meaning::over_all(q, asked, name, Over::Any, v, at) == Value::Bool(
            answered(false, v, hold),
        ),
        meaning::over_all(q, asked, name, Over::Filter, v, at) == filtered(v, hold),
{
    hide(meaning::computed);
    hide(meaning::kind_of);
    hide(meaning::called);
    hide(meaning::math);
    hide(meaning::negative);
    hide(meaning::written);
    hide(meaning::under);
    hide(meaning::read_column);
    hide(meaning::element);
    hide(meaning::side);
    hide(meaning::form_name);
    hide(meaning::unsaid);
    hide(meaning::unsaid_so);
    hide(meaning::meets_one);
    hide(meaning::tested);
    hide(meaning::meets);
    let all = listed(v);
    lemma_said_of_each(q, all, name, asked, hold, all.len());
    let told = Seq::new(all.len(), |i: int| Value::Bool(hold(all[i])));
    let said = meaning::said_of_each(q, asked, name, all, all.len());
    assert(said == told);
    assert forall|i: int| 0 <= i < all.len() implies #[trigger] told[i] == Value::Bool(
        hold(all[i]),
    ) by {}
    if answered(true, v, hold) {
        assert(!said.contains(Value::Bool(false)));
    } else if !(v is Missing) {
        let i = choose|i: int| 0 <= i < all.len() && !hold(#[trigger] all[i]);
        assert(said[i] == Value::Bool(false));
    }
    if answered(false, v, hold) {
        let i = choose|i: int| 0 <= i < all.len() && hold(#[trigger] all[i]);
        assert(said[i] == Value::Bool(true));
    }
}

} // verus!

/// Whether a divisor is a number other than 0, as written.
#[verus_spec(r =>
    ensures
        r ==> forall|q: Asked| !meaning::is_zero(#[trigger] meaning::value(q, *of)),
)]
fn is_nonzero(of: &Part) -> bool {
    match &of.says {
        Says::Literal(Literal::Number(digits)) => match number(digits) {
            Some(Constant::Int(n)) => {
                proof! {
                    assert forall|q: Asked| n != 0 implies !meaning::is_zero(#[trigger] meaning::value(q, *of)) by {
                        let v = Value::Int(n as int);
                        assert(meaning::value(q, *of) == v);
                        lemma_int_not_zero(n as int);
                    }
                }
                n != 0
            }
            Some(Constant::Real(x)) => {
                // Neither 0 nor -0.
                let bits = x.to_bits();
                proof! {
                    assert(bits << 1u64 != 0u64 ==> bits != 0u64 && bits != 0x8000_0000_0000_0000u64) by (bit_vector);
                    assert forall|q: Asked| bits != 0 && bits != 0x8000_0000_0000_0000u64 implies !meaning::is_zero(#[trigger] meaning::value(q, *of)) by {
                        let v = Value::Real(bits);
                        assert(meaning::value(q, *of) == v);
                        lemma_real_not_zero(bits);
                    }
                }
                bits << 1 != 0
            }
            _ => false,
        },
        _ => false,
    }
}

/// Whether an expression is a field, a column of the query's or a literal by itself.
#[verus_spec(r => ensures r == meaning::is_word(*of))]
fn is_word(of: &Part) -> bool {
    match &of.says {
        Says::Field(_) | Says::Literal(_) | Says::Refused => true,
        Says::Column(name, _) => {
            let letters = characters(name);
            letters.is_empty() || letters[0] != '$' || letters.len() > 1 && letters[1] == '$'
        }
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
    #[verus_spec(r =>
        ensures
            self.gives(r, |q: Asked| meaning::kept(q, *of)),
        decreases *of, 4nat,
    )]
    pub fn kept(&self, of: &Part) -> Term {
        let condition = match &of.says {
            Says::Any(parts) => {
                let mut every = true;
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= parts@.len(),
                        every ==> forall|k: int| 0 <= k < i ==> meaning::is_condition(#[trigger] parts@[k]),
                        !every ==> !meaning::all_conditions(parts@),
                    decreases parts@.len() - i,
                ))]
                while every && i < parts.len() {
                    every = is_condition(&parts[i]);
                    i += 1;
                }
                every
            }
            _ => is_condition(of),
        };
        if condition {
            let so = self.holds(of, false);
            let r = self.bool(so, of.at);
            proof! {
                assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::kept(q, *of)) by {
                    assert(true_when(w, so, here, meaning::holds(q, *of, false)));
                }
            }
            r
        } else {
            let r = self.made(of);
            proof! {
                assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::kept(q, *of)) by {
                    assert(worth(w, r, here, meaning::made(q, *of)));
                }
            }
            r
        }
    }

    /// The value of an expression that is computed with.
    #[verus_spec(r =>
        ensures
            self.gives(r, |q: Asked| meaning::value(q, *of)),
        decreases *of, 5nat,
    )]
    pub fn value(&self, of: &Part) -> Term {
        let kept = self.kept(of);
        let kind = kind_of(of);
        proof_decl! { let ghost given = kept; }
        let r = self.computed(kind, kept, of.at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::value(q, *of)) by {
                assert(worth(w, given, here, meaning::kept(q, *of)));
            }
        }
        r
    }

    /// An operand of arithmetic: one that is arithmetic itself is missing where it is no
    /// number, since that is what a number is made of here.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) ==> counts(w, r, here, *of, meaning::value(q, *of)),
        decreases *of, 6nat,
    )]
    fn number(&self, of: &Part) -> Term {
        match &of.says {
            Says::Math(a, op, b) if matches!(kind_of(of), Some(Kind::Number)) => {
                let (ka, kb) = (side(a), side(b));
                let (x, y) = (self.number(a), self.number(b));
                proof_decl! { let ghost (left, right) = (x, y); }
                let out = self.computed_by(ka, x, *op, kb, y, of.at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies counts(w, out, here, *of, meaning::value(q, *of)) by {
                        let (u, v) = (meaning::value(q, **a), meaning::value(q, **b));
                        assert(counts(w, left, here, **a, u));
                        assert(counts(w, right, here, **b, v));
                        assert(op is Plus ==> ka.kind == Some(Kind::Number) && kb.kind == Some(Kind::Number));
                        assert(meaning::value(q, *of) == meaning::math(q, ka, u, *op, kb, v));
                    }
                }
                out
            }
            _ => {
                let r = self.value(of);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies counts(w, r, here, *of, meaning::value(q, *of)) by {
                        lemma_gives_throughout(*self, q, w, here, r, |q: Asked| meaning::value(q, *of));
                    }
                }
                r
            }
        }
    }

    /// The value of an expression that is no condition by itself.
    #[verus_spec(r =>
        ensures
            self.gives(r, |q: Asked| meaning::made(q, *of)),
        decreases *of, 2nat,
    )]
    fn made(&self, of: &Part) -> Term {
        let at = of.at;
        match &of.says {
            Says::Any(parts) => {
                let r = self.first_true(parts.as_slice(), of);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::made(q, *of)) by {
                        assert(worth(w, r, here, meaning::first_true(q, *of, 0)));
                    }
                }
                r
            }
            Says::Minus(m) => {
                let x = self.number(m);
                proof_decl! { let ghost given = x; }
                let kind = plain(kind_of(m));
                let r = self.negative(kind, x, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::made(q, *of)) by {
                        let v = meaning::value(q, **m);
                        assert(counts(w, given, here, **m, v));
                        assert(meaning::negative(q, kind, v) == meaning::negative(q, meaning::kind_of(**m), v));
                    }
                }
                r
            }
            Says::Math(a, op, b) => self.arithmetic(a, *op, b, of),
            Says::Choose(when, a, b) => {
                let so = self.holds(when, false);
                let (x, y) = (self.value(a), self.value(b));
                proof_decl! { let ghost (test, left, right) = (so, x, y); }
                let out = self.choose(so, x, y, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, out, here, meaning::made(q, *of)) by {
                        assert(true_when(w, test, here, meaning::holds(q, **when, false)));
                        assert(worth(w, left, here, meaning::value(q, **a)));
                        assert(worth(w, right, here, meaning::value(q, **b)));
                    }
                }
                out
            }
            Says::Call(f, name, args) => self.made_call(*f, name, args.as_slice(), of),
            Says::Path(m, keys) => {
                let x = self.value(m);
                proof_decl! { let ghost given = x; }
                let r = self.under(x, keys.as_slice(), at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::made(q, *of)) by {
                        assert(worth(w, given, here, meaning::value(q, **m)));
                    }
                }
                r
            }
            Says::Field(name) => self.read(name, at),
            Says::Literal(literal) => match written(literal) {
                Some(constant) => self.constant(constant, at),
                None => self.boxed("number", Why::Unsupported, at),
            },
            Says::Star => self.boxed("*", Why::Closed, at),
            Says::Each(..) => self.boxed("any", Why::Closed, at),
            Says::Shortcut | Says::Refused => {
                self.boxed(super::place::source(self.query, at), Why::Closed, at)
            }
            Says::Other(form) => self.boxed(form_name(*form), Why::Unsupported, at),
            Says::Column(name, _) => self.column(name, at),
            Says::Element(name) => self.element(name, at),
            Says::Either(name, a, b) => {
                let (x, y) = (self.value(a), self.value(b));
                proof_decl! { let ghost (left, right) = (x, y); }
                let out = self.either_term(name, x, y, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, out, here, meaning::made(q, *of)) by {
                        assert(worth(w, left, here, meaning::value(q, **a)));
                        assert(worth(w, right, here, meaning::value(q, **b)));
                    }
                }
                out
            }
            Says::Found(n) => {
                if *n < self.found.len() {
                    let r = self.found[*n].again();
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::made(q, *of)) by {
                            assert(worth(w, self.found@[*n as int], here, q.found[*n as int]));
                        }
                    }
                    r
                } else {
                    self.constant(Constant::Missing, at)
                }
            }
            Says::Over(does, list, name, asked) => {
                self.over_elements_of(*does, list, name, asked, of)
            }
            // A condition, which `kept` does not ask for.
            Says::All(_) | Says::Not(_) | Says::Compare(..) | Says::Pattern(_) => {
                self.constant(Constant::Missing, at)
            }
        }
    }

    /// What the function of one element makes of each element of a list.
    #[verus_spec(r =>
        requires
            !hidden(name@),
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value, g: spec_fn(Asked) -> Value|
                #![trigger self.fits(q, w, here), worth(w, list, here, v), self.gives(make, g)]
                self.fits(q, w, here) && worth(w, list, here, v) && self.gives(make, g)
                    ==> worth(w, r, here, over_each(v, |e: Value| g(meaning::with(q, name@, e)))),
    )]
    fn over_map(&self, list: Term, name: &str, make: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (held, said) = (list, make); }
        let r = self.each_made(list, name, make, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value, g: spec_fn(Asked) -> Value|
                #![trigger self.fits(q, w, here), worth(w, held, here, v), self.gives(said, g)]
                self.fits(q, w, here) && worth(w, held, here, v) && self.gives(said, g)
                implies worth(w, r, here, over_each(v, |e: Value| g(meaning::with(q, name@, e)))) by {
                let f = |e: Value| g(meaning::with(q, name@, e));
                assert forall|i: int, h: Scope| 0 <= i < listed(v).len() && alike(h, here) implies worth(w, said, #[trigger] h.element(i as nat, name@, listed(v)[i]), f(listed(v)[i])) by {
                    let e = listed(v)[i];
                    lemma_fits_element(*self, q, w, here, h, i as nat, name@, e);
                    assert(self.fits(meaning::with(q, name@, e), w, h.element(i as nat, name@, e)));
                }
                assert(worth(w, r, here, over_each(v, f)));
            }
        }
        r
    }

    /// The elements of a list that the function of one element holds for.
    #[verus_spec(r =>
        requires
            !hidden(name@),
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value, g: spec_fn(Asked) -> bool|
                #![trigger self.fits(q, w, here), worth(w, list, here, v), self.finds(meets, g)]
                self.fits(q, w, here) && worth(w, list, here, v) && self.finds(meets, g)
                    ==> worth(w, r, here, filtered(v, |e: Value| g(meaning::with(q, name@, e)))),
    )]
    fn over_filter(&self, list: Term, name: &str, meets: Predicate, at: ByteSpan) -> Term {
        proof_decl! { let ghost (held, said) = (list, meets); }
        let r = self.each_kept(list, name, meets, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value, g: spec_fn(Asked) -> bool|
                #![trigger self.fits(q, w, here), worth(w, held, here, v), self.finds(said, g)]
                self.fits(q, w, here) && worth(w, held, here, v) && self.finds(said, g)
                implies worth(w, r, here, filtered(v, |e: Value| g(meaning::with(q, name@, e)))) by {
                let hold = |e: Value| g(meaning::with(q, name@, e));
                assert forall|i: int, h: Scope| 0 <= i < listed(v).len() && alike(h, here) implies true_when(w, said, #[trigger] h.element(i as nat, name@, listed(v)[i]), hold(listed(v)[i])) by {
                    let e = listed(v)[i];
                    lemma_fits_element(*self, q, w, here, h, i as nat, name@, e);
                    assert(self.fits(meaning::with(q, name@, e), w, h.element(i as nat, name@, e)));
                }
                assert(worth(w, r, here, filtered(v, hold)));
            }
        }
        r
    }

    /// Whether the function of one element holds for some element of a list, or for
    /// every one.
    #[verus_spec(r =>
        requires
            !hidden(name@),
        ensures
            forall|q: Asked, w: World, here: Scope, v: Value, g: spec_fn(Asked) -> bool|
                #![trigger self.fits(q, w, here), worth(w, list, here, v), self.finds(meets, g)]
                self.fits(q, w, here) && worth(w, list, here, v) && self.finds(meets, g)
                    ==> true_when(w, r, here, answered(every, v, |e: Value| g(meaning::with(q, name@, e)))),
    )]
    fn over_test(
        &self,
        every: bool,
        list: Term,
        name: &str,
        meets: Predicate,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost (held, said) = (list, meets); }
        let r = self.each_asked(every, list, name, meets, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope, v: Value, g: spec_fn(Asked) -> bool|
                #![trigger self.fits(q, w, here), worth(w, held, here, v), self.finds(said, g)]
                self.fits(q, w, here) && worth(w, held, here, v) && self.finds(said, g)
                implies true_when(w, r, here, answered(every, v, |e: Value| g(meaning::with(q, name@, e)))) by {
                let hold = |e: Value| g(meaning::with(q, name@, e));
                assert forall|i: int, h: Scope| 0 <= i < listed(v).len() && alike(h, here) implies true_when(w, said, #[trigger] h.element(i as nat, name@, listed(v)[i]), hold(listed(v)[i])) by {
                    let e = listed(v)[i];
                    lemma_fits_element(*self, q, w, here, h, i as nat, name@, e);
                    assert(self.fits(meaning::with(q, name@, e), w, h.element(i as nat, name@, e)));
                }
                assert(true_when(w, r, here, answered(every, v, hold)));
            }
        }
        r
    }

    /// `array_map`, from the list and what is made of an element.
    #[verus_spec(r =>
        with Ghost(list): Ghost<Part>, Ghost(asked): Ghost<Part>, Ghost(of): Ghost<Part>
        requires
            of.says matches Says::Over(d, l, n, a) && d is Map && *l == list && n@ == name@
                && *a == asked,
            of.at == at,
            !hidden(name@),
            self.gives(of_list, |q: Asked| meaning::value(q, list)),
            self.gives(make, |q: Asked| meaning::value(q, asked)),
        ensures
            self.gives(r, |q: Asked| meaning::made(q, of)),
    )]
    fn said_of_each(&self, of_list: Term, name: &str, make: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (held, said) = (of_list, make); }
        let of_shared = self.share(of_list, "$list", at);
        proof_decl! { let ghost shared = of_shared; }
        let first = of_shared.read.again();
        let second = of_shared.read.again();
        proof_decl! { let ghost (one_read, other_read) = (first, second); }
        let again = make.again();
        proof_decl! { let ghost same = again; }
        let nothing = self.is_null(again, at);
        proof_decl! { let ghost is_nothing = nothing; }
        let some = self.over_test(false, first, name, nothing, at);
        proof_decl! { let ghost is_some = some; }
        let mapped = self.over_map(second, name, make, at);
        proof_decl! { let ghost made = mapped; }
        let unsaid = self.boxed("array_map", Why::Closed, at);
        proof_decl! { let ghost open = unsaid; }
        let chosen = self.choose(some, unsaid, mapped, at);
        proof_decl! { let ghost picked = chosen; }
        let r = self.unshare(of_shared, chosen, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::made(q, of)) by {
                let v = meaning::value(q, list);
                assert(worth(w, held, here, v));
                let within = inner(shared, here, v);
                assert(worth(w, shared.whole(), here, v) && worth(w, shared.read, within, v));
                assert(worth(w, one_read, within, v) && worth(w, other_read, within, v));
                reveal_strlit("$list");
                assert(self.fits(q, w, within));
                let g = |q: Asked| meaning::value(q, asked);
                assert(self.gives(said, g));
                assert(self.gives(same, g));
                let f = |e: Value| g(meaning::with(q, name@, e));
                assert(worth(w, made, within, over_each(v, f)));
                let gone = |q: Asked| g(q) is Missing;
                assert(self.finds(is_nothing, gone)) by {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, is_nothing, here, gone(q)) by {
                        assert(worth(w, same, here, g(q)));
                    }
                }
                let none = |e: Value| gone(meaning::with(q, name@, e));
                assert(true_when(w, is_some, within, answered(false, v, none)));
                let kept = if answered(false, v, none) {
                    meaning::unsaid(q, "array_map"@, at)
                } else {
                    over_each(v, f)
                };
                assert(worth(w, open, within, meaning::unsaid(q, "array_map"@, at)));
                assert(worth(w, picked, within, kept));
                lemma_over(q, of);
                lemma_each(q, v, name@, asked, f, none, at);
            }
        }
        r
    }

    /// `array_filter`, from the list and the condition on an element.
    #[verus_spec(r =>
        with Ghost(list): Ghost<Part>, Ghost(asked): Ghost<Part>, Ghost(of): Ghost<Part>
        requires
            of.says matches Says::Over(d, l, n, a) && d is Filter && *l == list && n@ == name@
                && *a == asked,
            !hidden(name@),
            self.gives(of_list, |q: Asked| meaning::value(q, list)),
            self.finds(meets, |q: Asked| meaning::holds(q, asked, false)),
        ensures
            self.gives(r, |q: Asked| meaning::made(q, of)),
    )]
    fn said_kept(&self, of_list: Term, name: &str, meets: Predicate, at: ByteSpan) -> Term {
        proof_decl! { let ghost (held, said) = (of_list, meets); }
        let r = self.over_filter(of_list, name, meets, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::made(q, of)) by {
                let v = meaning::value(q, list);
                assert(worth(w, held, here, v));
                let g = |q: Asked| meaning::holds(q, asked, false);
                assert(self.finds(said, g));
                let hold = |e: Value| g(meaning::with(q, name@, e));
                assert(worth(w, r, here, filtered(v, hold)));
                lemma_over(q, of);
                lemma_answered(q, v, name@, asked, hold, of.at);
            }
        }
        r
    }

    /// `array_match_any` and `array_match_all`, likewise.
    #[verus_spec(r =>
        with Ghost(list): Ghost<Part>, Ghost(asked): Ghost<Part>, Ghost(of): Ghost<Part>
        requires
            of.says matches Says::Over(d, l, n, a) && (if every { d is All } else { d is Any }) && *l == list && n@ == name@
                && *a == asked,
            !hidden(name@),
            self.gives(of_list, |q: Asked| meaning::value(q, list)),
            self.finds(meets, |q: Asked| meaning::holds(q, asked, false)),
        ensures
            self.gives(r, |q: Asked| meaning::made(q, of)),
    )]
    fn said_so(
        &self,
        every: bool,
        of_list: Term,
        name: &str,
        meets: Predicate,
        at: ByteSpan,
    ) -> Term {
        proof_decl! { let ghost (held, said) = (of_list, meets); }
        let of_shared = self.share(of_list, "$list", at);
        proof_decl! { let ghost shared = of_shared; }
        let first = of_shared.read.again();
        let second = of_shared.read.again();
        proof_decl! { let ghost (one_read, other_read) = (first, second); }
        let nothing = self.is_null(first, at);
        proof_decl! { let ghost is_nothing = nothing; }
        let so = self.over_test(every, second, name, meets, at);
        proof_decl! { let ghost told = so; }
        let said_it = self.bool(so, at);
        proof_decl! { let ghost truth = said_it; }
        let null = self.constant(Constant::Missing, at);
        let no = self.constant(Constant::Bool(false), at);
        proof_decl! { let ghost (is_null, is_no) = (null, no); }
        // No page says what it gives of no list.
        let unsaid = self.either_term("no-array", null, no, at);
        proof_decl! { let ghost open = unsaid; }
        let chosen = self.choose(nothing, unsaid, said_it, at);
        proof_decl! { let ghost picked = chosen; }
        let r = self.unshare(of_shared, chosen, at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::made(q, of)) by {
                let v = meaning::value(q, list);
                assert(worth(w, held, here, v));
                let within = inner(shared, here, v);
                assert(worth(w, shared.whole(), here, v) && worth(w, shared.read, within, v));
                assert(worth(w, one_read, within, v) && worth(w, other_read, within, v));
                reveal_strlit("$list");
                assert(self.fits(q, w, within));
                let g = |q: Asked| meaning::holds(q, asked, false);
                assert(self.finds(said, g));
                let hold = |e: Value| g(meaning::with(q, name@, e));
                let so = answered(every, v, hold);
                assert(true_when(w, told, within, so));
                assert(worth(w, truth, within, Value::Bool(so)));
                assert(true_when(w, is_nothing, within, v is Missing));
                assert(worth(w, is_null, within, Value::Missing));
                assert(worth(w, is_no, within, Value::Bool(false)));
                assert(worth(w, open, within, no_array(q)));
                assert(worth(w, picked, within, if v is Missing { no_array(q) } else { Value::Bool(so) }));
                lemma_over(q, of);
                lemma_answered(q, v, name@, asked, hold, of.at);
            }
        }
        r
    }

    /// Whether they are true: neither is of no list, whatever it gives.
    #[verus_spec(r =>
        with Ghost(alone): Ghost<bool>
        requires
            of.says matches Says::Over(d, l, n, a) && (if every { d is All } else { d is Any }) && *l == *list && n@ == name@
                && *a == *asked,
            !hidden(name@),
        ensures
            self.finds(r, |q: Asked| meaning::holds(q, *of, alone)),
        decreases *of, 1nat,
    )]
    fn asks(&self, every: bool, list: &Part, name: &str, asked: &Part, of: &Part) -> Predicate {
        let of_list = self.value(list);
        let meets = self.holds(asked, false);
        proof_decl! { let ghost (held, said) = (of_list, meets); }
        let r = self.over_test(every, of_list, name, meets, of.at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, alone)) by {
                let v = meaning::value(q, *list);
                assert(worth(w, held, here, v));
                let g = |q: Asked| meaning::holds(q, *asked, false);
                assert(self.finds(said, g));
                let hold = |e: Value| g(meaning::with(q, name@, e));
                assert(true_when(w, r, here, answered(every, v, hold)));
                lemma_over(q, *of);
                lemma_answered(q, v, name@, *asked, hold, of.at);
                lemma_asked(q, *of, alone, answered(every, v, hold));
            }
        }
        r
    }

    /// The function of one element over a list. A name that begins with `$` is the
    /// lowering's own.
    #[verus_spec(r =>
        requires
            of.says matches Says::Over(d, l, n, a) && d == does && *l == *list && n@ == name@
                && *a == *asked,
        ensures
            self.gives(r, |q: Asked| meaning::made(q, *of)),
        decreases *of, 1nat,
    )]
    fn over_elements_of(
        &self,
        does: Over,
        list: &Part,
        name: &str,
        asked: &Part,
        of: &Part,
    ) -> Term {
        let letters = characters(name);
        if !letters.is_empty() && letters[0] == '$' {
            return self.boxed("expression", Why::Unsupported, of.at);
        }
        let of_list = self.value(list);
        match does {
            Over::Map => {
                let make = self.value(asked);
                proof_with! { Ghost(*list), Ghost(*asked), Ghost(*of) }
                self.said_of_each(of_list, name, make, of.at)
            }
            Over::Filter => {
                let meets = self.holds(asked, false);
                proof_with! { Ghost(*list), Ghost(*asked), Ghost(*of) }
                self.said_kept(of_list, name, meets, of.at)
            }
            Over::Any | Over::All => {
                let every = matches!(does, Over::All);
                let meets = self.holds(asked, false);
                proof_with! { Ghost(*list), Ghost(*asked), Ghost(*of) }
                self.said_so(every, of_list, name, meets, of.at)
            }
        }
    }

    /// `a op b` of an expression.
    #[verus_spec(r =>
        requires
            of.says matches Says::Math(x, o, y) && *x == *a && o == op && *y == *b,
        ensures
            self.gives(r, |q: Asked| meaning::made(q, *of)),
        decreases *of, 1nat,
    )]
    fn arithmetic(&self, a: &Part, op: Math, b: &Part, of: &Part) -> Term {
        let (ka, kb) = (side(a), side(b));
        // `+` reads a text too.
        let sum = matches!(op, Math::Plus) && !matches!(kind_of(of), Some(Kind::Number));
        let nonzero = is_nonzero(b);
        let (x, y) = if sum {
            (self.value(a), self.value(b))
        } else {
            (self.number(a), self.number(b))
        };
        proof_decl! { let ghost (left, right) = (x, y); }
        let out = self.math(ka, x, op, kb, y, nonzero, of.at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, out, here, meaning::made(q, *of)) by {
                let (u, v) = (meaning::value(q, *a), meaning::value(q, *b));
                assert(nonzero ==> !meaning::is_zero(v));
                assert(meaning::made(q, *of) == meaning::math(q, ka, u, op, kb, v));
                if sum {
                    lemma_gives_throughout(*self, q, w, here, left, |q: Asked| meaning::value(q, *a));
                    lemma_gives_throughout(*self, q, w, here, right, |q: Asked| meaning::value(q, *b));
                } else {
                    assert(counts(w, left, here, *a, u));
                    assert(counts(w, right, here, *b, v));
                    assert(op is Plus ==> ka.kind == Some(Kind::Number) && kb.kind == Some(Kind::Number));
                }
            }
        }
        out
    }

    /// A call of an expression, from the values of its arguments.
    #[verus_spec(r =>
        requires
            of.says matches Says::Call(g, n, xs) && g == f && n@ == name@ && xs@ == args@,
        ensures
            self.gives(r, |q: Asked| meaning::made(q, *of)),
        decreases *of, 1nat,
    )]
    fn made_call(&self, f: Function, name: &str, args: &[Part], of: &Part) -> Term {
        proof_with! { Ghost(*of) }
        let terms = self.values(args);
        let time = if args.len() == 2 {
            self.kept(&args[0])
        } else {
            self.read("timestamp", of.at)
        };
        proof_decl! { let ghost (given, clock) = (terms@, time); }
        let r = self.call(f, name, args, terms, time, of.at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::made(q, *of)) by {
                let vs = meaning::arguments(q, *of);
                lemma_arguments(q, *of, args@);
                let t = if args.len() == 2 { meaning::kept(q, args[0]) } else { meaning::read(q, "timestamp"@) };
                assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], here, vs[i]) by {
                    assert(self.gives(given[i], |q: Asked| meaning::value(q, args@[i])));
                    assert(vs[i] == meaning::value(q, args@[i]));
                }
                assert(all_worth(w, given, here, vs));
                if f is Intersect && given.len() == 2 {
                    lemma_gives_throughout(*self, q, w, here, given[1], |q: Asked| meaning::value(q, args@[1]));
                    assert(vs[1] == meaning::value(q, args@[1]));
                }
                assert(lasting(w, f, given, here, vs));
                assert(worth(w, clock, here, t));
                assert(meaning::made(q, *of) == meaning::called(q, f, name@, args@, vs, t, of.at));
            }
        }
        r
    }

    /// `a || b` as a value: the first that is true, else the last.
    #[verus_spec(r =>
        requires
            of.says matches Says::Any(them) && them@ == parts@,
        ensures
            self.gives(r, |q: Asked| meaning::first_true(q, *of, 0)),
        decreases *of, 0nat,
    )]
    fn first_true(&self, parts: &[Part], of: &Part) -> Term {
        let mut values: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                of.says matches Says::Any(them) && them@ == parts@,
                i <= parts@.len(),
                values@.len() == i,
                forall|q: Asked, w: World, here: Scope, k: int| #![trigger self.fits(q, w, here), values@[k]]
                    self.fits(q, w, here) && 0 <= k < i ==> worth(w, values@[k], here, option(q, parts@, k)),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            let part = &parts[i];
            let value = self.value(part);
            proof_decl! { let ghost (before, made) = (values@, value); }
            let one = if i + 1 == parts.len() {
                value
            } else {
                self.if_true(maybe_nan(part), value, part.at)
            };
            proof! {
                assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, one, here, option(q, parts@, i as int)) by {
                    assert(worth(w, made, here, meaning::value(q, parts@[i as int])));
                }
            }
            values.push(one);
            proof! {
                assert forall|q: Asked, w: World, here: Scope, k: int| #![trigger self.fits(q, w, here), values@[k]]
                    self.fits(q, w, here) && 0 <= k < i + 1 implies worth(w, values@[k], here, option(q, parts@, k)) by {
                    if k < i {
                        assert(values@[k] == before[k]);
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost given = values@; }
        let r = self.first(values, of.at);
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, r, here, meaning::first_true(q, *of, 0)) by {
                let vs = Seq::new(parts@.len(), |k: int| option(q, parts@, k));
                assert(all_worth(w, given, here, vs));
                lemma_first_true(q, *of, parts@, 0);
                assert(vs.skip(0) =~= vs);
            }
        }
        r
    }

    /// The values of some expressions.
    #[verus_spec(r =>
        with Ghost(whole): Ghost<Part>
        requires
            whole.says matches Says::Call(_, _, args) && args@ == of@,
        ensures
            r.len() == of.len(),
            forall|i: int| 0 <= i < of.len() ==> self.gives(#[trigger] r[i], |q: Asked| meaning::value(q, of[i])),
        decreases whole, 0nat,
    )]
    fn values(&self, of: &[Part]) -> Vec<Term> {
        let mut made: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                whole.says matches Says::Call(_, _, args) && args@ == of@,
                i <= of@.len(),
                made@.len() == i,
                forall|k: int| 0 <= k < i ==> self.gives(#[trigger] made@[k], |q: Asked| meaning::value(q, of@[k])),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            made.push(self.value(&of[i]));
            i += 1;
        }
        made
    }

    /// Whether an event meets each of some parts.
    #[verus_spec(r =>
        with Ghost(whole): Ghost<Part>
        requires
            (whole.says matches Says::All(them) && them@ == parts@)
                || (whole.says matches Says::Any(them) && them@ == parts@),
        ensures
            r.len() == parts.len(),
            forall|i: int| 0 <= i < parts.len() ==> self.finds(#[trigger] r[i], |q: Asked| meaning::holds(q, parts[i], alone)),
        decreases whole, 0nat,
    )]
    fn each(&self, parts: &[Part], alone: bool) -> Vec<Predicate> {
        let mut made: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                (whole.says matches Says::All(them) && them@ == parts@)
                    || (whole.says matches Says::Any(them) && them@ == parts@),
                i <= parts@.len(),
                made@.len() == i,
                forall|k: int| 0 <= k < i ==> self.finds(#[trigger] made@[k], |q: Asked| meaning::holds(q, parts@[k], alone)),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            made.push(self.holds(&parts[i], alone));
            i += 1;
        }
        made
    }

    /// Whether an event meets an expression. `alone` says whether a field or a literal
    /// by itself is a search.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    #[verus_spec(r =>
        ensures
            self.finds(r, |q: Asked| meaning::holds(q, *of, alone)),
        decreases *of, 3nat,
    )]
    pub fn holds(&self, of: &Part, alone: bool) -> Predicate {
        let at = of.at;
        match &of.says {
            Says::All(parts) => {
                proof_with! { Ghost(*of) }
                let each = self.each(parts.as_slice(), alone);
                proof_decl! { let ghost given = each@; }
                let r = all(self.s, each, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, alone)) by {
                        let hold = Seq::new(parts@.len(), |k: int| meaning::holds(q, parts@[k], alone));
                        assert forall|k: int| 0 <= k < given.len() implies true_when(w, #[trigger] given[k], here, hold[k]) by {
                            assert(self.finds(given[k], |q: Asked| meaning::holds(q, parts@[k], alone)));
                        }
                        assert(each_when(w, given, here, hold));
                        lemma_all_of(q, *of, *parts, alone, hold);
                    }
                }
                r
            }
            Says::Any(parts) => {
                proof_with! { Ghost(*of) }
                let each = self.each(parts.as_slice(), alone);
                proof_decl! { let ghost given = each@; }
                let r = any(self.s, each, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, alone)) by {
                        let hold = Seq::new(parts@.len(), |k: int| meaning::holds(q, parts@[k], alone));
                        assert forall|k: int| 0 <= k < given.len() implies true_when(w, #[trigger] given[k], here, hold[k]) by {
                            assert(self.finds(given[k], |q: Asked| meaning::holds(q, parts@[k], alone)));
                        }
                        assert(each_when(w, given, here, hold));
                        lemma_any_of(q, *of, *parts, alone, hold);
                    }
                }
                r
            }
            Says::Not(m) => {
                let so = self.holds(m, alone);
                proof_decl! { let ghost given = so; }
                let r = not(self.s, so, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, alone)) by {
                        assert(true_when(w, given, here, meaning::holds(q, **m, alone)));
                    }
                }
                r
            }
            Says::Compare(left, sign, with) => {
                let r = self.compared(left, *sign, with, of);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, alone)) by {
                        assert(true_when(w, r, here, meaning::holds(q, *of, false)));
                        assert(meaning::holds(q, *of, alone) == meaning::holds(q, *of, false));
                    }
                }
                r
            }
            Says::Pattern(pattern) => self.pattern(pattern, at),
            Says::Star | Says::Each(..) | Says::Shortcut | Says::Other(_) => {
                let made = self.made(of);
                proof_decl! { let ghost given = made; }
                let r = self.so(made, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, alone)) by {
                        assert(worth(w, given, here, meaning::made(q, *of)));
                    }
                }
                r
            }
            _ => {
                if alone && is_word(of) {
                    return self.word(of);
                }
                if let Says::Over(does @ (Over::Any | Over::All), list, name, asked) = &of.says {
                    let letters = characters(name);
                    if letters.is_empty() || letters[0] != '$' {
                        let every = matches!(does, Over::All);
                        proof_with! { Ghost(alone) }
                        let r = self.asks(every, list, name, asked, of);
                        return r;
                    }
                }
                // A function that is a test is true where its test is.
                if let Says::Call(f, _, args) = &of.says {
                    proof_with! { Ghost(*of) }
                    let terms = self.values(args.as_slice());
                    let found = self.tested(*f, args, &terms, at);
                    if let Some(is) = found {
                        proof! {
                            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, is, here, meaning::holds(q, *of, alone)) by {
                                let vs = meaning::arguments(q, *of);
                                lemma_arguments(q, *of, args@);
                                let t = if args.len() == 2 { meaning::kept(q, args[0]) } else { meaning::read(q, "timestamp"@) };
                                assert forall|i: int| 0 <= i < terms@.len() implies worth(w, #[trigger] terms@[i], here, vs[i]) by {
                                    assert(self.gives(terms@[i], |q: Asked| meaning::value(q, args@[i])));
                                    assert(vs[i] == meaning::value(q, args@[i]));
                                }
                                assert(all_worth(w, terms@, here, vs));
                                let so = meaning::tested(q, *f, args@, vs);
                                assert(so is Some);
                                assert(true_when(w, is, here, so->0));
                                match of.says {
                                    Says::Call(_, name, _) => {
                                        assert(meaning::made(q, *of) == meaning::called(q, *f, name@, args@, vs, t, at));
                                        lemma_tested(q, *of, alone, *f, name@, args@, vs, t);
                                    }
                                    _ => {}
                                }
                            }
                        }
                        return is;
                    }
                }
                let made = self.made(of);
                proof_decl! { let ghost first = made; }
                let kind = kind_of(of);
                let value = self.computed(kind, made, at);
                proof_decl! { let ghost second = value; }
                let r = self.truthy(maybe_nan(of), value, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, alone)) by {
                        assert(worth(w, first, here, meaning::made(q, *of)));
                        assert(worth(w, second, here, meaning::computed(q.env, kind, meaning::made(q, *of))));
                    }
                }
                r
            }
        }
    }

    /// A comparison.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    #[verus_spec(r =>
        requires
            of.says matches Says::Compare(a, s, b) && *a == *left && s == sign && b == *with,
        ensures
            self.finds(r, |q: Asked| meaning::holds(q, *of, false)),
        decreases *of, 0nat,
    )]
    fn compared(&self, left: &Part, sign: Sign, with: &Against, of: &Part) -> Predicate {
        let at = of.at;
        if let Some(found) = self.refused(sign, at) {
            proof! {
                assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, found, here, meaning::holds(q, *of, false)) by {
                    assert(meaning::refused(q, sign, at) is Some);
                }
            }
            return found;
        }
        let value = match with {
            Against::Part(with) => self.kept(with),
            Against::List(_) => self.constant(Constant::Missing, at),
        };
        proof! {
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies worth(w, value, here, held(q, *with)) by {}
            assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies meaning::refused(q, sign, at) is None by {}
        }
        match &left.says {
            Says::Each(every, fields) => {
                let mut made: Vec<Predicate> = Vec::new();
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        of.says matches Says::Compare(a, s, b) && *a == *left && s == sign && b == *with,
                        left.says matches Says::Each(e, them) && e == *every && them == *fields,
                        at == of.at,
                        i <= fields@.len(),
                        made@.len() == i,
                        forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) ==> worth(w, value, here, held(q, *with)),
                        forall|q: Asked, w: World, here: Scope, k: int| #![trigger self.fits(q, w, here), made@[k]]
                            self.fits(q, w, here) && 0 <= k < i ==> true_when(w, made@[k], here, one_of(q, fields@[k], sign, *with, at)),
                    decreases fields@.len() - i,
                ))]
                while i < fields.len() {
                    let subject = self.subject(&fields[i]);
                    let one = self.meets(&subject, sign, with, &value, at);
                    proof_decl! { let ghost before = made@; }
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, one, here, one_of(q, fields@[i as int], sign, *with, at)) by {
                            let v = meaning::kept(q, fields@[i as int]);
                            assert(worth(w, subject.term, here, v));
                            assert(worth(w, value, here, held(q, *with)));
                            assert(subject.of(v) == meaning::subject(fields@[i as int], v));
                        }
                    }
                    made.push(one);
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope, k: int| #![trigger self.fits(q, w, here), made@[k]]
                            self.fits(q, w, here) && 0 <= k < i + 1 implies true_when(w, made@[k], here, one_of(q, fields@[k], sign, *with, at)) by {
                            if k < i {
                                assert(made@[k] == before[k]);
                            }
                        }
                    }
                    i += 1;
                }
                proof_decl! { let ghost given = made@; }
                if *every {
                    let r = all(self.s, made, at);
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, false)) by {
                            let hold = Seq::new(fields@.len(), |k: int| one_of(q, fields@[k], sign, *with, at));
                            assert(each_when(w, given, here, hold));
                            lemma_every(q, *of, *left, fields@, sign, *with, hold);
                        }
                    }
                    r
                } else {
                    let r = any(self.s, made, at);
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, false)) by {
                            let hold = Seq::new(fields@.len(), |k: int| one_of(q, fields@[k], sign, *with, at));
                            assert(each_when(w, given, here, hold));
                            lemma_some(q, *of, *left, fields@, sign, *with, hold);
                        }
                    }
                    r
                }
            }
            Says::Shortcut => {
                let r = self.boxed_so(super::place::source(self.query, left.at), Why::Closed, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, false)) by {}
                }
                r
            }
            Says::Star => {
                if !matches!(sign, Sign::Contains(_) | Sign::Matches(_)) {
                    let r = self.boxed_so("*", Why::Closed, at);
                    proof! {
                        assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, false)) by {}
                    }
                    return r;
                }
                let row = term(self.s, Term::row(), left.at);
                let subject = Subject {
                    term: row,
                    kind: None,
                    own: false,
                    nan: false,
                };
                let r = self.meets(&subject, sign, with, &value, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, false)) by {
                        let v = meaning::everything(q);
                        lemma_row_gives(w, here);
                        assert(worth(w, subject.term, here, v));
                        assert(worth(w, value, here, held(q, *with)));
                        assert(subject.of(v) == meaning::Subject { v, kind: None, own: false, nan: false });
                    }
                }
                r
            }
            _ => {
                let subject = self.subject(left);
                let r = self.meets(&subject, sign, with, &value, at);
                proof! {
                    assert forall|q: Asked, w: World, here: Scope| #[trigger] self.fits(q, w, here) implies true_when(w, r, here, meaning::holds(q, *of, false)) by {
                        let v = meaning::kept(q, *left);
                        assert(worth(w, subject.term, here, v));
                        assert(worth(w, value, here, held(q, *with)));
                        assert(subject.of(v) == meaning::subject(*left, v));
                    }
                }
                r
            }
        }
    }

    /// What a comparison is of.
    #[verus_spec(r =>
        ensures
            self.gives(r.term, |q: Asked| meaning::kept(q, *of)),
            r.kind == meaning::kind_of(*of),
            forall|v: Value| #[trigger] r.of(v) == meaning::subject(*of, v),
        decreases *of, 5nat,
    )]
    fn subject(&self, of: &Part) -> Subject {
        Subject {
            term: self.kept(of),
            kind: kind_of(of),
            own: match &of.says {
                Says::Field(_) => true,
                Says::Column(_, is) => is.own,
                _ => false,
            },
            nan: maybe_nan(of),
        }
    }
}

verus! {

/// Whether a term is an operand of arithmetic that has this value: the same number where
/// it is known to be one, and else the value itself.
spec fn counts(w: World, r: Term, here: Scope, of: Part, v: Value) -> bool {
    &&& numbered(w, r, here, v)
    &&& meaning::plain(meaning::kind_of(of)) != Some(Kind::Number) ==> throughout(w, r, here, v)
}

/// The value that a comparison with an expression is with.
spec fn held(q: Asked, with: Against) -> Value {
    match with {
        Against::Part(with) => meaning::kept(q, *with),
        Against::List(_) => Value::Missing,
    }
}

/// The comparison of one of several fields.
spec fn one_of(q: Asked, field: Part, sign: Sign, with: Against, at: ByteSpan) -> bool {
    meaning::meets(
        q,
        meaning::subject(field, meaning::kept(q, field)),
        sign,
        with,
        held(q, with),
        at,
    )
}

/// A part of an `or` as a value: itself where it is true or the last, else nothing.
spec fn option(q: Asked, parts: Seq<Part>, i: int) -> Value {
    let v = meaning::value(q, parts[i]);
    if i + 1 == parts.len() || meaning::truthy(meaning::maybe_nan(parts[i]), v) {
        v
    } else {
        Value::Missing
    }
}

/// The first of those that is there is the first part that is true, else the last.
proof fn lemma_first_true(q: Asked, of: Part, parts: Seq<Part>, from: nat)
    requires
        of.says matches Says::Any(them) && them@ == parts,
        from <= parts.len(),
    ensures
        first_there(Seq::new(parts.len(), |k: int| option(q, parts, k)).skip(from as int))
            == meaning::first_true(q, of, from),
    decreases parts.len() - from,
{
    let vs = Seq::new(parts.len(), |k: int| option(q, parts, k));
    let rest = vs.skip(from as int);
    if from < parts.len() {
        assert(rest[0] == option(q, parts, from as int));
        assert(rest.skip(1) =~= vs.skip(from + 1 as int));
        lemma_first_true(q, of, parts, from + 1);
        if from + 1 == parts.len() {
            assert(vs.skip(from + 1 as int).len() == 0);
        }
    }
}

/// `and` finds what all of its parts do.
proof fn lemma_all_of(q: Asked, of: Part, parts: Vec<Part>, alone: bool, hold: Seq<bool>)
    requires
        of.says == Says::All(parts),
        hold.len() == parts@.len(),
        forall|k: int|
            0 <= k < hold.len() ==> #[trigger] hold[k] == meaning::holds(q, parts@[k], alone),
    ensures
        meaning::holds(q, of, alone) == (forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    if meaning::holds(q, of, alone) {
        assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
            // The quantifier of `meaning` is of the parts as the match names them.
            match of.says {
                Says::All(them) => assert(meaning::holds(q, them@[i], alone)),
                _ => {},
            }
        }
    }
    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
        assert forall|i: int| 0 <= i < parts@.len() implies meaning::holds(
            q,
            #[trigger] parts@[i],
            alone,
        ) by {
            assert(hold[i]);
        }
    }
}

/// `or` finds what one of its parts does.
proof fn lemma_any_of(q: Asked, of: Part, parts: Vec<Part>, alone: bool, hold: Seq<bool>)
    requires
        of.says == Says::Any(parts),
        hold.len() == parts@.len(),
        forall|k: int|
            0 <= k < hold.len() ==> #[trigger] hold[k] == meaning::holds(q, parts@[k], alone),
    ensures
        meaning::holds(q, of, alone) == (exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    if meaning::holds(q, of, alone) {
        let i = choose|i: int|
            0 <= i < parts@.len() && meaning::holds(q, #[trigger] parts@[i], alone);
        assert(hold[i]);
    }
    if exists|i: int| 0 <= i < hold.len() && hold[i] {
        let i = choose|i: int| 0 <= i < hold.len() && hold[i];
        match of.says {
            Says::Any(them) => assert(meaning::holds(q, them@[i], alone)),
            _ => {},
        }
    }
}

/// A comparison of all of several fields.
proof fn lemma_every(
    q: Asked,
    of: Part,
    left: Part,
    fields: Seq<Part>,
    sign: Sign,
    with: Against,
    hold: Seq<bool>,
)
    requires
        of.says matches Says::Compare(a, s, b) && *a == left && s == sign && b == with,
        left.says matches Says::Each(true, them) && them@ == fields,
        meaning::refused(q, sign, of.at) is None,
        hold.len() == fields.len(),
        forall|k: int|
            0 <= k < hold.len() ==> #[trigger] hold[k] == one_of(q, fields[k], sign, with, of.at),
    ensures
        meaning::holds(q, of, false) == (forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    if meaning::holds(q, of, false) {
        assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
            let field = fields[i];
            assert(one_of(q, field, sign, with, of.at));
        }
    }
    if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
        assert forall|i: int| 0 <= i < fields.len() implies one_of(
            q,
            #[trigger] fields[i],
            sign,
            with,
            of.at,
        ) by {
            assert(hold[i]);
        }
    }
}

/// A comparison of one of several fields.
proof fn lemma_some(
    q: Asked,
    of: Part,
    left: Part,
    fields: Seq<Part>,
    sign: Sign,
    with: Against,
    hold: Seq<bool>,
)
    requires
        of.says matches Says::Compare(a, s, b) && *a == left && s == sign && b == with,
        left.says matches Says::Each(false, them) && them@ == fields,
        meaning::refused(q, sign, of.at) is None,
        hold.len() == fields.len(),
        forall|k: int|
            0 <= k < hold.len() ==> #[trigger] hold[k] == one_of(q, fields[k], sign, with, of.at),
    ensures
        meaning::holds(q, of, false) == (exists|i: int| 0 <= i < hold.len() && hold[i]),
{
    if meaning::holds(q, of, false) {
        let i = choose|i: int|
            0 <= i < fields.len() && one_of(q, #[trigger] fields[i], sign, with, of.at);
        assert(hold[i]);
    }
    if exists|i: int| 0 <= i < hold.len() && hold[i] {
        let i = choose|i: int| 0 <= i < hold.len() && hold[i];
        assert(one_of(q, fields[i], sign, with, of.at));
    }
}

/// The values of the arguments of a call are those of the arguments.
proof fn lemma_arguments(q: Asked, of: Part, args: Seq<Part>)
    requires
        of.says matches Says::Call(_, _, xs) && xs@ == args,
    ensures
        meaning::arguments(q, of).len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> #[trigger] meaning::arguments(q, of)[i] == meaning::value(
                q,
                args[i],
            ),
{
}

/// A function that is a test is true where its test is.
proof fn lemma_tested(
    q: Asked,
    of: Part,
    alone: bool,
    f: Function,
    name: Seq<char>,
    args: Seq<Part>,
    vs: Seq<Value>,
    t: Value,
)
    requires
        of.says matches Says::Call(g, n, xs) && g == f && n@ == name && xs@ == args,
        meaning::tested(q, f, args, vs) is Some,
        meaning::made(q, of) == meaning::called(q, f, name, args, vs, t, of.at),
    ensures
        meaning::holds(q, of, alone) == meaning::tested(q, f, args, vs)->0,
{
    let so = meaning::tested(q, f, args, vs)->0;
    assert(meaning::made(q, of) == Value::Bool(so));
    assert(meaning::kind_of(of) == Some(Kind::Bool));
    lemma_truth(meaning::maybe_nan(of), so);
}

/// A function that asks something of a list is true where the answer is, and not where
/// there is none.
proof fn lemma_asked(q: Asked, of: Part, alone: bool, so: bool)
    requires
        of.says matches Says::Over(d, ..) && (d is Any || d is All),
        meaning::made(q, of) == Value::Bool(so) || meaning::made(q, of) is Missing && !so,
    ensures
        meaning::holds(q, of, alone) == so,
{
    assert(meaning::kind_of(of) == Some(Kind::Bool));
    lemma_truth(meaning::maybe_nan(of), so);
}

/// A `true` or `false` is as true as it says.
proof fn lemma_truth(nan: bool, so: bool)
    ensures
        meaning::truthy(nan, Value::Bool(so)) == so,
{
    reveal_with_fuel(key, 2);
}

/// A whole number other than 0 is none.
proof fn lemma_int_not_zero(n: int)
    requires
        n != 0,
    ensures
        !meaning::is_zero(Value::Int(n)),
{
    reveal_with_fuel(key, 2);
    lemma_two_to(1074);
    let unit = two_to(1074) as int;
    assert(n * unit != 0) by (nonlinear_arith)
        requires
            n != 0,
            unit > 0,
    ;
}

/// A double that is neither 0 nor -0 is no 0.
proof fn lemma_real_not_zero(bits: u64)
    requires
        bits != 0,
        bits != 0x8000_0000_0000_0000u64,
    ensures
        !meaning::is_zero(Value::Real(bits)),
{
    reveal_with_fuel(key, 2);
    let size: u64 = bits & 0x7fff_ffff_ffff_ffffu64;
    assert(size != 0) by (bit_vector)
        requires
            bits != 0,
            bits != 0x8000_0000_0000_0000u64,
            size == bits & 0x7fff_ffff_ffff_ffffu64,
    ;
    assert(bits & 0x7fff_ffff_ffff_ffffu64 == bits % 0x8000_0000_0000_0000u64) by (bit_vector);
    lemma_powers();
    let power = bits as nat / two_to(52) % 2048;
    let digits = bits as nat % two_to(52);
    if power == 0 {
        assert(digits != 0) by (nonlinear_arith)
            requires
                bits as nat % 0x8000_0000_0000_0000 != 0,
                power == bits as nat / 0x10_0000_0000_0000 % 2048,
                power == 0,
                digits == bits as nat % 0x10_0000_0000_0000,
        ;
    } else {
        lemma_two_to((power - 1) as nat);
        let low = two_to(52) + digits;
        let high = two_to((power - 1) as nat);
        assert(low * high != 0) by (nonlinear_arith)
            requires
                low > 0,
                high > 0,
        ;
    }
}

/// A power of 2 is above 0.
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

/// The powers of 2 at which a double is cut.
proof fn lemma_powers()
    ensures
        two_to(52) == 0x10_0000_0000_0000,
        two_to(63) == 0x8000_0000_0000_0000,
{
    assert(two_to(52) == 0x10_0000_0000_0000 && two_to(63) == 0x8000_0000_0000_0000)
        by (compute_only);
}

} // verus!
