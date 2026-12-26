//! The box of a test that only the host can answer, or that Falco refuses.
//!
//! What is proved: it comes to what the host answers of just the values
//! [`meaning::host_says`](super::meaning) names, and always to one of the two.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth as Said;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::field::Cannot;
#[cfg(verus_keep_ghost)]
use super::field::beyond;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Beyond, asked_so, host_says};
use super::stand::Place;
#[cfg(verus_keep_ghost)]
use super::stand::speaks_of;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, lemma_dressed_term, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    May, argument_gives, comes_to, lemma_box_comes, lemma_settled, lemma_wider, may_be, settled,
    some_answer,
};
#[cfg(verus_keep_ghost)]
use crate::told::{true_when, worth};
use crate::words::OnFailure;

verus! {

/// The outcomes in which a truth is one of these.
pub open spec fn out(may: spec_fn(bool) -> bool) -> May {
    |f: Fate<Said>| f matches Ok(t) && may(t is True)
}

/// Whether a predicate is always true or not, one that it may be.
pub open spec fn comes(w: World, r: Predicate, at: Scope, may: spec_fn(bool) -> bool) -> bool {
    may_be(w, r, at, out(may))
}

/// What may be less may be more.
pub proof fn lemma_comes_wider(
    w: World,
    r: Predicate,
    at: Scope,
    may: spec_fn(bool) -> bool,
    more: spec_fn(bool) -> bool,
)
    requires
        comes(w, r, at, may),
        forall|b: bool| #[trigger] may(b) ==> more(b),
    ensures
        comes(w, r, at, more),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        out(more),
    ) by {
        lemma_wider(w, p, at, out(may), out(more));
    }
}

/// What tells that something holds comes to that.
pub proof fn lemma_true_comes(w: World, r: Predicate, at: Scope, holds: bool)
    requires
        true_when(w, r, at, holds),
    ensures
        comes(w, r, at, |b: bool| b == holds),
{
    let may = |b: bool| b == holds;
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        out(may),
    ) by {
        lemma_settled(w, p, at, holds);
        lemma_wider(w, p, at, settled(holds), out(may));
    }
}

/// Whether an argument of a box has this value.
pub open spec fn argued(w: World, of: Argument, at: Scope, v: Value) -> bool {
    match of {
        Argument::Row => v == Value::Map(visible(at.row)),
        Argument::Of(term) => plainly(term.formal()) && worth(w, term, at, v),
        Argument::Named(..) => false,
    }
}

/// Whether some have these.
pub open spec fn all_argued(w: World, of: Seq<Argument>, at: Scope, vs: Seq<Value>) -> bool {
    &&& of.len() == vs.len()
    &&& forall|i: int| 0 <= i < of.len() ==> argued(w, #[trigger] of[i], at, vs[i])
}

/// Whether a predicate is what the host answers of the values of these.
pub open spec fn answers(r: Predicate, by: Beyond, args: Seq<Argument>) -> bool {
    forall|q: Asked, w: World, at: Scope, vs: Seq<Value>|
        #![trigger speaks_of(q, w, at), all_argued(w, args, at, vs)]
        speaks_of(q, w, at) && all_argued(w, args, at, vs) ==> comes(
            w,
            r,
            at,
            |b: bool| host_says(q, by, vs, b),
        )
}

} // verus!

/// The box of what is no term, over what it reads.
#[verus_spec(r =>
    ensures
        answers(r, beyond(*of), args@),
)]
pub(super) fn host(of: &Cannot, args: Vec<Argument>, place: Place<'_>) -> Predicate {
    proof_decl! { let ghost given = args@; }
    let mut made = of.over(args);
    // A condition is true or false: where the host has no answer it is false.
    made.on_failure = Some(OnFailure::Missing);
    proof_decl! { let ghost of_box = made; }
    let first = Term::boxed(made);
    let term = first.at(place.at, place.via);
    let truth = Predicate::truth(term);
    let r = place.put(truth);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, vs: Seq<Value>|
            #![trigger speaks_of(q, w, at), all_argued(w, given, at, vs)]
            speaks_of(q, w, at) && all_argued(w, given, at, vs) implies comes(w, r, at, |b: bool| host_says(q, beyond(*of), vs, b)) by {
            let may = |b: bool| host_says(q, beyond(*of), vs, b);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, out(may)) by {
                assert(says(truth.formal(), p));
                let x = p->Truth_0;
                assert(says_term(term.formal(), x));
                lemma_dressed_term(term.formal(), first.formal(), x);
                assert(says_term(first.formal(), x));
                let call = x->Opaque_0;
                assert(box_says(of_box, call));
                assert(of_box.args@ == given);
                assert forall|i: int| 0 <= i < vs.len() implies argument_gives(w, #[trigger] call.args[i], at, vs[i]) by {
                    assert(argument_says(given[i], call.args[i]));
                    assert(argued(w, given[i], at, vs[i]));
                }
                lemma_box_comes(w, call, at, vs);
                assert forall|f: Fate<Said>| #[trigger] some_answer(w.env, call, vs)(f) implies out(may)(f) by {
                    let ask = choose|ask: Ask| #[trigger] crate::told::exact::asked(ask, call, vs) && f == crate::told::exact::answered(w.env, ask);
                    assert(asked_so(ask, beyond(*of), vs));
                    reveal(opentide_semantics::meaning::reply);
                }
                lemma_wider(w, p, at, some_answer(w.env, call, vs), out(may));
            }
        }
    }
    r
}
