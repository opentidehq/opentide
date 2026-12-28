//! What the lowerings make their predicates and terms with: each at its place, and
//! the connectives of two values.
//!
//! What is proved: each of these is true of a row exactly when its parts say so, in
//! every world a module is read in. An event is found or it is not, so a language
//! whose tests have two values needs no other.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    each_says, lemma_dressed, lemma_dressed_plan, lemma_dressed_term, plainly, says, says_plan,
    says_term,
};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_all_tells, lemma_any_tells, lemma_literal_tells, lemma_not_tells, lemma_present_tells,
    tells, there, true_when, worth,
};
use crate::words::Truth;

verus! {

/// Whether each of some predicates is true exactly when these are.
pub open spec fn each_when(w: World, of: Seq<Predicate>, at: Scope, hold: Seq<bool>) -> bool {
    &&& of.len() == hold.len()
    &&& forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i])
}

/// The same of what they are read as.
pub proof fn lemma_each_when(
    w: World,
    of: Seq<Predicate>,
    ps: Seq<means::Predicate>,
    at: Scope,
    hold: Seq<bool>,
)
    requires
        each_when(w, of, at, hold),
        each_says(of, ps),
    ensures
        forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i]),
{
    assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
        assert(true_when(w, of[i], at, hold[i]));
    }
}

} // verus!
/// A predicate at its place.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(of.formal(), p),
        get(r.formal(), "from"@) == get(of.formal(), "from"@),
)]
pub fn put(s: &Session<'_>, of: Predicate, at: ByteSpan) -> Predicate {
    let r = of.at(s.place(at), s.via());
    proof! {
        reveal_strlit("from");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        assert("from"@.len() == 4 && "at"@.len() == 2 && "via"@.len() == 3 && "written"@.len() == 7);
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies says(of.formal(), p) by {
            lemma_dressed(r.formal(), of.formal(), p);
        }
    }
    r
}

/// A term at its place.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        plainly(r.formal()),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(of.formal(), x),
)]
pub fn plain_term(s: &Session<'_>, of: Term, at: ByteSpan) -> Term {
    let r = of.at(s.place(at), s.via());
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(of.formal(), x) by {
            lemma_dressed_term(r.formal(), of.formal(), x);
        }
    }
    r
}

/// The same of any term.
#[verus_spec(r =>
    ensures
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(of.formal(), x),
)]
pub fn term(s: &Session<'_>, of: Term, at: ByteSpan) -> Term {
    let r = of.at(s.place(at), s.via());
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(of.formal(), x) by {
            lemma_dressed_term(r.formal(), of.formal(), x);
        }
    }
    r
}

/// All of some.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, hold: Seq<bool>|
            #[trigger] each_when(w, of@, here, hold) ==> true_when(w, r, here, forall|i: int| 0 <= i < hold.len() ==> hold[i]),
)]
pub fn all(s: &Session<'_>, of: Vec<Predicate>, at: ByteSpan) -> Predicate {
    proof_decl! { let ghost given = of@; }
    let made = Predicate::all(of);
    let r = put(s, made, at);
    proof! {
        assert forall|w: World, here: Scope, hold: Seq<bool>|
            #[trigger] each_when(w, given, here, hold) implies true_when(w, r, here, forall|i: int| 0 <= i < hold.len() ==> hold[i]) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, forall|i: int| 0 <= i < hold.len() ==> hold[i]) by {
                assert(says(made.formal(), p));
                lemma_each_when(w, given, p->All_0, here, hold);
                lemma_all_tells(w, p->All_0, here, hold);
            }
        }
    }
    r
}

/// One of some, or more.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, hold: Seq<bool>|
            #[trigger] each_when(w, of@, here, hold) ==> true_when(w, r, here, exists|i: int| 0 <= i < hold.len() && hold[i]),
)]
pub fn any(s: &Session<'_>, of: Vec<Predicate>, at: ByteSpan) -> Predicate {
    proof_decl! { let ghost given = of@; }
    let made = Predicate::some_of(of);
    let r = put(s, made, at);
    proof! {
        assert forall|w: World, here: Scope, hold: Seq<bool>|
            #[trigger] each_when(w, given, here, hold) implies true_when(w, r, here, exists|i: int| 0 <= i < hold.len() && hold[i]) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, exists|i: int| 0 <= i < hold.len() && hold[i]) by {
                assert(says(made.formal(), p));
                lemma_each_when(w, given, p->Any_0, here, hold);
                lemma_any_tells(w, p->Any_0, here, hold);
            }
        }
    }
    r
}

/// Both of two.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, x: bool, y: bool|
            #![trigger true_when(w, a, here, x), true_when(w, b, here, y)]
            true_when(w, a, here, x) && true_when(w, b, here, y) ==> true_when(w, r, here, x && y),
)]
pub fn both(s: &Session<'_>, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
    let of = vec![a, b];
    proof_decl! { let ghost given = of@; }
    let r = all(s, of, at);
    proof! {
        assert forall|w: World, here: Scope, x: bool, y: bool|
            #![trigger true_when(w, a, here, x), true_when(w, b, here, y)]
            true_when(w, a, here, x) && true_when(w, b, here, y) implies true_when(w, r, here, x && y) by {
            let hold = seq![x, y];
            assert(given =~= seq![a, b]);
            assert(each_when(w, given, here, hold));
            assert(hold[0] == x && hold[1] == y);
            assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (x && y));
        }
    }
    r
}

/// What does not hold: a missing field fails a test, so what negates it takes
/// the event.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, x: bool| #[trigger] true_when(w, of, here, x) ==> true_when(w, r, here, !x),
)]
pub fn not(s: &Session<'_>, of: Predicate, at: ByteSpan) -> Predicate {
    let settled = Predicate::settle(of);
    let inner = put(s, settled, at);
    let made = Predicate::not(inner);
    let r = put(s, made, at);
    proof! {
        assert forall|w: World, here: Scope, x: bool| #[trigger] true_when(w, of, here, x) implies true_when(w, r, here, !x) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, !x) by {
                assert(says(made.formal(), p));
                let q = *p->Not_0;
                assert(says(inner.formal(), q));
                assert(says(settled.formal(), q));
                lemma_not_tells(w, *q->Settle_0, here, x);
            }
        }
    }
    r
}

/// Every event, or none.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope| #[trigger] true_when(w, r, here, is),
)]
pub fn literal(s: &Session<'_>, is: bool, at: ByteSpan) -> Predicate {
    let truth = if is { Truth::True } else { Truth::False };
    let made = Predicate::literal(truth);
    let r = put(s, made, at);
    proof! {
        assert forall|w: World, here: Scope| #[trigger] true_when(w, r, here, is) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, is) by {
                assert(says(made.formal(), p));
                lemma_literal_tells(w, truth, here);
            }
        }
    }
    r
}

/// Whether a term has a value.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> true_when(w, r, here, there(v)),
)]
pub fn present(s: &Session<'_>, of: Term, at: ByteSpan) -> Predicate {
    let made = Predicate::present(of);
    let r = put(s, made, at);
    proof! {
        assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) implies true_when(w, r, here, there(v)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, there(v)) by {
                assert(says(made.formal(), p));
                lemma_present_tells(w, p->Present_0, here, v);
            }
        }
    }
    r
}

/// A plan at its place.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> says_plan(of.formal(), p),
)]
pub fn plan(s: &Session<'_>, of: Plan, at: ByteSpan) -> Plan {
    let r = of.at(s.place(at), s.via());
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies says_plan(of.formal(), p) by {
            lemma_dressed_plan(r.formal(), of.formal(), p);
        }
    }
    r
}
