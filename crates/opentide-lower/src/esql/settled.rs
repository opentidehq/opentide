//! What a column holds of a list that a call gives: the value where the list has one, and
//! nothing where it has none. The rows of the conversions, of `SPLIT` and of
//! `MV_DEDUPE`, `MV_INTERSECTION` and `MV_DIFFERENCE` give a list for one value too.

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, get as item, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
use vstd::prelude::*;

use super::expr::whole;
#[cfg(verus_keep_ghost)]
use super::fits::fits_64;
#[cfg(verus_keep_ghost)]
use super::lists_proof::{lemma_above, lemma_listing};
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::texts_proof::{lemma_call_as_read, lemma_function_get, lemma_no_column};
use crate::called::size;
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, how_many, lemma_call_worth, made_call};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{cases_say, each, plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, tells, worth};
use crate::words::Truth;

verus! {

/// A list that a call gives, of values that are there and no lists, or nothing.
pub(super) open spec fn plain_items(v: Value) -> bool {
    v is Missing || (v matches Value::List(items) && fits_64(items.len() as int) && forall|i: int|
        0 <= i < items.len() ==> !((#[trigger] items[i]) is List) && !(items[i] is Missing))
}

/// Whether a term is worth what a column holds of what another is worth. `alone` says
/// that it is asked of lists of one value at most.
pub(super) open spec fn settles(of: Term, r: Term, alone: bool) -> bool {
    &&& plainly(r.formal())
    &&& get(r.formal(), "const"@) is None
    &&& get(r.formal(), "field"@) is None
    &&& get(r.formal(), "bool"@) is None
    &&& forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, of, at, v) && plain_items(v) && (alone ==> !(meaning::held(v) is List)) ==> worth(
            w,
            r,
            at,
            meaning::held(v),
        )
}

/// What the first of such a list is.
pub(super) open spec fn first_in(v: Value) -> Value {
    if v matches Value::List(items) && items.len() > 0 {
        v->List_0[0]
    } else {
        Value::Missing
    }
}

/// `get(list, 0)` of such a list is its first value.
#[verifier::spinoff_prover]
proof fn lemma_first(w: World, at: Scope, of: Term, place: Term, r: Term, v: Value)
    requires
        worth(w, of, at, v),
        worth(w, place, at, Value::Int(0)),
        made_call(r, means::Function::Get, seq![of, place]),
        plain_items(v),
    ensures
        worth(w, r, at, first_in(v)),
{
    let args = seq![v, Value::Int(0)];
    let got = first_in(v);
    assert(comes_out(w.env, means::Function::Get, args, got)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(got) by {
            if v is Missing {
                assert(args[0] is Missing);
                reveal(call);
            } else {
                assert(!some_missing(args));
                lemma_call_as_read(w.env, means::Function::Get, args, inner);
                lemma_function_get(w.env, args, inner);
                assert(one(Value::Int(0)) == Value::Int(0));
                assert(item(v, Value::Int(0)) == got);
            }
        }
    }
    lemma_call_worth(w, r, means::Function::Get, seq![of, place], at, args, got);
}

/// A choice of one case and of another term where that does not hold.
#[verifier::spinoff_prover]
proof fn lemma_choose_either(
    w: World,
    r: Term,
    there: Predicate,
    found: Term,
    other: Term,
    at: Scope,
    holds: bool,
    v: Value,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, no) && cases_say(
                seq![(there, found)],
                ps,
            ) && (no matches Some(no) && says_term(other.formal(), *no))),
        forall|p: means::Predicate| #[trigger] says(there.formal(), p) ==> tells(w, p, at, holds),
        holds ==> worth(w, found, at, v),
        !holds ==> worth(w, other, at, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let ps = x->Choose_0;
        let no = x->Choose_1;
        assert(seq![(there, found)][0] == (there, found));
        assert(says(there.formal(), ps[0].0));
        assert(says_term(found.formal(), ps[0].1));
        assert(tells(w, ps[0].0, at, holds));
        if holds {
            assert(gives(w, ps[0].1, at, v));
        } else {
            assert(gives(w, *(no->0), at, v));
        }
        reveal(tells);
        reveal(gives);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            let first = here.part(0);
            assert(alike(first, at));
            assert(pred(w, ps[0].0, first) matches Ok(t) && (t is True <==> holds));
            assert(ps.len() == 1);
            assert(alike(here.part(1), at));
            opentide_semantics::spelled::lemma_case(w, ps, here, 1);
            opentide_semantics::spelled::lemma_case(w, ps, here, 0);
            opentide_semantics::spelled::lemma_choose(w, ps, no, here);
        }
    }
}

/// What a column holds of such a list, by how many values it has.
pub(super) proof fn lemma_held_of(v: Value)
    requires
        plain_items(v),
    ensures
        meaning::held(v) == if listed(v).len() > 1 {
            v
        } else {
            first_in(v)
        },
{
    reveal_with_fuel(one, 3);
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(!(items[0] is List));
            assert(one(v) == items[0]);
        } else if items.len() == 0 {
            assert(items =~= Seq::empty());
        } else {
            assert(one(v) == v);
            assert(v != Value::List(Seq::empty())) by {
                assert(v->List_0.len() > 0);
            }
        }
    }
}

} // verus!

/// What a column holds of a list that a call gives. `alone` says that the list has one
/// value at most, and then it is written once.
#[verus_verify]
#[verus_spec(r =>
    ensures
        settles(of, r, alone),
)]
pub(super) fn settled(of: Term, alone: bool) -> Term {
    proof_decl! { let ghost list = of; }
    let again = of.again();
    proof_decl! { let ghost same = again; }
    let place = whole(0);
    proof_decl! { let ghost begin = place; }
    let two = vec![again, place];
    proof_decl! { let ghost given = two@; }
    let first = Term::call("get", two);
    proof_decl! { let ghost got = first; }
    proof! {
        reveal_strlit("get");
        lemma_listing(first, "get"@, given);
        lemma_no_column(first.formal(), "get"@, each(given));
        assert(given =~= seq![same, begin]);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, list, at, v) && plain_items(v)
            implies worth(w, got, at, first_in(v)) by {
            assert(worth(w, same, at, v));
            lemma_first(w, at, same, begin, got, v);
        }
    }
    if alone {
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, list, at, v)
                && plain_items(v) && !(meaning::held(v) is List) implies worth(w, first, at, meaning::held(v)) by {
                lemma_held_of(v);
            }
        }
        return first;
    }
    let third = of.again();
    proof_decl! { let ghost counting = third; }
    let count = size(third);
    let limit = whole(1);
    proof_decl! {
        let ghost counted = count;
        let ghost single = limit;
    }
    let taken = vec![limit];
    proof! { assert(taken@ =~= seq![single]); }
    let several = Predicate::test(count, Op::Gt, taken, Truth::False);
    proof_decl! { let ghost asked = several; }
    let cases = vec![(several, of)];
    proof! { assert(cases@ =~= seq![(asked, list)]); }
    let r = Term::choose(cases, Some(first));
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, list, at, v) && plain_items(v)
            implies worth(w, r, at, meaning::held(v)) by {
            let many = v is List && listed(v).len() > 1;
            assert(worth(w, counting, at, v));
            assert(worth(w, counted, at, how_many(v)));
            assert forall|p: means::Predicate| #[trigger] says(asked.formal(), p) implies tells(w, p, at, many) by {
                lemma_above(w, at, asked, counted, single, how_many(v), 1, p);
            }
            lemma_held_of(v);
            assert(worth(w, got, at, first_in(v)));
            lemma_choose_either(w, r, asked, list, got, at, many, meaning::held(v));
        }
    }
    r
}
