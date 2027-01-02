//! Why no argument of a box stops the row, or the run, that it is asked in.
//!
//! What is proved: a term that has a value wherever it is asked, in any row (`calm`), stops
//! nothing, so a box whose arguments are such terms is asked (`lemma_never_stop`). Any row,
//! and not only one of the flow: a box that answers all at once has its arguments asked at
//! the place of its stage.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, arguments, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::flow::boxes::never_stop;
#[cfg(verus_keep_ghost)]
use super::meaning::Asked;
use crate::called;
#[cfg(verus_keep_ghost)]
use crate::called::{bare, lemma_call_worth};
#[cfg(verus_keep_ghost)]
use crate::form::Argument;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, arguments_say, plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, worth};

verus! {

/// Whether a term has some value at a place.
pub(super) open spec fn has_worth(w: World, of: Term, at: Scope) -> bool {
    exists|v: Value| #[trigger] worth(w, of, at, v)
}

/// Whether a term has some value wherever it is asked.
#[verifier::opaque]
pub(super) open spec fn calm(of: Term) -> bool {
    forall|w: World, at: Scope| #[trigger] has_worth(w, of, at)
}

/// The same of an argument of a box. One without a name has to have the shape of a term.
pub(super) open spec fn calm_argument(of: Argument) -> bool {
    match of {
        Argument::Row => true,
        Argument::Of(t) => plainly(t.formal()) && calm(t),
        Argument::Named(_, t) => calm(t),
    }
}

/// Such arguments stop nothing.
pub(super) proof fn lemma_never_stop(names: Names, args: Seq<Argument>)
    requires
        forall|i: int| 0 <= i < args.len() ==> calm_argument(#[trigger] args[i]),
    ensures
        never_stop(names, args),
{
    assert forall|w: World, here: Scope, xs: Seq<means::Argument>|
        has_plans(w, names) && arguments_say(args, xs) implies #[trigger] arguments(
        w,
        xs,
        here,
    ) is Ok by {
        assert forall|i: int| 0 <= i < xs.len() implies (match #[trigger] xs[i] {
            means::Argument::Row => true,
            means::Argument::Term(_, x) => term(w, x, here.part(i as nat)) is Ok,
        }) by {
            assert(argument_says(args[i], xs[i]));
            assert(calm_argument(args[i]));
            lemma_calm_goes_on(w, args[i], xs[i], here.part(i as nat));
        }
        reveal(arguments);
        reveal(term);
        assert forall|f: spec_fn(int) -> Fate<Value>|
            (forall|i: int| 0 <= i < xs.len() ==> (#[trigger] f(i)) is Ok) implies #[trigger] each(
            xs.len(),
            f,
        ) is Ok by {
            lemma_each(xs.len(), f);
        }
    }
}

proof fn lemma_calm_goes_on(w: World, of: Argument, is: means::Argument, at: Scope)
    requires
        argument_says(of, is),
        calm_argument(of),
    ensures
        is matches means::Argument::Term(_, x) ==> term(w, x, at) is Ok,
{
    reveal(calm);
    reveal(gives);
    if let means::Argument::Term(_, x) = is {
        let t = match of {
            Argument::Of(t) => t,
            Argument::Named(_, t) => t,
            Argument::Row => arbitrary(),
        };
        assert(has_worth(w, t, at));
        let v = choose|v: Value| #[trigger] worth(w, t, at, v);
        assert(says_term(t.formal(), x));
        assert(gives(w, x, at, v));
        assert(alike(at, at));
    }
}

/// A term that has one value at each place is calm.
pub(super) proof fn lemma_calm_worth(of: Term, value: spec_fn(World, Scope) -> Value)
    requires
        forall|w: World, at: Scope| #[trigger] worth(w, of, at, value(w, at)),
    ensures
        calm(of),
{
    reveal(calm);
    assert forall|w: World, at: Scope| #[trigger] has_worth(w, of, at) by {
        assert(worth(w, of, at, value(w, at)));
    }
}

/// What is asked of a row, of which only the row is known.
pub(super) open spec fn of_row(at: Scope) -> Asked {
    Asked { row: at.row, ..arbitrary() }
}

/// An element is calm: where none of its name is looked at, it is `missing`.
pub(super) proof fn lemma_calm_element(of: Term, name: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Element(name),
    ensures
        calm(of),
{
    let value = |w: World, at: Scope|
        if at.elements.contains_key(name) {
            at.elements[name]
        } else {
            Value::Missing
        };
    assert forall|w: World, at: Scope| #[trigger] worth(w, of, at, value(w, at)) by {
        assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
            w,
            x,
            at,
            value(w, at),
        ) by {
            reveal(gives);
            reveal(term);
        }
    }
    lemma_calm_worth(of, value);
}

/// The same of a term at its place.
pub(super) proof fn lemma_calm_placed(of: Term, bare: Term)
    requires
        calm(bare),
        forall|x: means::Term| #[trigger] says_term(of.formal(), x) ==> says_term(bare.formal(), x),
    ensures
        calm(of),
{
    reveal(calm);
    assert forall|w: World, at: Scope| #[trigger] has_worth(w, of, at) by {
        assert(has_worth(w, bare, at));
        let v = choose|v: Value| #[trigger] worth(w, bare, at, v);
        assert(worth(w, of, at, v));
    }
}

/// `list` is the function of that name.
proof fn lemma_list_named()
    ensures
        bare("list"@) == Some(means::Function::List),
{
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("size");
    reveal_strlit("list");
    assert("split"@.len() == 5 && "list"@.len() == 4);
    assert("join"@[0] == 'j' && "size"@[0] == 's' && "list"@[0] == 'l');
}

} // verus!

/// Some values as one, a list.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> calm(#[trigger] of@[i]),
    ensures
        plainly(r.formal()),
        calm(r),
)]
pub(super) fn calm_list(of: Vec<Term>) -> Term {
    proof_decl! { let ghost given = of@; }
    proof! { lemma_list_named(); }
    let r = called::plain_call("list", of);
    proof! {
        lemma_list_named();
        let values = |w: World, at: Scope| Seq::new(given.len(), |i: int| choose|v: Value| #[trigger] worth(w, given[i], at, v));
        let value = |w: World, at: Scope| Value::List(present(values(w, at)));
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, value(w, at)) by {
            let vs = values(w, at);
            assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, vs[i]) by {
                reveal(calm);
                assert(calm(given[i]));
                assert(has_worth(w, given[i], at));
            }
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, means::Function::List, vs, false, inner) == Ok::<Value, Stop>(value(w, at)) by {
                called::lemma_list(w.env, vs, inner);
            }
            assert(bare("list"@) == Some(means::Function::List)) by { lemma_list_named(); }
            lemma_call_worth(w, r, means::Function::List, given, at, vs, value(w, at));
        }
        lemma_calm_worth(r, value);
    }
    r
}
