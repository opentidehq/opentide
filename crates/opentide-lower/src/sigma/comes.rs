//! What a predicate of a rule comes to, where a product may have a say in it: the parts that
//! Sigma does not define are asked of a product, which may answer anything, or stop the event.
//!
//! `entry`'s `known` is the case of one truth value. What is proved here is that a connective, a
//! place and a question to a product come to what `meaning` says of them.
use opentide_core::ByteSpan;
use vstd::prelude::*;

use super::entry::put;
#[cfg(verus_keep_ghost)]
use super::entry::{Tells, known};
#[cfg(verus_keep_ghost)]
use super::kinds::fits;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, condition, entry_says, event, expression, filter_says, finds, is_asked, keywords,
    list_says, product_says, search,
};
#[cfg(verus_keep_ghost)]
use super::modifier::Modifier;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, dressed, each_says, plainly, says, says_term};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    May, all_of, any_of, argument_gives, comes_to, lemma_all_comes, lemma_any_comes,
    lemma_box_comes, lemma_dressed_may, lemma_not_comes, lemma_wider, may_be, not_of, only,
    some_answer,
};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use crate::words::Dialect;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::{Condition, Detection, Expr, Field, Filter, Of, Search, Value as Given};

verus! {

/// What something says of what is asked: every outcome there may be.
#[cfg(verus_keep_ghost)]
pub(super) type Says = spec_fn(Asked) -> May;

/// Whether a predicate comes to one of those outcomes, for every event and product.
#[verifier::opaque]
pub(super) open spec fn comes(r: Predicate, dialect: Dialect, says: Says) -> bool {
    forall|q: Asked, w: World, at: Scope| #[trigger]
        fits(q, w, at, dialect) ==> may_be(w, r, at, says(q))
}

/// What has one outcome has those.
pub(super) proof fn lemma_known_comes(r: Predicate, dialect: Dialect, tells: Tells, says: Says)
    requires
        known(r, dialect, tells),
        forall|q: Asked, f: Fate<Truth>|
            #![trigger says(q)(f)]
            q.regex == dialect && only(tells(q))(f) ==> says(q)(f),
    ensures
        comes(r, dialect, says),
{
    reveal(known);
    reveal(comes);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        says(q),
    ) by {
        assert forall|p: means::Predicate| #[trigger]
            crate::made::says(r.formal(), p) implies comes_to(w, p, at, says(q)) by {
            lemma_wider(w, p, at, only(tells(q)), says(q));
        }
    }
}

/// What may be less may be more.
pub(super) proof fn lemma_comes_wider(r: Predicate, dialect: Dialect, a: Says, b: Says)
    requires
        comes(r, dialect, a),
        forall|q: Asked, f: Fate<Truth>| q.regex == dialect && #[trigger] a(q)(f) ==> b(q)(f),
    ensures
        comes(r, dialect, b),
{
    reveal(comes);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        b(q),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            b(q),
        ) by {
            lemma_wider(w, p, at, a(q), b(q));
        }
    }
}

/// Where a predicate stands changes nothing of what it comes to.
pub(super) proof fn lemma_comes_put(r: Predicate, from: Predicate, dialect: Dialect, says: Says)
    requires
        dressed(r.formal(), from.formal()),
        comes(from, dialect, says),
    ensures
        comes(r, dialect, says),
{
    reveal(comes);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        says(q),
    ) by {
        lemma_dressed_may(w, r, from, at, says(q));
    }
}

/// `not` turns what a predicate comes to.
pub(super) proof fn lemma_comes_not(r: Predicate, of: Predicate, dialect: Dialect, a: Says)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Not(q) && says(of.formal(), *q)),
        comes(of, dialect, a),
    ensures
        comes(r, dialect, turned(a)),
{
    reveal(comes);
    let b = turned(a);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        b(q),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            b(q),
        ) by {
            lemma_not_comes(w, *p->Not_0, at, a(q));
        }
    }
}

/// What each of some predicates comes to, by their places.
#[cfg(verus_keep_ghost)]
pub(super) type Each = spec_fn(Asked, int) -> May;

/// Whether each comes to what it is said to.
pub(super) open spec fn each_comes(parts: Seq<Predicate>, dialect: Dialect, each: Each) -> bool {
    forall|i: int|
        0 <= i < parts.len() ==> comes(#[trigger] parts[i], dialect, nth_say(each, i))
}

/// The outcomes of each, for one event.
pub(super) open spec fn outcomes(q: Asked, n: nat, each: Each) -> Seq<May> {
    Seq::new(n, |i: int| each(q, i))
}

/// The parts of a connective come to what each is said to.
proof fn lemma_parts(
    parts: Seq<Predicate>,
    ps: Seq<means::Predicate>,
    dialect: Dialect,
    each: Each,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        fits(q, w, at, dialect),
        each_says(parts, ps),
        each_comes(parts, dialect, each),
    ensures
        ps.len() == parts.len(),
        forall|i: int|
            0 <= i < ps.len() ==> comes_to(
                w,
                #[trigger] ps[i],
                at,
                outcomes(q, parts.len(), each)[i],
            ),
{
    reveal(comes);
    assert forall|i: int| 0 <= i < ps.len() implies comes_to(
        w,
        #[trigger] ps[i],
        at,
        outcomes(q, parts.len(), each)[i],
    ) by {
        assert(comes(parts[i], dialect, nth_say(each, i)));
        assert(says(parts[i].formal(), ps[i]));
        assert(may_be(w, parts[i], at, each(q, i)));
    }
}

/// `all` comes to what its parts join to.
pub(super) proof fn lemma_comes_all(
    r: Predicate,
    parts: Seq<Predicate>,
    dialect: Dialect,
    each: Each,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(parts, ps)),
        each_comes(parts, dialect, each),
    ensures
        comes(r, dialect, all_say(parts.len(), each)),
{
    reveal(comes);
    let b = all_say(parts.len(), each);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        b(q),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            b(q),
        ) by {
            let ps = p->All_0;
            lemma_parts(parts, ps, dialect, each, q, w, at);
            lemma_all_comes(w, ps, at, outcomes(q, parts.len(), each));
        }
    }
}

/// `any` comes to what its parts join to.
pub(super) proof fn lemma_comes_any(
    r: Predicate,
    parts: Seq<Predicate>,
    dialect: Dialect,
    each: Each,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(parts, ps)),
        each_comes(parts, dialect, each),
    ensures
        comes(r, dialect, any_say(parts.len(), each)),
{
    reveal(comes);
    let b = any_say(parts.len(), each);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        b(q),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            b(q),
        ) by {
            let ps = p->Any_0;
            lemma_parts(parts, ps, dialect, each, q, w, at);
            lemma_any_comes(w, ps, at, outcomes(q, parts.len(), each));
        }
    }
}

/// One part alone is what `all` and `any` of it are.
pub(super) proof fn lemma_one_of(may: Seq<May>, f: Fate<Truth>)
    requires
        may.len() == 1,
    ensures
        may[0](f) ==> all_of(may)(f) && any_of(may)(f),
{
    if may[0](f) {
        let fates = seq![f];
        assert(crate::told::exact::drawn(may, fates));
        assert(fates.drop_last() =~= Seq::empty());
        reveal_with_fuel(opentide_semantics::env::each, 2);
        if let Ok(t) = f {
            let ts = Seq::<Truth>::empty().push(t);
            assert(ts[0] == t);
            assert(ts.contains(t));
            assert(crate::told::exact::in_order(fates) == Ok::<
                Seq<Truth>,
                opentide_semantics::env::Stop,
            >(ts));
        }
        assert(f == crate::told::exact::joined_all(fates));
        assert(f == crate::told::exact::joined_any(fates));
    }
}

/// What a question to a product is about.
#[cfg(verus_keep_ghost)]
pub(super) type About = spec_fn(Asked) -> Seq<Value>;

/// Whether an argument has this value, if the definition reads it at all, which `seal` checks.
pub(super) open spec fn argument_worth(w: World, of: Argument, at: Scope, v: Value) -> bool {
    match of {
        Argument::Row => v == Value::Map(visible(at.row)),
        Argument::Of(x) => plainly(x.formal()) && worth(w, x, at, v),
        Argument::Named(_, x) => worth(w, x, at, v),
    }
}

/// Whether some arguments are what a question is about.
#[verifier::opaque]
pub(super) open spec fn are_about(args: Seq<Argument>, dialect: Dialect, about: About) -> bool {
    forall|q: Asked, w: World, at: Scope| #[trigger]
        fits(q, w, at, dialect) ==> {
            &&& args.len() == about(q).len()
            &&& forall|i: int|
                0 <= i < args.len() ==> argument_worth(w, #[trigger] args[i], at, about(q)[i])
        }
}

/// A box comes to what a product answers.
proof fn lemma_asked(r: Predicate, term: Term, of: Boxed, dialect: Dialect, about: About)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                term.formal(),
                x,
            )),
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
        are_about(of.args@, dialect, about),
    ensures
        comes(r, dialect, product_say(of.name@, about)),
{
    reveal(comes);
    reveal(are_about);
    let b = product_say(of.name@, about);
    assert forall|q: Asked, w: World, at: Scope| #[trigger] fits(q, w, at, dialect) implies may_be(
        w,
        r,
        at,
        b(q),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            at,
            b(q),
        ) by {
            let call = p->Truth_0->Opaque_0;
            let args = about(q);
            assert forall|i: int| 0 <= i < args.len() implies argument_gives(
                w,
                #[trigger] call.args[i],
                at,
                args[i],
            ) by {
                assert(argument_says(of.args@[i], call.args[i]));
                assert(argument_worth(w, of.args@[i], at, args[i]));
            }
            lemma_box_comes(w, call, at, args);
            assert forall|f: Fate<Truth>| #[trigger] some_answer(w.env, call, args)(f) implies b(q)(
                f,
            ) by {
                let ask = choose|ask: opentide_semantics::env::Ask| #[trigger]
                    crate::told::exact::asked(ask, call, args) && f == crate::told::exact::answered(
                        w.env,
                        ask,
                    );
                assert(is_asked(ask, of.name@, args));
            }
            lemma_wider(w, p, at, some_answer(w.env, call, args), b(q));
        }
    }
}

} // verus!

/// What only a product can say of these.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(about): Ghost<About>,
    requires
        are_about(of.args@, dialect, about),
    ensures
        comes(r, dialect, product_say(of.name@, about)),
)]
pub(super) fn asked(s: &Session<'_>, of: Boxed, at: ByteSpan) -> Predicate {
    let term = Term::boxed(of);
    proof_decl! { let ghost term_is = term; }
    let term = term.at(s.place(at), s.via());
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies says_term(term_is.formal(), x) by {
            crate::made::lemma_dressed_term(term.formal(), term_is.formal(), x);
        }
    }
    let r = Predicate::truth(term);
    proof! { lemma_asked(r, term, of, dialect, about); }
    let placed = put(s, r, at);
    proof! { lemma_comes_put(placed, r, dialect, product_say(of.name@, about)); }
    placed
}

/// What only a product can say of an event.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
    ensures
        comes(r, dialect, product_say(name@, the_event())),
)]
pub(super) fn ask_event(s: &Session<'_>, name: &str, why: Why, at: ByteSpan) -> Predicate {
    let args = vec![Argument::Row];
    proof! {
        reveal(are_about);
        assert(args@ =~= seq![Argument::Row]);
        assert(are_about(args@, dialect, the_event()));
    }
    let of = Boxed::new(name, why, args);
    proof_with!(Ghost(dialect), Ghost(the_event()));
    asked(s, of, at)
}

verus! {

/// The event is all that is asked about.
pub(super) open spec fn the_event() -> About {
    |q: Asked| seq![event(q)]
}

/// What a product says that is asked by this name about these.
pub(super) open spec fn product_say(name: Text, about: About) -> Says {
    |q: Asked| product_says(q, name, about(q))
}

/// What `not` of something says.
pub(super) open spec fn turned(a: Says) -> Says {
    |q: Asked| not_of(a(q))
}

/// What `all` of some says.
pub(super) open spec fn all_say(n: nat, each: Each) -> Says {
    |q: Asked| all_of(outcomes(q, n, each))
}

/// What `any` of some says.
pub(super) open spec fn any_say(n: nat, each: Each) -> Says {
    |q: Asked| any_of(outcomes(q, n, each))
}

/// What one of some says, by its place.
pub(super) open spec fn nth_say(each: Each, i: int) -> Says {
    |q: Asked| each(q, i)
}

/// What an entry of a map says.
pub(super) open spec fn entry_say(f: Field) -> Says {
    |q: Asked| entry_says(q, f)
}

/// What a list of keywords says that has a meaning.
pub(super) open spec fn keywords_say(values: Seq<Given>, ms: Seq<Modifier>) -> Says {
    |q: Asked| keywords(q, values, ms)
}

/// What a list of keywords without a key says.
pub(super) open spec fn list_say(values: Seq<Given>) -> Says {
    |q: Asked| list_says(q, values)
}

/// What a search says.
pub(super) open spec fn search_say(of: Of, deep: nat) -> Says {
    |q: Asked| search(q, of, deep)
}

/// What an expression of a condition says.
pub(super) open spec fn expression_say(searches: Seq<Search>, of: Expr, deep: nat) -> Says {
    |q: Asked| expression(q, searches, of, deep)
}

/// What a condition says.
pub(super) open spec fn condition_say(searches: Seq<Search>, all: Seq<Condition>, i: int) -> Says {
    |q: Asked| condition(q, searches, all, i)
}

/// What a filter says.
pub(super) open spec fn filter_say(of: Filter) -> Says {
    |q: Asked| filter_says(q, of)
}

/// What makes an event one that a condition of a rule finds.
pub(super) open spec fn find_say(of: Detection, filters: Seq<Filter>, i: int) -> Says {
    |q: Asked| finds(q, of, filters, i)
}

} // verus!
