//! The proofs of orders: what `<`, `<=`, `>` and `>=` of the lowering say of two
//! values, and that it is what `meaning` says of them.

use crate::form::{Op, Predicate, Term, Unknown, Value as _};
use crate::made::call_json;
use crate::made::{cases_say, each, opens, plainly, says, says_function, says_term, terms_say};
use crate::texts::time::instant_in;
use crate::told::exact::{comes_to, lemma_open_comes, lemma_wider, may_be, only, picked};
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
use crate::told::outcomes;
use crate::told::outcomes::{
    chooses, chosen as chosen_of, lemma_bool_comes, lemma_choose_comes, lemma_truth_of_comes,
    told_truth, told_value,
};
use crate::told::{gives, lemma_known, lemma_type_gives, plain, second, type_said, worth};
use opentide_esql::reading::{Compare, Expr};
use opentide_semantics::address::{
    colons, dotted, gap, place, read_address, read_network, widened,
};
use opentide_semantics::env::{Fate, Scope, Stop};
use opentide_semantics::function::type_name;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;

use opentide_semantics::test::{compare, in_network};
use opentide_semantics::text::{digits_value, leading};
use opentide_semantics::truth::{Truth, all, any, not};
use opentide_semantics::value::{Text, Value, one, two_to};
use opentide_semantics::words::Case;
use vstd::prelude::*;

use super::compared_proof::{
    asked, compared_any, compared_to, held, held_each, is_finer, lemma_any_one, lemma_beside,
    lemma_one_twice, lemma_same_held, lemma_same_worth, lemma_text_value, ordered_box,
    plain_address, unlisted, usual_op,
};
use super::compared_said::{
    agrees_compared, generic, lemma_compared_turned, lemma_said_whole, lemma_sides_held,
    text_agrees,
};
use super::condition_proof::{lemma_stays_all, lemma_stays_any};
use super::expr::{Lower, Stands};
use super::fits::{
    compare_of, covered, fits, gives_converted, gives_expr, keeps, mapping_of, proved,
    read_as_meant, said_of, shaped, steady_under, text_of, truth_of, written_only,
};
use super::meaning::{self, Asked};
use super::value::{Ty, Val};

verus! {

// What an order takes --------------------------------------------------------------
/// Whether a value is an address, or none that a comparison reads.
pub(super) open spec fn address_or_none(v: Value) -> bool {
    one(v) is Ip || one(v) is Missing || one(v) is List
}

/// What the types of two sides of an order say of their values, where
/// Elasticsearch does not refuse the order: it orders an address with an
/// address alone, and no truth values. A value is no list of one.
///
/// Where only the mapping says both types and says that their order is the
/// usual one, the two are no addresses: those have an order of their own.
pub(super) open spec fn order_meets(
    q: Asked,
    a: Value,
    ta: Ty,
    at: Option<Text>,
    b: Value,
    tb: Ty,
    bt: Option<Text>,
    l: Text,
) -> bool {
    &&& ta is Unknown ==> one(a) == a
    &&& tb is Unknown ==> one(b) == b
    &&& ta is Ip || tb is Ip ==> (at is None ==> address_or_none(a)) && (bt is None
        ==> address_or_none(b))
    &&& !(ta is Ip || ta is Unknown) ==> !(one(a) is Ip)
    &&& !(tb is Ip || tb is Unknown) ==> !(one(b) is Ip)
    &&& ta is Unknown && tb is Unknown && !second(q.env, l) ==> !(one(a) is Ip && one(b) is Ip)
    &&& ta is Unknown && bt is Some ==> !(one(a) is Bool)
    &&& tb is Unknown && at is Some ==> !(one(b) is Bool)
}

/// What the lowering takes of the two sides of an order.
pub(super) open spec fn order_premise(
    q: Asked,
    a: Value,
    ta: Ty,
    at: Option<Text>,
    b: Value,
    tb: Ty,
    bt: Option<Text>,
    l: Text,
) -> bool {
    &&& plain_address(a) && plain_address(b)
    &&& at matches Some(s) ==> a == Value::Str(s) && read_as_meant(s) && text_agrees(tb, b, s)
    &&& bt matches Some(s) ==> b == Value::Str(s) && read_as_meant(s) && text_agrees(ta, a, s)
    &&& order_meets(q, a, ta, at, b, tb, bt, l)
}

/// The premise of two sides as the lowering has them.
pub(super) open spec fn premise_of(q: Asked, left: Val, a: Value, right: Val, b: Value) -> bool {
    order_premise(q, a, left.ty, text_of(left), b, right.ty, text_of(right), mapping_of(left))
}

/// What `meaning` says of two sides as the lowering has them.
pub(super) open spec fn compared_of(
    q: Asked,
    op: Compare,
    left: Val,
    a: Value,
    right: Val,
    b: Value,
) -> Truth {
    meaning::compared(
        q,
        op,
        a,
        left.ty,
        text_of(left),
        b,
        right.ty,
        text_of(right),
        mapping_of(left),
    )
}

/// `r` is the order of two sides that `meaning` asks.
pub(super) open spec fn orders(r: Predicate, left: Val, op: Compare, right: Val) -> bool {
    forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_truth(w, r, at, compared_of(q, op, left, a, right, b))]
        asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
            q,
            left,
            a,
            right,
            b,
        ) ==> stays_truth(w, r, at, compared_of(q, op, left, a, right, b))
}

/// What the module's order says of two values.
pub(super) open spec fn order_said(w: World, op: Compare, a: Value, b: Value) -> Truth {
    compare(
        w.env,
        w.module.tokenizers,
        plain(meaning::test_op(op), Case::Exact),
        unlisted(a),
        unlisted(b),
    )
}

/// `r` is the module's order of two values.
pub(super) open spec fn tested_order(r: Predicate, left: Val, op: Compare, right: Val) -> bool {
    forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger held(w, at, left, a), held(w, at, right, b)]
        held(w, at, left, a) && held(w, at, right, b) ==> stays_truth(
            w,
            r,
            at,
            order_said(w, op, a, b),
        )
}

/// `r` is its `not`.
pub(super) open spec fn tested_not(r: Predicate, left: Val, op: Compare, right: Val) -> bool {
    forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger held(w, at, left, a), held(w, at, right, b)]
        held(w, at, left, a) && held(w, at, right, b) ==> stays_truth(
            w,
            r,
            at,
            not(order_said(w, op, a, b)),
        )
}

/// A test against one value is the order of the two.
pub(super) proof fn lemma_any_order(w: World, op: Compare, a: Value, b: Value)
    ensures
        compared_any(w.env, w.module.tokenizers, meaning::test_op(op), a, seq![b]) == order_said(
            w,
            op,
            a,
            b,
        ),
{
    let f = compared_to(w.env, w.module.tokenizers, meaning::test_op(op), a);
    assert(seq![b].map_values(f) =~= seq![f(b)]);
    lemma_any_one(f(b));
}

/// Whether of two addresses one is an IPv4 one and the other an IPv6 one below
/// those that IPv4 addresses map to: their order in a module is the other one.
pub(super) open spec fn opposite(a: Value, b: Value) -> bool {
    match (one(a), one(b)) {
        (Value::Ip(p, n), Value::Ip(r, m)) => p != r && (if p {
            n
        } else {
            m
        }) < 0x1_0000_0000_0000,
        _ => false,
    }
}

/// The module's order of two values is that of `meaning`, but of two such
/// addresses.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_meet_order(q: Asked, w: World, op: Compare, a: Value, b: Value)
    requires
        asked(q, w),
        !(op is Eq || op is Ne),
        plain_address(a),
        plain_address(b),
    ensures
        meaning::meet(q, op, a, b) == if opposite(a, b) {
            not(order_said(w, op, a, b))
        } else {
            order_said(w, op, a, b)
        },
{
    lemma_one_twice(a);
    lemma_one_twice(b);
    match (one(a), one(b)) {
        (Value::Ip(p, n), Value::Ip(r, m)) => {
            assert(unlisted(a) == a && unlisted(b) == b);
        },
        _ => {},
    }
}

// The engine's answer ---------------------------------------------------------------
/// `r` is what the engine answers of an order.
pub(super) open spec fn boxes_order(r: Predicate, left: Val, op: Compare, right: Val) -> bool {
    forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_truth(w, r, at, ordered_box(w.env, op, a, b))]
        !(op is Eq || op is Ne) && opentide_semantics::formed::admits(w.module, w.env) && held(
            w,
            at,
            left,
            a,
        ) && held(w, at, right, b) ==> stays_truth(w, r, at, ordered_box(w.env, op, a, b))
}

/// The order of a `version` or a vector is the engine's.
pub(super) proof fn lemma_orders_boxed(r: Predicate, left: Val, op: Compare, right: Val)
    requires
        !(op is Eq || op is Ne) ==> boxes_order(r, left, op, right),
        left.ty is Version || left.ty is Vector || right.ty is Version || right.ty is Vector,
    ensures
        !(op is Eq || op is Ne) ==> orders(r, left, op, right),
{
    if !(op is Eq || op is Ne) {
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, compared_of(q, op, left, a, right, b))]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, r, at, compared_of(q, op, left, a, right, b)) by {
            reveal(meaning::compared);
            assert(stays_truth(w, r, at, ordered_box(w.env, op, a, b)));
        }
    }
}

/// So is that of a finer date beside a type that only the mapping says.
pub(super) proof fn lemma_orders_finer(r: Predicate, left: Val, op: Compare, right: Val)
    requires
        !(op is Eq || op is Ne) ==> boxes_order(r, left, op, right),
        left.ty is Unknown,
        is_finer(right),
    ensures
        !(op is Eq || op is Ne) ==> orders(r, left, op, right),
{
    if !(op is Eq || op is Ne) {
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, compared_of(q, op, left, a, right, b))]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, r, at, compared_of(q, op, left, a, right, b)) by {
            reveal(meaning::compared);
            lemma_finer(text_of(right)->0);
            assert(stays_truth(w, r, at, ordered_box(w.env, op, a, b)));
        }
    }
}

/// A date the lowering reads as finer than a millisecond is one to `meaning`.
proof fn lemma_finer(s: Text)
    requires
        read_as_meant(s),
    ensures
        meaning::finer(s) == (instant_in(s) matches Some(at) && at % 1_000_000 != 0),
{
}

// Which the mapping says -------------------------------------------------------------
/// What an order says whose kind only the mapping says.
pub(super) open spec fn by_mapping_said(
    w: World,
    op: Compare,
    l: Text,
    a: Value,
    b: Value,
) -> Truth {
    if second(w.env, l) {
        ordered_box(w.env, op, a, b)
    } else {
        order_said(w, op, a, b)
    }
}

pub(super) open spec fn by_mapping_made(r: Predicate, left: Val, op: Compare, right: Val) -> bool {
    forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger held(w, at, left, a), held(w, at, right, b)]
        opentide_semantics::formed::admits(w.module, w.env) && held(w, at, left, a) && held(
            w,
            at,
            right,
            b,
        ) ==> stays_truth(w, r, at, by_mapping_said(w, op, mapping_of(left), a, b))
}

/// What is read as one of two predicates comes to what the one that is taken comes to.
#[verifier::spinoff_prover]
proof fn lemma_open_taken(
    w: World,
    of: means::Open<means::Predicate>,
    why: Unknown,
    first: Predicate,
    other: Predicate,
    here: Scope,
    t: Truth,
    u: Truth,
)
    requires
        opens(of, why, first.formal(), other.formal()),
        may_be(w, first, here, only(t)),
        may_be(w, other, here, only(u)),
    ensures
        comes_to(
            w,
            means::Predicate::Open(of),
            here,
            only(
                if second(w.env, why.name()) {
                    u
                } else {
                    t
                },
            ),
        ),
{
    let each = of.candidates->0;
    let may = seq![only(t), only(u)];
    assert forall|i: int| 0 <= i < each.len() implies comes_to(
        w,
        #[trigger] each[i],
        here,
        may[i],
    ) by {
        if i == 0 {
            assert(says(first.formal(), each[0]));
        } else {
            assert(says(other.formal(), each[1]));
        }
    }
    lemma_open_comes(w, of, here, may);
}

/// One of two predicates comes to what the one that is taken comes to.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_stays_open(
    w: World,
    r: Predicate,
    why: Unknown,
    first: Predicate,
    other: Predicate,
    at: Scope,
    t: Truth,
    u: Truth,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                first.formal(),
                other.formal(),
            )),
        stays_truth(w, first, at, t),
        stays_truth(w, other, at, u),
    ensures
        stays_truth(
            w,
            r,
            at,
            if second(w.env, why.name()) {
                u
            } else {
                t
            },
        ),
{
    let said = if second(w.env, why.name()) {
        u
    } else {
        t
    };
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
        w,
        r,
        here,
        only(said),
    ) by {
        assert(may_be(w, first, here, only(t)));
        assert(may_be(w, other, here, only(u)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(said),
        ) by {
            lemma_open_taken(w, p->Open_0, why, first, other, here, t, u);
        }
    }
}

pub(super) proof fn lemma_by_mapping(
    r: Predicate,
    why: Unknown,
    first: Predicate,
    other: Predicate,
    left: Val,
    op: Compare,
    right: Val,
)
    requires
        !(op is Eq || op is Ne),
        why.name() == super::expr::open_name("mapping"@, super::fits::column_in(left.term)),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                first.formal(),
                other.formal(),
            )),
        tested_order(first, left, op, right),
        boxes_order(other, left, op, right),
    ensures
        by_mapping_made(r, left, op, right),
{
    reveal_strlit("esql");
    reveal_strlit("mapping");
    reveal_strlit("esql:mapping");
    reveal_strlit("esql:mapping:");
    assert(why.name() =~= mapping_of(left));
    assert forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger held(w, at, left, a), held(w, at, right, b)]
        opentide_semantics::formed::admits(w.module, w.env) && held(w, at, left, a) && held(
            w,
            at,
            right,
            b,
        ) implies stays_truth(w, r, at, by_mapping_said(w, op, mapping_of(left), a, b)) by {
        assert(stays_truth(w, other, at, ordered_box(w.env, op, a, b)));
        lemma_stays_open(
            w,
            r,
            why,
            first,
            other,
            at,
            order_said(w, op, a, b),
            ordered_box(w.env, op, a, b),
        );
    }
}

/// Two sides of which only the mapping says the types.
pub(super) proof fn lemma_orders_mapped(r: Predicate, left: Val, op: Compare, right: Val)
    requires
        !(op is Eq || op is Ne) ==> by_mapping_made(r, left, op, right),
        left.ty is Unknown,
        right.ty is Unknown,
    ensures
        !(op is Eq || op is Ne) ==> orders(r, left, op, right),
{
    hide(meaning::meet);
    hide(order_said);
    if !(op is Eq || op is Ne) {
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, compared_of(q, op, left, a, right, b))]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, r, at, compared_of(q, op, left, a, right, b)) by {
            reveal(meaning::compared);
            lemma_meet_order(q, w, op, a, b);
        }
    }
}

// One where another is true ----------------------------------------------------------
/// `r` is `then` where `is` is true, and `other` elsewhere.
pub(super) open spec fn chosen_made(
    r: Predicate,
    is: Predicate,
    then: Predicate,
    other: Predicate,
) -> bool {
    &&& forall|w: World, at: Scope, c: Truth, t: Truth|
        #![trigger stays_truth(w, is, at, c), stays_truth(w, then, at, t)]
        stays_truth(w, is, at, c) && c is True && stays_truth(w, then, at, t) ==> stays_truth(
            w,
            r,
            at,
            t,
        )
    &&& forall|w: World, at: Scope, c: Truth, t: Truth|
        #![trigger stays_truth(w, is, at, c), stays_truth(w, other, at, t)]
        stays_truth(w, is, at, c) && !(c is True) && stays_truth(w, other, at, t) ==> stays_truth(
            w,
            r,
            at,
            t,
        )
}

/// What a predicate that is not asked may come to.
spec fn any_truth() -> spec_fn(Fate<Truth>) -> bool {
    |f: Fate<Truth>| true
}

/// The `choose` of one case that [`lemma_chosen`] reads.
spec fn chooses_one(
    r: Predicate,
    term: Term,
    is: Predicate,
    a: Term,
    b: Term,
    then: Predicate,
    other: Predicate,
) -> bool {
    &&& forall|p: means::Predicate| #[trigger]
        says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
            term.formal(),
            x,
        ))
    &&& forall|x: means::Term| #[trigger]
        says_term(term.formal(), x) ==> (x matches means::Term::Choose(ps, rest) && cases_say(
            seq![(is, a)],
            ps,
        ) && (rest matches Some(y) && says_term(b.formal(), *y)))
    &&& forall|x: means::Term| #[trigger]
        says_term(a.formal(), x) ==> (x matches means::Term::Bool(p) && says(then.formal(), *p))
    &&& forall|x: means::Term| #[trigger]
        says_term(b.formal(), x) ==> (x matches means::Term::Bool(p) && says(other.formal(), *p))
}

pub(super) proof fn lemma_chosen(
    r: Predicate,
    term: Term,
    cases: Seq<(Predicate, Term)>,
    is: Predicate,
    a: Term,
    b: Term,
    then: Predicate,
    other: Predicate,
)
    requires
        cases == seq![(is, a)],
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                term.formal(),
                x,
            )),
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> (x matches means::Term::Choose(ps, rest) && cases_say(
                cases,
                ps,
            ) && (rest matches Some(y) && says_term(b.formal(), *y))),
        forall|x: means::Term| #[trigger]
            says_term(a.formal(), x) ==> (x matches means::Term::Bool(p) && says(
                then.formal(),
                *p,
            )),
        forall|x: means::Term| #[trigger]
            says_term(b.formal(), x) ==> (x matches means::Term::Bool(p) && says(
                other.formal(),
                *p,
            )),
    ensures
        chosen_made(r, is, then, other),
{
    assert(chooses_one(r, term, is, a, b, then, other));
    assert forall|w: World, at: Scope, c: Truth, t: Truth|
        #![trigger stays_truth(w, is, at, c), stays_truth(w, then, at, t)]
        stays_truth(w, is, at, c) && c is True && stays_truth(w, then, at, t) implies stays_truth(
        w,
        r,
        at,
        t,
    ) by {
        lemma_chosen_at(w, at, r, term, is, a, b, then, other, c, t);
    }
    assert forall|w: World, at: Scope, c: Truth, t: Truth|
        #![trigger stays_truth(w, is, at, c), stays_truth(w, other, at, t)]
        stays_truth(w, is, at, c) && !(c is True) && stays_truth(
            w,
            other,
            at,
            t,
        ) implies stays_truth(w, r, at, t) by {
        lemma_chosen_at(w, at, r, term, is, a, b, then, other, c, t);
    }
}

proof fn lemma_chosen_at(
    w: World,
    at: Scope,
    r: Predicate,
    term: Term,
    is: Predicate,
    a: Term,
    b: Term,
    then: Predicate,
    other: Predicate,
    c: Truth,
    t: Truth,
)
    requires
        chooses_one(r, term, is, a, b, then, other),
        stays_truth(w, is, at, c),
        c is True ==> stays_truth(w, then, at, t),
        !(c is True) ==> stays_truth(w, other, at, t),
    ensures
        stays_truth(w, r, at, t),
{
    let cases = seq![(is, a)];
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        assert(may_be(w, is, here, only(c)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
            w,
            p,
            here,
            only(t),
        ) by {
            let x = p->Truth_0;
            let (ps, rest) = (x->Choose_0, x->Choose_1);
            let y = *rest->0;
            assert(says(cases[0].0.formal(), ps[0].0) && says_term(cases[0].1.formal(), ps[0].1));
            let first = ps[0].1->Bool_0;
            let last = y->Bool_0;
            let (one, two) = if c is True {
                (only(t), any_truth())
            } else {
                (any_truth(), only(t))
            };
            if c is True {
                assert(may_be(w, then, here, only(t)));
                assert(comes_to(w, *last, here, two)) by {
                    reveal(comes_to);
                }
            } else {
                assert(may_be(w, other, here, only(t)));
                assert(comes_to(w, *first, here, one)) by {
                    reveal(comes_to);
                }
            }
            lemma_bool_comes(w, *first, here, one);
            lemma_bool_comes(w, *last, here, two);
            let may = seq![(only(c), told_value(one))];
            let otherwise = Some(told_value(two));
            lemma_choose_comes(w, ps, rest, here, may, otherwise);
            let from = told_truth(chosen_of(may, otherwise));
            lemma_truth_of_comes(w, x, here, chosen_of(may, otherwise));
            assert forall|f: Fate<Truth>| #[trigger] from(f) implies only(t)(f) by {
                let v = choose|v: Fate<Value>| #[trigger]
                    chosen_of(may, otherwise)(v) && f == outcomes::as_truth(v);
                assert(may.drop_first() =~= Seq::empty());
                reveal_with_fuel(chooses, 3);
                assert(may[0] == (only(c), told_value(one)));
                assert(outcomes::as_truth(outcomes::as_value(Ok::<Truth, Stop>(t))) == Ok::<
                    Truth,
                    Stop,
                >(t));
            }
            lemma_wider(w, p, here, from, only(t));
        }
    }
}

/// `time` and `ip` name the types of those values and of no other.
proof fn lemma_time_and_ip(v: Value)
    ensures
        (type_name(v) == "time"@) == (v is Time),
        (type_name(v) == "ip"@) == (v is Ip),
{
    reveal_strlit("time");
    reveal_strlit("ip");
    reveal_strlit("missing");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("string");
    reveal_strlit("duration");
    reveal_strlit("list");
    reveal_strlit("map");
    assert("ip"@.len() == 2 && "time"@.len() == 4 && "time"@[0] == 't');
    assert("bool"@[0] == 'b' && "real"@[0] == 'r' && "list"@[0] == 'l');
}

/// The test of a value's type says whether it is of the type.
pub(super) proof fn lemma_is_a(
    w: World,
    is: Predicate,
    called: Term,
    kind: Val,
    listed: Seq<Val>,
    args: Seq<Term>,
    of: Val,
    at: Scope,
    v: Value,
    name: Text,
) -> (c: Truth)
    requires
        held(w, at, of, v),
        args.len() == 1,
        args[0].formal() == of.term.formal(),
        kind.term == called,
        kind.one,
        plainly(called.formal()),
        forall|x: means::Term| #[trigger]
            says_term(called.formal(), x) ==> (x matches means::Term::Call(f, xs, false)
                && terms_say(each(args), xs) && says_function(
                call_json("type_of"@, each(args)),
                f,
            )),
        listed.len() == 1,
        listed[0].one,
        plainly(listed[0].term.formal()),
        forall|x: means::Term| #[trigger]
            says_term(listed[0].term.formal(), x) ==> x == means::Term::Const(Value::Str(name)),
        forall|m: means::Op, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, is, at, compared_any(w.env, w.module.tokenizers, m, v, vs))]
            usual_op(Op::Eq(None), m) && held(w, at, kind, v) && held_each(w, at, listed, vs)
                ==> stays_truth(w, is, at, compared_any(w.env, w.module.tokenizers, m, v, vs)),
    ensures
        stays_truth(w, is, at, c),
        c is True <==> is_a(v, name),
{
    let said = type_said(v);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        called,
        here,
        said,
    ) by {
        assert(worth(w, of.term, here, v));
        assert forall|x: means::Term| #[trigger] says_term(called.formal(), x) implies gives(
            w,
            x,
            here,
            said,
        ) by {
            let (f, xs) = (x->Call_0, x->Call_1);
            lemma_known("type_of"@, each(args), f);
            let all = each(args)->List_0;
            assert(all.len() == 1 && all[0] == of.term.formal());
            assert(says_term(of.term.formal(), xs[0]));
            lemma_type_gives(w, xs, here, v);
        }
    }
    let named = Value::Str(name);
    lemma_text_stays(w, listed[0].term, at, name);
    assert(held(w, at, kind, said));
    assert(held_each(w, at, listed, seq![named]));
    let m = means::Op::Eq;
    let c = compared_any(w.env, w.module.tokenizers, m, said, seq![named]);
    assert(stays_truth(w, is, at, c));
    let f = compared_to(w.env, w.module.tokenizers, m, said);
    assert(seq![named].map_values(f) =~= seq![f(named)]);
    lemma_any_one(f(named));
    c
}

/// A text the query does not write is worth itself.
proof fn lemma_text_stays(w: World, of: Term, at: Scope, s: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Const(Value::Str(s)),
    ensures
        stays_worth(w, of, at, Value::Str(s)),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        of,
        here,
        Value::Str(s),
    ) by {
        assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
            w,
            x,
            here,
            Value::Str(s),
        ) by {
            crate::told::lemma_plain_gives(w, x, here, Value::Str(s));
        }
    }
}

// Addresses --------------------------------------------------------------------------
/// Whether a value is an address of a network that a text writes.
pub(super) open spec fn in_text(w: World, v: Value, network: Text) -> Truth {
    in_network(unlisted(v), Value::Str(network))
}

pub(super) proof fn lemma_is_in(
    r: Predicate,
    of: Val,
    again: Val,
    term: Val,
    listed: Seq<Val>,
    network: Text,
)
    requires
        listed == seq![term],
        term.one,
        plainly(term.term.formal()),
        forall|x: means::Term| #[trigger]
            says_term(term.term.formal(), x) ==> x == means::Term::Const(Value::Str(network)),
        again.term.formal() == of.term.formal(),
        again.one == of.one,
        forall|m: means::Op, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, m, v, vs))]
            usual_op(Op::Cidr, m) && held(w, at, again, v) && held_each(w, at, listed, vs)
                ==> stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, m, v, vs)),
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger stays_truth(w, r, at, in_text(w, v, network))]
            held(w, at, of, v) ==> stays_truth(w, r, at, in_text(w, v, network)),
{
    assert forall|w: World, at: Scope, v: Value|
        #![trigger stays_truth(w, r, at, in_text(w, v, network))]
        held(w, at, of, v) implies stays_truth(w, r, at, in_text(w, v, network)) by {
        lemma_same_held(w, at, of, again, v);
        lemma_text_stays(w, term.term, at, network);
        let named = Value::Str(network);
        assert(held_each(w, at, listed, seq![named]));
        let m = means::Op::Cidr;
        assert(stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, m, v, seq![named])));
        let f = compared_to(w.env, w.module.tokenizers, m, v);
        assert(seq![named].map_values(f) =~= seq![f(named)]);
        lemma_any_one(f(named));
        lemma_one_twice(v);
        assert(f(named) == in_text(w, v, network));
    }
}

/// The two networks: the IPv6 addresses below 2^48, and every IPv4 address.
pub(super) proof fn lemma_networks(w: World, v: Value)
    requires
        plain_address(v),
        address_or_none(v),
    ensures
        in_text(w, v, "::/80"@) is True <==> (one(v) matches Value::Ip(true, n) && n
            < 0x1_0000_0000_0000),
        in_text(w, v, "0.0.0.0/0"@) is True <==> one(v) matches Value::Ip(false, _),
{
    lemma_one_twice(v);
    lemma_written_networks();
    lemma_sizes();
    if let Value::Ip(six, n) = one(v) {
        assert(n / 0x1_0000_0000_0000nat == 0 <==> n < 0x1_0000_0000_0000nat) by (nonlinear_arith);
        assert(n / 0x1_0000_0000nat == 0 <==> n < 0x1_0000_0000nat) by (nonlinear_arith);
    }
}

proof fn lemma_sizes()
    ensures
        two_to(48) == 0x1_0000_0000_0000,
        two_to(32) == 0x1_0000_0000,
{
    reveal_with_fuel(two_to, 17);
    assert(two_to(16) == 0x1_0000);
    assert(two_to(32) == 0x1_0000_0000);
    assert(two_to(48) == 0x1_0000_0000_0000);
}

proof fn lemma_written_networks()
    ensures
        read_network("::/80"@) == Some((true, 0nat, Some(80nat))),
        read_network("0.0.0.0/0"@) == Some((false, 0nat, Some(0nat))),
{
    lemma_low_network();
    lemma_whole_network();
}

proof fn lemma_low_network()
    ensures
        read_network("::/80"@) == Some((true, 0nat, Some(80nat))),
{
    let s = "::/80"@;
    reveal_strlit("::/80");
    reveal_with_fuel(place, 4);
    assert(place(s, '/') == 2);
    let own = s.take(2);
    let long = s.skip(3);
    assert(long =~= seq!['8', '0']);
    assert(leading(long) == 2) by {
        reveal_with_fuel(leading, 3);
        assert(long.skip(1).skip(1) =~= Seq::empty());
    }
    assert(digits_value(long) == 80) by {
        reveal_with_fuel(digits_value, 3);
        assert(long.drop_last() =~= seq!['8']);
        assert(long.drop_last().drop_last() =~= Seq::empty());
    }
    assert(dotted(own, 4, 0) is None) by {
        reveal_with_fuel(leading, 1);
        reveal_with_fuel(dotted, 1);
    }
    assert(colons(own) == Some(0nat)) by {
        assert(gap(own, 0) == 0);
        assert(own.take(0) =~= Seq::empty());
        assert(own.skip(2) =~= Seq::empty());
        reveal_with_fuel(widened, 9);
    }
    assert(read_address(own) == Some((true, 0nat)));
}

proof fn lemma_whole_network()
    ensures
        read_network("0.0.0.0/0"@) == Some((false, 0nat, Some(0nat))),
{
    let s = "0.0.0.0/0"@;
    reveal_strlit("0.0.0.0/0");
    reveal_with_fuel(place, 9);
    assert(place(s, '/') == 7);
    let own = s.take(7);
    let long = s.skip(8);
    assert(long =~= seq!['0']);
    lemma_zero(long);
    assert(own.take(1) =~= seq!['0']);
    lemma_zero(own);
    let two = own.skip(2);
    lemma_zero(two);
    let three = two.skip(2);
    lemma_zero(three);
    let four = three.skip(2);
    lemma_zero(four);
    assert(four.len() == 1);
    reveal_with_fuel(dotted, 1);
    assert(dotted(four, 1, 0) == Some(0nat));
    assert(dotted(three, 2, 0) == Some(0nat));
    assert(dotted(two, 3, 0) == Some(0nat));
    assert(dotted(own, 4, 0) == Some(0nat));
    assert(long.take(1) =~= long);
}

/// A text that begins with one `0` begins with the number 0.
proof fn lemma_zero(s: Text)
    requires
        s.len() > 0,
        s[0] == '0',
        s.len() == 1 || s[1] == '.',
    ensures
        leading(s) == 1,
        digits_value(s.take(1)) == 0,
{
    reveal_with_fuel(leading, 2);
    reveal_with_fuel(digits_value, 2);
    assert(s.take(1).drop_last() =~= Seq::empty());
}

/// What the lowering asks to tell that two addresses are [`opposite`].
pub(super) open spec fn apart_said(w: World, a: Value, b: Value, four: bool) -> Truth {
    if four {
        in_text(w, a, "::/80"@)
    } else {
        any(
            seq![
                all(seq![in_text(w, a, "::/80"@), in_text(w, b, "0.0.0.0/0"@)]),
                all(seq![in_text(w, a, "0.0.0.0/0"@), in_text(w, b, "::/80"@)]),
            ],
        )
    }
}

pub(super) open spec fn apart_made(r: Predicate, left: Val, right: Val, four: bool) -> bool {
    forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger held(w, at, left, a), held(w, at, right, b)]
        held(w, at, left, a) && held(w, at, right, b) ==> stays_truth(
            w,
            r,
            at,
            apart_said(w, a, b, four),
        )
}

/// `p` asks whether a value is an address of a network.
pub(super) open spec fn asks_in(p: Predicate, of: Val, network: Text) -> bool {
    forall|w: World, at: Scope, v: Value|
        #![trigger stays_truth(w, p, at, in_text(w, v, network))]
        held(w, at, of, v) ==> stays_truth(w, p, at, in_text(w, v, network))
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_apart(
    r: Predicate,
    both: Seq<Predicate>,
    first: Seq<Predicate>,
    other: Seq<Predicate>,
    left: Val,
    right: Val,
)
    requires
        both.len() == 2,
        first.len() == 2,
        other.len() == 2,
        asks_in(first[0], left, "::/80"@),
        asks_in(first[1], right, "0.0.0.0/0"@),
        asks_in(other[0], left, "0.0.0.0/0"@),
        asks_in(other[1], right, "::/80"@),
        forall|p: means::Predicate| #[trigger]
            says(both[0].formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(first, ps)),
        forall|p: means::Predicate| #[trigger]
            says(both[1].formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(other, ps)),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && crate::made::each_says(
                both,
                ps,
            )),
    ensures
        apart_made(r, left, right, false),
{
    hide(in_text);
    hide(all);
    hide(any);
    hide(stays_truth);
    hide(held);
    assert forall|w: World, at: Scope, a: Value, b: Value|
        #![trigger held(w, at, left, a), held(w, at, right, b)]
        held(w, at, left, a) && held(w, at, right, b) implies stays_truth(
        w,
        r,
        at,
        apart_said(w, a, b, false),
    ) by {
        let one = seq![in_text(w, a, "::/80"@), in_text(w, b, "0.0.0.0/0"@)];
        let two = seq![in_text(w, a, "0.0.0.0/0"@), in_text(w, b, "::/80"@)];
        assert(stays_truth(w, first[0], at, in_text(w, a, "::/80"@)));
        assert(stays_truth(w, first[1], at, in_text(w, b, "0.0.0.0/0"@)));
        assert(stays_truth(w, other[0], at, in_text(w, a, "0.0.0.0/0"@)));
        assert(stays_truth(w, other[1], at, in_text(w, b, "::/80"@)));
        lemma_stays_all(w, both[0], first, at, one);
        lemma_stays_all(w, both[1], other, at, two);
        lemma_stays_any(w, r, both, at, seq![all(one), all(two)]);
    }
}

/// Two are true together where each is, and one of two is where one is.
proof fn lemma_two(a: Truth, b: Truth)
    ensures
        all(seq![a, b]) is True <==> a is True && b is True,
        any(seq![a, b]) is True <==> a is True || b is True,
{
    let s = seq![a, b];
    assert(s[0] == a && s[1] == b);
    assert(s.contains(a) && s.contains(b));
}

/// What tells two such addresses is true of them and of no others.
proof fn lemma_opposite(w: World, a: Value, b: Value, four: bool)
    requires
        plain_address(a),
        plain_address(b),
        address_or_none(a),
        address_or_none(b),
        four ==> one(b) matches Value::Ip(false, _),
    ensures
        apart_said(w, a, b, four) is True <==> opposite(a, b),
{
    lemma_networks(w, a);
    lemma_networks(w, b);
    lemma_two(in_text(w, a, "::/80"@), in_text(w, b, "0.0.0.0/0"@));
    lemma_two(in_text(w, a, "0.0.0.0/0"@), in_text(w, b, "::/80"@));
    lemma_two(
        all(seq![in_text(w, a, "::/80"@), in_text(w, b, "0.0.0.0/0"@)]),
        all(seq![in_text(w, a, "0.0.0.0/0"@), in_text(w, b, "::/80"@)]),
    );
}

/// `r` is the engine's order of two addresses.
pub(super) open spec fn orders_addresses(
    r: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    four: bool,
) -> bool {
    forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_truth(w, r, at, meaning::meet(q, op, a, b))]
        asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && plain_address(a)
            && plain_address(b) && address_or_none(a) && address_or_none(b) && (four ==> one(
            b,
        ) matches Value::Ip(false, _)) ==> stays_truth(w, r, at, meaning::meet(q, op, a, b))
}

pub(super) proof fn lemma_addresses(
    r: Predicate,
    apart: Predicate,
    reversed: Predicate,
    tested: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    four: bool,
)
    requires
        !(op is Eq || op is Ne),
        apart_made(apart, left, right, four),
        tested_not(reversed, left, op, right),
        tested_order(tested, left, op, right),
        chosen_made(r, apart, reversed, tested),
    ensures
        orders_addresses(r, left, op, right, four),
{
    hide(meaning::meet);
    hide(order_said);
    hide(apart_said);
    assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_truth(w, r, at, meaning::meet(q, op, a, b))]
        asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && plain_address(a)
            && plain_address(b) && address_or_none(a) && address_or_none(b) && (four ==> one(
            b,
        ) matches Value::Ip(false, _)) implies stays_truth(
        w,
        r,
        at,
        meaning::meet(q, op, a, b),
    ) by {
        lemma_opposite(w, a, b, four);
        lemma_meet_order(q, w, op, a, b);
        assert(stays_truth(w, apart, at, apart_said(w, a, b, four)));
        assert(stays_truth(w, reversed, at, not(order_said(w, op, a, b))));
        assert(stays_truth(w, tested, at, order_said(w, op, a, b)));
    }
}

// Types that the query says ------------------------------------------------------------
/// What a text beside a value of a known type is read as.
proof fn lemma_read_right(w: World, at: Scope, right: Val, to: Ty, read: Val, b: Value)
    requires
        gives_converted(right, to, read),
        held(w, at, right, b),
        text_of(right) matches Some(s) ==> b == Value::Str(s) && read_as_meant(s) && (to is Time
            ==> meaning::dated(s) is Some) && (to is Ip ==> meaning::addressed(s) is Some),
    ensures
        held(
            w,
            at,
            read,
            if text_of(right) is Some {
                meaning::converted(to, b)
            } else {
                b
            },
        ),
{
    if text_of(right) is Some {
        assert(stays_worth(w, right.term, at, b));
        assert(stays_worth(w, read.term, at, meaning::converted(to, b)));
    } else {
        lemma_same_worth(w, right.term, read.term, at, b);
    }
}

/// An order whose left side has a type that the query or the index says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_orders_typed(
    r: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    read: Val,
    four: bool,
    by_address: bool,
)
    requires
        !(left.ty is Unknown || left.ty is Version || left.ty is Vector),
        !(right.ty is Version || right.ty is Vector),
        gives_converted(right, left.ty, read),
        by_address == (left.ty is Ip || read.ty is Ip),
        four ==> (text_of(right) matches Some(s) && (meaning::addressed(s) matches Some(v)
            && v matches Value::Ip(false, _))),
        !(op is Eq || op is Ne) ==> if by_address {
            orders_addresses(r, left, op, read, four)
        } else {
            tested_order(r, left, op, read)
        },
    ensures
        !(op is Eq || op is Ne) && (text_of(left) is Some ==> text_of(right) is Some) ==> orders(
            r,
            left,
            op,
            right,
        ),
{
    hide(meaning::meet);
    hide(order_said);
    if !(op is Eq || op is Ne) && (text_of(left) is Some ==> text_of(right) is Some) {
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, compared_of(q, op, left, a, right, b))]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, r, at, compared_of(q, op, left, a, right, b)) by {
            reveal(meaning::compared);
            lemma_read_right(w, at, right, left.ty, read, b);
            let y = if text_of(right) is Some {
                meaning::converted(left.ty, b)
            } else {
                b
            };
            if let Some(s) = text_of(right) {
                lemma_beside(Value::Ip(false, 0), s);
            }
            assert(plain_address(y));
            assert(compared_of(q, op, left, a, right, b) == meaning::meet(q, op, a, y));
            if by_address {
                assert(address_or_none(a) && address_or_none(y));
                assert(stays_truth(w, r, at, meaning::meet(q, op, a, y)));
            } else {
                lemma_meet_order(q, w, op, a, y);
                assert(!opposite(a, y));
            }
        }
    }
}

/// An order of a side whose type only the mapping says and one that is no text
/// of the query and has a type.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_orders_beside(
    r: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    by_address: bool,
)
    requires
        left.ty is Unknown,
        !(right.ty is Unknown || right.ty is Version || right.ty is Vector),
        text_of(right) is None,
        by_address == (right.ty is Ip),
        !(op is Eq || op is Ne) ==> if by_address {
            orders_addresses(r, left, op, right, false)
        } else {
            tested_order(r, left, op, right)
        },
    ensures
        !(op is Eq || op is Ne) ==> orders(r, left, op, right),
{
    hide(meaning::meet);
    hide(order_said);
    if !(op is Eq || op is Ne) {
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, compared_of(q, op, left, a, right, b))]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, r, at, compared_of(q, op, left, a, right, b)) by {
            reveal(meaning::compared);
            assert(compared_of(q, op, left, a, right, b) == meaning::meet(q, op, a, b));
            lemma_meet_order(q, w, op, a, b);
        }
    }
}

// A text beside a type that only the mapping says -----------------------------------------
/// An order beside a text, the text read as no date and no address.
pub(super) open spec fn said_plain(q: Asked, op: Compare, a: Value, s: Text, l: Text) -> Truth {
    if meaning::version_ordered(s) && second(q.env, l) {
        ordered_box(q.env, op, a, Value::Str(s))
    } else {
        meaning::meet(q, op, a, Value::Str(s))
    }
}

/// The same, the text read as a date where the value is one.
pub(super) open spec fn said_dated(q: Asked, op: Compare, a: Value, s: Text, l: Text) -> Truth {
    if meaning::dated(s) is Some && a is Time {
        meaning::meet(q, op, a, Value::Time(meaning::millis(meaning::dated(s)->0)))
    } else {
        said_plain(q, op, a, s, l)
    }
}

/// `r` says one of the two.
pub(super) open spec fn says_dated(r: Predicate, left: Val, op: Compare, right: Val) -> bool {
    forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
        #![trigger stays_truth(w, r, at, said_dated(q, op, a, text_of(right)->0, mapping_of(left))), held(w, at, right, b)]
        asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
            q,
            left,
            a,
            right,
            b,
        ) ==> stays_truth(w, r, at, said_dated(q, op, a, text_of(right)->0, mapping_of(left)))
}

/// What stands where the text is read as itself.
pub(super) open spec fn made_plain(
    r: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    mapped: bool,
) -> bool {
    if mapped {
        by_mapping_made(r, left, op, right)
    } else {
        tested_order(r, left, op, right)
    }
}

proof fn lemma_said_plain(
    q: Asked,
    w: World,
    r: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    mapped: bool,
    at: Scope,
    a: Value,
    b: Value,
)
    requires
        !(op is Eq || op is Ne),
        text_of(right) is Some,
        mapped == meaning::version_ordered(text_of(right)->0),
        made_plain(r, left, op, right, mapped),
        asked(q, w),
        held(w, at, left, a),
        held(w, at, right, b),
        premise_of(q, left, a, right, b),
    ensures
        stays_truth(w, r, at, said_plain(q, op, a, text_of(right)->0, mapping_of(left))),
{
    hide(meaning::meet);
    hide(order_said);
    hide(meaning::version_ordered);
    lemma_meet_order(q, w, op, a, b);
}

/// The text is no date.
pub(super) proof fn lemma_beside_no_time(
    plain: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    mapped: bool,
)
    requires
        text_of(right) matches Some(s) && instant_in(s) is None && mapped
            == meaning::version_ordered(s),
        !(op is Eq || op is Ne) ==> made_plain(plain, left, op, right, mapped),
    ensures
        !(op is Eq || op is Ne) ==> says_dated(plain, left, op, right),
{
    hide(said_plain);
    if !(op is Eq || op is Ne) {
        let s = text_of(right)->0;
        let l = mapping_of(left);
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, plain, at, said_dated(q, op, a, s, l)), held(w, at, right, b)]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, plain, at, said_dated(q, op, a, s, l)) by {
            lemma_said_plain(q, w, plain, left, op, right, mapped, at, a, b);
        }
    }
}

/// `r` is `then` where the left side is of this type, and `other` elsewhere.
pub(super) open spec fn where_made(
    r: Predicate,
    of: Val,
    name: Text,
    then: Predicate,
    other: Predicate,
) -> bool {
    &&& forall|w: World, at: Scope, v: Value, t: Truth|
        #![trigger held(w, at, of, v), stays_truth(w, then, at, t)]
        held(w, at, of, v) && is_a(v, name) && stays_truth(w, then, at, t) ==> stays_truth(
            w,
            r,
            at,
            t,
        )
    &&& forall|w: World, at: Scope, v: Value, t: Truth|
        #![trigger held(w, at, of, v), stays_truth(w, other, at, t)]
        held(w, at, of, v) && !is_a(v, name) && stays_truth(w, other, at, t) ==> stays_truth(
            w,
            r,
            at,
            t,
        )
}

/// Whether a value is of the type of this name in a module.
pub(super) open spec fn is_a(v: Value, name: Text) -> bool {
    !(v is Missing) && type_name(v) == name
}

/// The text is a date.
pub(super) proof fn lemma_beside_time(
    r: Predicate,
    plain: Predicate,
    typed: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    read: Val,
    mapped: bool,
)
    requires
        left.ty is Unknown,
        text_of(right) matches Some(s) && instant_in(s) is Some && mapped
            == meaning::version_ordered(s),
        !(op is Eq || op is Ne) ==> made_plain(plain, left, op, right, mapped),
        gives_converted(right, Ty::Time, read),
        !(op is Eq || op is Ne) ==> tested_order(typed, left, op, read),
        where_made(r, left, "time"@, typed, plain),
    ensures
        !(op is Eq || op is Ne) ==> says_dated(r, left, op, right),
{
    hide(said_plain);
    hide(meaning::meet);
    hide(order_said);
    if !(op is Eq || op is Ne) {
        let s = text_of(right)->0;
        let l = mapping_of(left);
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, said_dated(q, op, a, s, l)), held(w, at, right, b)]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, r, at, said_dated(q, op, a, s, l)) by {
            lemma_said_plain(q, w, plain, left, op, right, mapped, at, a, b);
            lemma_read_right(w, at, right, Ty::Time, read, b);
            let y = meaning::converted(Ty::Time, b);
            assert(held(w, at, read, y));
            assert(stays_truth(w, typed, at, order_said(w, op, a, y)));
            lemma_meet_order(q, w, op, a, y);
            lemma_time_and_ip(a);
        }
    }
}

/// The text is no address.
pub(super) proof fn lemma_beside_no_address(r: Predicate, left: Val, op: Compare, right: Val)
    requires
        left.ty is Unknown,
        right.ty is Text,
        !is_finer(right),
        text_of(right) matches Some(s) && super::value::address_of(s) is None,
        !(op is Eq || op is Ne) ==> says_dated(r, left, op, right),
    ensures
        !(op is Eq || op is Ne) && text_of(left) is None ==> orders(r, left, op, right),
{
    if !(op is Eq || op is Ne) && text_of(left) is None {
        let s = text_of(right)->0;
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, compared_of(q, op, left, a, right, b))]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, r, at, compared_of(q, op, left, a, right, b)) by {
            lemma_beside_whole(q, op, left, a, right, b, s);
            assert(stays_truth(w, r, at, said_dated(q, op, a, s, mapping_of(left))));
        }
    }
}

/// What `meaning` says beside such a text, by the value's type.
#[verifier::spinoff_prover]
proof fn lemma_beside_whole(
    q: Asked,
    op: Compare,
    left: Val,
    a: Value,
    right: Val,
    b: Value,
    s: Text,
)
    requires
        !(op is Eq || op is Ne),
        left.ty is Unknown,
        right.ty is Text,
        text_of(left) is None,
        text_of(right) == Some(s),
        !is_finer(right),
        premise_of(q, left, a, right, b),
    ensures
        compared_of(q, op, left, a, right, b) == if meaning::addressed(s) is Some && a is Ip {
            meaning::meet(q, op, a, meaning::addressed(s)->0)
        } else {
            said_dated(q, op, a, s, mapping_of(left))
        },
{
    hide(meaning::meet);
    hide(meaning::version_ordered);
    reveal(meaning::compared);
    lemma_finer(s);
}

/// The text is an address.
pub(super) proof fn lemma_beside_address(
    r: Predicate,
    dated: Predicate,
    typed: Predicate,
    left: Val,
    op: Compare,
    right: Val,
    read: Val,
    four: bool,
)
    requires
        left.ty is Unknown,
        right.ty is Text,
        !is_finer(right),
        text_of(right) matches Some(s) && super::value::address_of(s) is Some && (four ==> (
        meaning::addressed(s) matches Some(v) && v matches Value::Ip(false, _))),
        !(op is Eq || op is Ne) ==> says_dated(dated, left, op, right),
        gives_converted(right, Ty::Ip, read),
        !(op is Eq || op is Ne) ==> orders_addresses(typed, left, op, read, four),
        where_made(r, left, "ip"@, typed, dated),
    ensures
        !(op is Eq || op is Ne) && text_of(left) is None ==> orders(r, left, op, right),
{
    hide(meaning::meet);
    hide(said_dated);
    if !(op is Eq || op is Ne) && text_of(left) is None {
        let s = text_of(right)->0;
        let l = mapping_of(left);
        assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value|
            #![trigger stays_truth(w, r, at, compared_of(q, op, left, a, right, b))]
            asked(q, w) && held(w, at, left, a) && held(w, at, right, b) && premise_of(
                q,
                left,
                a,
                right,
                b,
            ) implies stays_truth(w, r, at, compared_of(q, op, left, a, right, b)) by {
            lemma_beside_whole(q, op, left, a, right, b, s);
            assert(stays_truth(w, dated, at, said_dated(q, op, a, s, l)));
            lemma_read_right(w, at, right, Ty::Ip, read, b);
            let y = meaning::converted(Ty::Ip, b);
            lemma_beside(Value::Ip(false, 0), s);
            lemma_time_and_ip(a);
            if a is Ip {
                assert(stays_truth(w, typed, at, meaning::meet(q, op, a, y)));
            }
        }
    }
}

// A whole order ---------------------------------------------------------------------------
/// What the lowering made of two operands of an order: the first of them beside
/// the second, a text of the query being the second.
#[verifier::opaque]
pub(super) open spec fn order_made(
    lv: Val,
    rv: Val,
    op: Compare,
    r: Predicate,
    swap: bool,
) -> bool {
    let text_first = text_of(lv) is Some && text_of(rv) is None;
    &&& swap ==> text_first || !(lv.ty is Unknown)
    &&& !swap ==> !text_first
    &&& swap ==> text_of(rv) is None
    &&& if swap {
        orders(r, rv, meaning::turned(op), lv)
    } else {
        orders(r, lv, op, rv)
    }
}

/// An order of two operands is what `meaning` asks of the sides.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_order_generic(
    q: Asked,
    w: World,
    r: Predicate,
    at: Scope,
    e: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    lv: Val,
    rv: Val,
    swap: bool,
)
    requires
        compare_of(e, op, left, right),
        !(op is Eq || op is Ne),
        agrees_compared(q, e),
        asked(q, w),
        order_made(lv, rv, op, r, swap),
        held(w, at, lv, meaning::value(q, left)),
        held(w, at, rv, meaning::value(q, right)),
        shaped(q.cols, lv, left),
        shaped(q.cols, rv, right),
    ensures
        stays_truth(w, r, at, generic(q, op, left, right)),
{
    hide(meaning::value);
    hide(meaning::type_of);
    hide(meaning::boxed);
    hide(held);
    hide(stays_truth);
    reveal(agrees_compared);
    reveal(order_made);
    let (a, b) = (meaning::value(q, left), meaning::value(q, right));
    let (ta, tb) = (lv.ty, rv.ty);
    let (at_text, bt) = (text_of(lv), text_of(rv));
    let l = meaning::order_id(q, left, right);
    lemma_text_value(q, left);
    lemma_text_value(q, right);
    let first = if swap {
        rv
    } else {
        lv
    };
    if first.ty is Unknown {
        assert(mapping_of(first) == meaning::mapping_id(
            q,
            if swap {
                right
            } else {
                left
            },
        ));
    }
    if swap {
        assert(premise_of(q, rv, b, lv, a));
        lemma_compared_turned(q, op, a, ta, at_text, b, tb, bt, l, mapping_of(rv));
        assert(stays_truth(w, r, at, compared_of(q, meaning::turned(op), rv, b, lv, a)));
    } else {
        assert(premise_of(q, lv, a, rv, b));
        lemma_compared_left(q, op, a, ta, at_text, b, tb, bt, l, mapping_of(lv));
        assert(stays_truth(w, r, at, compared_of(q, op, lv, a, rv, b)));
    }
}

/// The open value of the mapping counts only where the order goes by it.
proof fn lemma_compared_left(
    q: Asked,
    op: Compare,
    a: Value,
    ta: Ty,
    at: Option<Text>,
    b: Value,
    tb: Ty,
    bt: Option<Text>,
    l: Text,
    m: Text,
)
    requires
        meaning::order_by_mapping(a, ta, at, b, tb, bt) ==> l == m,
    ensures
        meaning::compared(q, op, a, ta, at, b, tb, bt, l) == meaning::compared(
            q,
            op,
            a,
            ta,
            at,
            b,
            tb,
            bt,
            m,
        ),
{
    reveal(meaning::compared);
}

/// An order of two operands is what `meaning` says of the comparison.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_truth_order(
    before: Lower<'_>,
    l1: Lower<'_>,
    l2: Lower<'_>,
    r: Predicate,
    expr: Expr,
    op: Compare,
    left: Expr,
    right: Expr,
    lv: Val,
    rv: Val,
    stands: Stands,
    whole: Stands,
    swap: bool,
)
    requires
        compare_of(expr, op, left, right),
        !(op is Eq || op is Ne),
        proved(expr),
        keeps(before, l1),
        keeps(l1, l2),
        stands.choosing == whole.choosing,
        stands.several == whole.several,
        gives_expr(l1, lv, left, stands),
        gives_expr(l2, rv, right, stands),
        order_made(lv, rv, op, r, swap),
    ensures
        truth_of(before, r, expr, whole),
{
    assert forall|q: Asked, w: World, at: Scope|
        fits(before, q, w, at) && covered(q, whole.choosing, expr) && steady_under(q, whole, expr)
            && !written_only(expr) implies #[trigger] stays_truth(
        w,
        r,
        at,
        said_of(q, expr, whole),
    ) by {
        lemma_sides_held(before, l1, l2, expr, op, left, right, lv, rv, stands, whole, q, w, at);
        lemma_order_generic(q, w, r, at, expr, op, left, right, lv, rv, swap);
        super::condition_proof::lemma_no_lone(expr);
        lemma_said_whole(q, expr, op, left, right, whole);
    }
}

} // verus!
