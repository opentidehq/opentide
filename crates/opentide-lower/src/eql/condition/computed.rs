//! What a script computes beside a literal: the answer, and that the module's test gives it.
//!
//! Only ghost code: a normal build has none of it.
use super::connected::answers;
use super::doubles::{asks_so, carries, is_followed, is_zero_value, lemma_meets_asked, one_zero};
use super::nulls::{gone_at, lemma_constant_runs, lemma_gone_stops, lemma_reads_unmapped};
use super::script::{columns_of, comes_to, grew, runs_of, sign_value, typed};
use super::{Bound, Cond, Lower, chain, renamed};
use crate::eql::admits;
use crate::eql::meaning::conditions::{
    computed_constant, constant, is_order, mapped_in, meets, names_on_the_way, of_other_kinds,
    only_places, some_computed, text_of_sign,
};
use crate::eql::meaning::values::{
    are_picks, computed, literal_in, may, minus, names_a_field, reads, stops, type_in,
    type_of_written, with_zero, worked,
};
use crate::eql::meaning::{Asked, asked};
use crate::esql::value::Ty;
use crate::form::{Predicate, Term};
use crate::indexed::{Written, compared, itself};
use crate::told::{there, true_when, worth};
use opentide_core::ByteSpan;
use opentide_eql::reading::{Expr, Says, Sign, lemma_parts_smaller, parts_of};
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::module::Op;
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

verus! {

/// The sign that is asked of the values: "`!=`" is that none is equal.
pub(super) open spec fn asked_sign(sign: Sign) -> Sign {
    if sign is Ne {
        Sign::Eq
    } else {
        sign
    }
}

/// Whether a side is one that a script or the planner computes and nothing boxes.
pub(super) open spec fn is_computed(of: Expr, literal: Written) -> bool {
    &&& !only_places(of)
    &&& literal_in(of) is None && !names_a_field(of) ==> !names_on_the_way(of)
    &&& literal_in(of) matches Some(own) ==> own is Text && literal is Text || own is Bool
        && literal is Bool
}

/// What a script answers of a side beside a literal.
pub(super) open spec fn script_answer(
    q: Asked,
    at: ByteSpan,
    left: Expr,
    sign: Sign,
    literal: Written,
) -> Option<bool> {
    let v = itself(literal);
    if !names_a_field(left) && literal_in(left) is None && of_other_kinds(
        type_in(q, left),
        type_of_written(literal),
    ) {
        Some(asked(q, text_of_sign(sign), at))
    } else if mapped_in(q, left) {
        Some(some_computed(q, left, asked_sign(sign), v) != (sign is Ne))
    } else {
        computed_constant(q, constant(q, left), sign, v)
    }
}

/// A plus before a side changes nothing.
proof fn lemma_plus(q: Asked, of: Expr, x: Expr, picks: Seq<Value>)
    requires
        of.says matches Says::Signed { minus: false, of: a } && *a == x,
        literal_in(of) is None,
    ensures
        computed(q, of, picks) == if stops(q, of, picks, false) {
            Value::Missing
        } else {
            computed(q, x, picks)
        },
        worked(q, of, picks) == worked(q, x, picks),
        may(q, of) == may(q, x),
        minus(q, of, picks) == minus(q, x, picks),
        stops(q, of, picks, false) == stops(q, x, picks, false),
{
}

/// What a script computes has the sign it carries where it is a zero.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_computed_signed(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        !stops(q, of, picks, false),
        literal_in(of) matches Some(w) ==> w is Text || w is Bool,
    ensures
        computed(q, of, picks) == with_zero(
            worked(q, of, picks),
            may(q, of) && minus(q, of, picks),
        ),
    decreases of,
{
    hide(stops);
    hide(minus);
    hide(crate::eql::meaning::values::run_may);
    lemma_parts_smaller(of);
    if literal_in(of) is Some {
        assert(worked(q, of, picks) == itself(literal_in(of)->0));
    } else if let Says::Signed { minus: false, of: x } = of.says {
        assert(parts_of(of)[0] == *x);
        lemma_plus(q, of, *x, picks);
        assert(literal_in(*x) matches Some(w) ==> !(w is Int || w is Real));
        if literal_in(*x) is Some {
            assert(worked(q, *x, picks) == itself(literal_in(*x)->0));
        } else {
            lemma_computed_signed(q, *x, picks);
        }
    }
}

/// Whether what carries the sign of a zero is worth one, and nothing carries one that is not
/// known.
pub(super) open spec fn carried_so(
    w: World,
    zeros: Option<Term>,
    at: Scope,
    under: Option<bool>,
) -> bool {
    match (zeros, under) {
        (Some(term), Some(below)) => worth(w, term, at, sign_value(below)),
        (None, None) => true,
        _ => false,
    }
}

/// Whether a test tells of a value and the sign beside it what is asked of them.
pub(super) open spec fn asks_of(
    last: Predicate,
    term: Term,
    zeros: Option<Term>,
    sign: Sign,
    v: Value,
    w: World,
) -> bool {
    forall|here: Scope, x: Value, under: Option<bool>|
        #![trigger worth(w, term, here, x), carried_so(w, zeros, here, under)]
        worth(w, term, here, x) && carried_so(w, zeros, here, under) ==> true_when(
            w,
            last,
            here,
            asks_so(
                |op: Op| compared(w.env, w.module.tokenizers, op, x, one_zero(v)),
                under,
                sign,
                v,
            ),
        )
}

/// The same in every world.
pub(super) open spec fn asks_beside(
    last: Predicate,
    term: Term,
    zeros: Option<Term>,
    sign: Sign,
    v: Value,
) -> bool {
    forall|w: World|
        #![trigger admits(w.module, w.env)]
        admits(w.module, w.env) ==> asks_of(last, term, zeros, sign, v, w)
}

/// Nothing that stops has a value that stands so.
pub(super) proof fn lemma_missing_meets(q: Asked, sign: Sign, v: Value)
    ensures
        !meets(q, Value::Missing, sign, v),
{
    assert(listed(one(Value::Missing)) =~= seq![Value::Missing]);
}

/// Some picks of the fields are as the test of a script says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_script_meets(
    start: Lower,
    read: Lower,
    of: Expr,
    term: Term,
    zeros: Option<Term>,
    last: Predicate,
    ran: Predicate,
    sign: Sign,
    v: Value,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        start.fits(q, w, at),
        start.reads.script matches Some(before) && before@.len() == 0,
        !start.reads.places,
        grew(start, read, reads(of), runs_of(of, false), comes_to(of, term, zeros, false)),
        literal_in(of) matches Some(own) ==> own is Text || own is Bool,
        zeros is Some == (is_zero_value(v) && may(q, of)),
        is_followed(sign, v),
        asks_of(last, term, zeros, sign, v, w),
        read.reads.script matches Some(after) && chain::ended(after@, ran, last),
    ensures
        true_when(w, ran, at, some_computed(q, of, sign, v)),
{
    hide(meets);
    hide(asks_so);
    hide(computed);
    hide(worked);
    hide(stops);
    hide(may);
    hide(minus);
    hide(with_zero);
    hide(is_followed);
    let after = read.reads.script->0@;
    let fields = reads(of);
    let hold = |p: Seq<Value>| meets(q, computed(q, of, p), sign, v);
    assert(start.reads.script->0@ =~= Seq::<Bound>::empty());
    let empty = Seq::<Bound>::empty();
    assert(after.take(0) =~= empty);
    assert(chain::columns(empty) =~= Seq::<Text>::empty());
    assert(chain::columns(after) =~= columns_of(renamed(start.renamed), fields));
    assert(chain::of_fields(q, at, after, fields));
    assert(chain::readable(after) ==> forall|picks: Seq<Value>, here: Scope| #[trigger]
        chain::named(w, at, after, picks, here) ==> true_when(w, last, here, hold(picks))) by {
        if chain::readable(after) {
            assert forall|picks: Seq<Value>, here: Scope| #[trigger]
                chain::named(w, at, after, picks, here) implies true_when(
                w,
                last,
                here,
                hold(picks),
            ) by {
                chain::lemma_named(w, at, after, picks, here);
                assert(picks.len() == fields.len());
                assert(after.take(after.len() as int) =~= after);
                assert(picks.subrange(0, fields.len() as int) =~= picks);
                let x = worked(q, of, picks);
                assert(worth(w, term, here, x) && !stops(q, of, picks, false));
                let below = may(q, of) && minus(q, of, picks);
                let under = if zeros is Some {
                    Some(below)
                } else {
                    None
                };
                assert(carried_so(w, zeros, here, under));
                lemma_computed_signed(q, of, picks);
                lemma_meets_asked(q, x, below, under, sign, v);
                lemma_same_asked(q, w, x, under, sign, v);
            }
        }
    }
    assert(chain::readable(after) ==> forall|picks: Seq<Value>| #[trigger]
        are_picks(q, fields, picks) && hold(picks) ==> exists|here: Scope| #[trigger]
            chain::named(w, at, after, picks, here)) by {
        if chain::readable(after) {
            assert forall|picks: Seq<Value>| #[trigger]
                are_picks(q, fields, picks) && hold(picks) implies exists|here: Scope| #[trigger]
                chain::named(w, at, after, picks, here) by {
                assert(chain::named(w, at, empty, Seq::empty(), at));
                if stops(q, of, picks, false) {
                    lemma_stopped(q, of, picks);
                    lemma_missing_meets(q, sign, v);
                }
                assert(runs_of(of, false)(q, picks));
                assert(Seq::<Value>::empty() + picks =~= picks);
            }
        }
    }
    assert(chain::sound(w, at, empty));
    assert(chain::answers(q, w, at, after, fields, last, hold));
    assert((exists|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks) && hold(picks))
        == some_computed(q, of, sign, v)) by {
        if some_computed(q, of, sign, v) {
            let picks = choose|picks: Seq<Value>| #[trigger]
                are_picks(q, reads(of), picks) && meets(q, computed(q, of, picks), sign, v);
            assert(hold(picks));
        }
    }
}

proof fn lemma_stopped(q: Asked, of: Expr, picks: Seq<Value>)
    requires
        stops(q, of, picks, false),
    ensures
        computed(q, of, picks) is Missing,
{
}

/// The world asked is the module's.
proof fn lemma_same_asked(q: Asked, w: World, x: Value, under: Option<bool>, sign: Sign, v: Value)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
    ensures
        asks_so(|op: Op| compared(w.env, w.module.tokenizers, op, x, one_zero(v)), under, sign, v)
            == asks_so(|op: Op| compared(q.env, q.own, op, x, one_zero(v)), under, sign, v),
{
    assert((|op: Op| compared(w.env, w.module.tokenizers, op, x, one_zero(v))) =~= (|op: Op|
        compared(q.env, q.own, op, x, one_zero(v))));
}

/// Where no index has a field of it, what a script finds is what the constant is.
pub(super) proof fn lemma_constant_meets(q: Asked, of: Expr, literal: Written, sign: Sign)
    requires
        !mapped_in(q, of),
        is_computed(of, literal),
        !(literal is Null),
    ensures
        some_computed(q, of, sign, itself(literal)) == meets(
            q,
            constant(q, of),
            sign,
            itself(literal),
        ),
        names_a_field(of) ==> constant(q, of) is Missing,
{
    hide(meets);
    hide(only_places);
    hide(names_on_the_way);
    hide(worked);
    let v = itself(literal);
    let none = Seq::new(reads(of).len(), |i: int| Value::Missing);
    lemma_reads_unmapped(q, of);
    assert(are_picks(q, reads(of), none)) by {
        assert forall|i: int| 0 <= i < reads(of).len() implies crate::eql::meaning::values::picked(
            crate::eql::meaning::value_of(q, reads(of)[i].0),
            #[trigger] none[i],
        ) by {
            assert(gone_at(q, reads(of), i));
        }
    }
    assert forall|picks: Seq<Value>| #[trigger] are_picks(q, reads(of), picks) implies picks
        == none by {
        assert forall|i: int| 0 <= i < picks.len() implies #[trigger] picks[i] == none[i] by {
            assert(gone_at(q, reads(of), i));
            assert(crate::eql::meaning::values::picked(
                crate::eql::meaning::value_of(q, reads(of)[i].0),
                picks[i],
            ));
        }
        assert(picks =~= none);
    }
    assert(some_computed(q, of, sign, v) == meets(q, computed(q, of, none), sign, v));
    lemma_missing_meets(q, sign, v);
    assert(!meets(q, Value::List(Seq::empty()), sign, v)) by {
        reveal(meets);
        assert(listed(one(Value::List(Seq::<Value>::empty()))) =~= Seq::<Value>::empty());
    }
    if names_a_field(of) {
        lemma_gone_stops(q, of, none);
        assert(computed(q, of, none) is Missing);
        assert(literal_in(of) is None);
    } else if literal_in(of) is None {
        lemma_constant_runs(q, of, none);
    } else {
        assert(!stops(q, of, none, false));
    }
}

/// What the answer is of a script that finds `t`.
pub(super) open spec fn concluded_answer(q: Asked, left: Expr, sign: Sign, t: bool) -> Option<
    bool,
> {
    if !is_order(sign) {
        Some(t != (sign is Ne))
    } else if if names_a_field(left) {
        mapped_in(q, left)
    } else {
        there(constant(q, left))
    } {
        Some(t)
    } else {
        None
    }
}

/// Whether `r` answers so what the script of `old` finds, `last` being its test. Where no
/// index has a field of it no script finds one.
pub(super) open(super) spec fn concludes(
    old: Lower,
    r: Cond,
    left: Expr,
    sign: Sign,
    last: Predicate,
) -> bool {
    exists|found: Predicate|
        {
            &&& #[trigger] chain::ended(old.reads.script->0@, found, last)
            &&& forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger old.fits(q, w, at), true_when(w, found, at, t)]
                old.fits(q, w, at) && true_when(w, found, at, t) && (is_order(sign)
                    && names_a_field(left) && !mapped_in(q, left) ==> !t) ==> answers(
                    w,
                    r,
                    at,
                    concluded_answer(q, left, sign, t),
                )
        }
}

/// That is the answer of the meaning.
proof fn lemma_concluded(q: Asked, at: ByteSpan, left: Expr, sign: Sign, literal: Written)
    requires
        is_computed(left, literal),
        !(literal is Null),
        !(!names_a_field(left) && literal_in(left) is None && of_other_kinds(
            type_in(q, left),
            type_of_written(literal),
        )),
    ensures
        ({
            let t = some_computed(q, left, asked_sign(sign), itself(literal));
            &&& concluded_answer(q, left, sign, t) == script_answer(q, at, left, sign, literal)
            &&& names_a_field(left) && !mapped_in(q, left) ==> !t
        }),
{
    hide(meets);
    hide(some_computed);
    hide(is_computed);
    hide(constant);
    hide(mapped_in);
    if !mapped_in(q, left) {
        lemma_constant_meets(q, left, literal, asked_sign(sign));
        lemma_missing_meets(q, asked_sign(sign), itself(literal));
        lemma_constant_there(q, left);
    }
    if !names_a_field(left) {
        super::nulls::lemma_nameless_unmapped(q, left);
    }
}

/// A constant has a value or is none.
proof fn lemma_constant_there(q: Asked, of: Expr)
    ensures
        there(constant(q, of)) || constant(q, of) is Missing,
{
    hide(computed);
    hide(worked);
    hide(stops);
    lemma_literal_there(of);
}

/// Of two other kinds it is a box.
pub(super) proof fn lemma_kinds_boxed(
    old: Lower,
    start: Lower,
    r: Cond,
    left: Expr,
    sign: Sign,
    literal: Written,
    ty: Ty,
    carried: bool,
)
    requires
        forall|q: Asked, w: World, at: Scope| #[trigger]
            old.fits(q, w, at) ==> start.fits(q, w, at),
        typed(start, left, ty, carried),
        !names_a_field(left),
        literal_in(left) is None,
        of_other_kinds(ty, type_of_written(literal)),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                Some(asked(q, text_of_sign(sign), old.asking)),
            ),
    ensures
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                script_answer(q, old.asking, left, sign, literal),
            ),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at)]
        old.fits(q, w, at) implies answers(
        w,
        r,
        at,
        script_answer(q, old.asking, left, sign, literal),
    ) by {
        assert(start.fits(q, w, at));
        assert(ty == type_in(q, left));
    }
}

/// All of it: a script beside a literal answers as the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_beside_computed(
    old: Lower,
    start: Lower,
    read: Lower,
    asker: Lower,
    left: Expr,
    sign: Sign,
    literal: Written,
    ty: Ty,
    term: Term,
    zeros: Option<Term>,
    last: Predicate,
    r: Cond,
)
    requires
        forall|q: Asked, w: World, at: Scope| #[trigger]
            old.fits(q, w, at) ==> start.fits(q, w, at) && asker.fits(q, w, at),
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> is_computed(left, literal) && is_followed(sign, itself(literal)),
        !(literal is Null),
        names_a_field(left) || literal_in(left) is Some || !of_other_kinds(
            ty,
            type_of_written(literal),
        ),
        start.reads.script matches Some(before) && before@.len() == 0,
        !start.reads.places,
        start.reads.signs == is_zero_value(itself(literal)),
        grew(start, read, reads(left), runs_of(left, false), comes_to(left, term, zeros, false)),
        typed(start, left, ty, zeros is Some),
        asks_beside(last, term, zeros, asked_sign(sign), itself(literal)),
        read.reads.script is Some,
        asker.reads == read.reads,
        concludes(asker, r, left, sign, last),
    ensures
        forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> answers(
                w,
                r,
                at,
                script_answer(q, old.asking, left, sign, literal),
            ),
{
    hide(script_answer);
    hide(concluded_answer);
    hide(some_computed);
    hide(grew);
    hide(asks_of);
    hide(is_followed);
    hide(answers);
    hide(type_in);
    hide(may);
    hide(mapped_in);
    hide(chain::ended);
    let bounds = asker.reads.script->0@;
    let found = choose|found: Predicate|
        {
            &&& #[trigger] chain::ended(bounds, found, last)
            &&& forall|q: Asked, w: World, at: Scope, t: bool|
                #![trigger asker.fits(q, w, at), true_when(w, found, at, t)]
                asker.fits(q, w, at) && true_when(w, found, at, t) && (is_order(sign)
                    && names_a_field(left) && !mapped_in(q, left) ==> !t) ==> answers(
                    w,
                    r,
                    at,
                    concluded_answer(q, left, sign, t),
                )
        };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at)]
        old.fits(q, w, at) implies answers(
        w,
        r,
        at,
        script_answer(q, old.asking, left, sign, literal),
    ) by {
        assert(start.fits(q, w, at) && asker.fits(q, w, at));
        assert(admits(w.module, w.env));
        let v = itself(literal);
        let asks = asked_sign(sign);
        assert(is_followed(asks, v)) by {
            reveal(is_followed);
        }
        lemma_script_meets(start, read, left, term, zeros, last, found, asks, v, q, w, at);
        assert(true_when(w, found, at, some_computed(q, left, asks, v)));
        lemma_concluded(q, old.asking, left, sign, literal);
    }
}

proof fn lemma_literal_there(of: Expr)
    ensures
        literal_in(of) matches Some(w) ==> w is Null || there(itself(w)),
{
}

} // verus!
