//! The proofs of comparisons: what the tests of the lowering say of two values,
//! and that it is what `meaning` says of them.

#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Constant, Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, lemma_plain_options, lemma_test, lemma_usual};
#[cfg(verus_keep_ghost)]
use crate::made::{compares, constant_says, each, put_in, says, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::exact::only;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_plain_gives, lemma_typed, plain, value_in, worth};
#[cfg(verus_keep_ghost)]
use crate::words::{Elements, Truth as Word};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::Expr;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::fits::{const_of, read_as_meant, text_of};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
#[cfg(verus_keep_ghost)]
use super::value::{Ty, Val, address_of};

verus! {

/// A value as a test of one element reads it: several are none.
pub(super) open spec fn unlisted(v: Value) -> Value {
    if one(v) is List {
        Value::Missing
    } else {
        v
    }
}

/// An address as Elasticsearch holds one. It has one form for an IPv4 address,
/// where a module tells it from the IPv6 one it maps to.
pub(super) open spec fn plain_address(v: Value) -> bool {
    one(v) matches Value::Ip(six, n) ==> if six {
        !(0xffff_0000_0000 <= n <= 0xffff_ffff_ffff)
    } else {
        n < 0x1_0000_0000
    }
}

/// What a test of `v` against these says, a list having no answer.
pub(super) open spec fn compared_any(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    v: Value,
    vs: Seq<Value>,
) -> Truth {
    any(
        vs.map_values(
            |x: Value| compare(e, own, plain(op, Case::Exact), unlisted(v), unlisted(x)),
        ),
    )
}

/// A value of the lowering that is worth `v`, one value where it says so.
pub(super) open spec fn held(w: World, at: Scope, of: Val, v: Value) -> bool {
    &&& stays_worth(w, of.term, at, v)
    &&& of.one ==> !(v is List)
}

pub(super) open spec fn held_each(w: World, at: Scope, of: Seq<Val>, vs: Seq<Value>) -> bool {
    &&& vs.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> held(w, at, #[trigger] of[i], vs[i])
}

/// The operators whose test is the usual one.
pub(super) open spec fn usual_op(op: Op, m: means::Op) -> bool {
    &&& match op {
        Op::Eq(None) | Op::Lt | Op::Le | Op::Gt | Op::Ge => true,
        _ => false,
    }
    &&& crate::made::op_says(op, m)
}

/// `r` is the test of `of` against these values, unknown where there is none,
/// and of one element where `single` says so.
pub(super) open spec fn tests_these(
    r: Predicate,
    first: Predicate,
    of: Term,
    op: Op,
    values: Seq<Term>,
    single: bool,
) -> bool {
    &&& compares(first.formal(), of.formal(), op, each(values), Word::Unknown.formal())
    &&& single ==> put_in(first.formal(), "elements"@, Elements::Single.chosen(), r.formal())
    &&& !single ==> r.formal() == first.formal()
}

/// A text the query writes is that text.
pub(super) proof fn lemma_text_value(q: Asked, of: Expr)
    ensures
        meaning::text_literal(of) matches Some(s) ==> meaning::value(q, of) == Value::Str(s),
{
}

// What `any` comes to -------------------------------------------------------------
pub(super) proof fn lemma_any_one(t: Truth)
    ensures
        any(seq![t]) == t,
{
    assert(seq![t][0] == t);
    assert(seq![t].contains(t));
}

pub(super) proof fn lemma_any_add(a: Seq<Truth>, b: Seq<Truth>, c: Seq<Truth>)
    requires
        any(a) == any(b),
    ensures
        any(a + c) == any(b.push(any(c))),
{
    let t = any(c);
    assert forall|x: Truth| #[trigger] (a + c).contains(x) <==> a.contains(x) || c.contains(x) by {
        if a.contains(x) {
            let i = choose|i: int| 0 <= i < a.len() && a[i] == x;
            assert((a + c)[i] == x);
        }
        if c.contains(x) {
            let i = choose|i: int| 0 <= i < c.len() && c[i] == x;
            assert((a + c)[a.len() + i] == x);
        }
    }
    assert forall|x: Truth| #[trigger] b.push(t).contains(x) <==> b.contains(x) || x == t by {
        if b.contains(x) {
            let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
            assert(b.push(t)[i] == x);
        }
        if x == t {
            assert(b.push(t)[b.len() as int] == x);
        }
    }
}

// What a test says ----------------------------------------------------------------
proof fn lemma_flat_ones(of: Seq<Seq<Value>>, to: Seq<Value>)
    requires
        of.len() == to.len(),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] == seq![to[i]],
    ensures
        of.flatten() == to,
    decreases of.len(),
{
    reveal_with_fuel(Seq::flatten, 1);
    if of.len() > 0 {
        lemma_flat_ones(of.drop_first(), to.drop_first());
        assert(of.first() == seq![to[0]]) by {
            assert(of[0] == seq![to[0]]);
        }
        assert(of.flatten() =~= to);
    } else {
        assert(of.flatten() =~= to);
    }
}

/// What a usual test of these says of a value and the values it is read against.
proof fn lemma_test_says(w: World, p: means::Test, single: bool, v: Value, vs: Seq<Value>)
    requires
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
        p.op is Eq || p.op is Lt || p.op is Le || p.op is Gt || p.op is Ge,
        p.elements == means::Choice::Set(
            if single {
                Elements::Single
            } else {
                Elements::Any
            },
        ),
        p.matches == means::Choice::Set(opentide_semantics::words::Quantor::Any),
        p.negated == means::Choice::Set(false),
        p.missing == means::Choice::Set(Truth::Unknown),
        p.both_missing == p.missing,
        !single ==> !(one(v) is List) && forall|i: int|
            0 <= i < vs.len() ==> !(one(#[trigger] vs[i]) is List),
    ensures
        opentide_semantics::test::test(w.env, w.module.tokenizers, p, v, vs) == compared_any(
            w.env,
            w.module.tokenizers,
            p.op,
            v,
            vs,
        ),
{
    reveal(opentide_semantics::test::test);
    let e = w.env;
    let own = w.module.tokenizers;
    let how = if single {
        Elements::Single
    } else {
        Elements::Any
    };
    let against = compared_with(vs, how);
    let read = vs.map_values(|x: Value| unlisted(x));
    if single {
        assert(against =~= read);
    } else {
        let parts = vs.map_values(
            |x: Value|
                match one(x) {
                    Value::List(items) => if items.len() == 0 {
                        seq![Value::Missing]
                    } else {
                        items
                    },
                    x => seq![x],
                },
        );
        let ones = vs.map_values(|x: Value| one(x));
        assert forall|i: int| 0 <= i < parts.len() implies #[trigger] parts[i] == seq![ones[i]] by {
            assert(!(one(vs[i]) is List));
        }
        lemma_flat_ones(parts, ones);
        assert(against =~= ones);
    }
    let x = one(v);
    let tested = if single && x is List {
        Value::Missing
    } else {
        x
    };
    let ours = vs.map_values(
        |y: Value| compare(e, own, plain(p.op, Case::Exact), unlisted(v), unlisted(y)),
    );
    let theirs = against.map_values(|y: Value| compare(e, own, p, tested, y));
    assert(theirs =~= ours) by {
        assert forall|i: int| 0 <= i < vs.len() implies #[trigger] theirs[i] == ours[i] by {
            lemma_one_twice(v);
            lemma_one_twice(vs[i]);
        }
    }
    if tested is Missing && exists|i: int|
        0 <= i < against.len() && (#[trigger] against[i]) is Missing {
        let i = choose|i: int| 0 <= i < against.len() && (#[trigger] against[i]) is Missing;
        assert(ours[i] == Truth::Unknown);
        assert(ours.contains(Truth::Unknown));
        assert(!ours.contains(Truth::True)) by {
            assert forall|j: int| 0 <= j < ours.len() implies ours[j] != Truth::True by {
                assert(theirs[j] == ours[j]);
            }
        }
    }
}

pub(super) proof fn lemma_one_twice(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_twice(items[0]);
        }
    }
}

/// What a test says of the values that its terms are worth.
pub(super) proof fn lemma_tests_say(
    w: World,
    r: Predicate,
    first: Predicate,
    of: Term,
    op: Op,
    m: means::Op,
    values: Seq<Term>,
    single: bool,
    at: Scope,
    v: Value,
    vs: Seq<Value>,
)
    requires
        tests_these(r, first, of, op, values, single),
        usual_op(op, m),
        stays_worth(w, of, at, v),
        vs.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> stays_worth(w, #[trigger] values[i], at, vs[i]),
        !single ==> !(one(v) is List) && forall|i: int|
            0 <= i < vs.len() ==> !(one(#[trigger] vs[i]) is List),
    ensures
        stays_truth(w, r, at, compared_any(w.env, w.module.tokenizers, m, v, vs)),
{
    reveal_strlit("elements");
    reveal_strlit("match");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("as");
    let t = compared_any(w.env, w.module.tokenizers, m, v, vs);
    let listed = each(values);
    let missing = Word::Unknown.formal();
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies crate::told::exact::may_be(
        w,
        r,
        here,
        only(t),
    ) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies crate::told::exact::comes_to(
            w,
            p,
            here,
            only(t),
        ) by {
            lemma_plain_options(first.formal(), of.formal(), op, listed, missing);
            if single {
                lemma_test(first.formal(), r.formal(), of.formal(), op, listed, missing, p);
                Elements::Single.lemma_reads();
            } else {
                lemma_usual(r.formal(), of.formal(), op, listed, missing, p);
            }
            Word::Unknown.lemma_reads();
            let test = p->Test_0;
            assert(worth(w, of, here, v));
            assert(says_term(of.formal(), test.test));
            assert(test.values.len() == values.len());
            assert forall|i: int| 0 <= i < vs.len() implies crate::told::gives(
                w,
                #[trigger] test.values[i],
                here,
                vs[i],
            ) by {
                assert(stays_worth(w, values[i], at, vs[i]));
                assert(worth(w, values[i], here, vs[i]));
                assert(listed->List_0[i] == values[i].formal());
                assert(says_term(listed->List_0[i], test.values[i]));
            }
            crate::told::exact::lemma_test_comes(w, test, here, v, vs);
            lemma_test_says(w, test, single, v, vs);
        }
    }
}

// Constants ------------------------------------------------------------------------
/// A constant that has a value of its own is worth it.
pub(super) proof fn lemma_read_constant(w: World, of: Constant, term: Term, at: Scope)
    requires
        value_in(of) is Some,
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                of.says(),
                v,
            )),
    ensures
        stays_worth(w, term, at, value_in(of)->0),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        term,
        here,
        value_in(of)->0,
    ) by {
        lemma_constant_worth(w, of, term, here);
    }
}

/// Two terms that are written the same are worth the same.
pub(super) proof fn lemma_same_worth(w: World, of: Term, r: Term, at: Scope, v: Value)
    requires
        stays_worth(w, of, at, v),
        r.formal() == of.formal(),
    ensures
        stays_worth(w, r, at, v),
{
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, r, here, v) by {
        assert(worth(w, of, here, v));
    }
}

/// An address written as a constant is worth what the text of it reads as.
pub(super) proof fn lemma_ip_worth(w: World, text: String, term: Term, at: Scope)
    requires
        meaning::addressed(text@) is Some,
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Ip(text).says(),
                v,
            )),
    ensures
        stays_worth(w, term, at, meaning::addressed(text@)->0),
{
    let v = meaning::addressed(text@)->0;
    lemma_typed(formal::Json::Str(text@), "ip"@);
    reveal(form::constant);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, term, here, v) by {
        assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies crate::told::gives(
            w,
            x,
            here,
            v,
        ) by {
            assert(constant_says(Constant::Ip(text).says(), x->Const_0));
            lemma_plain_gives(w, x, here, v);
        }
    }
}

} // verus!
