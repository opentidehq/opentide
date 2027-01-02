//! The proofs of comparisons: what the tests of the lowering say of two values,
//! and that it is what `meaning` says of them.

#[cfg(verus_keep_ghost)]
use super::compared_said::mapped_address;
use crate::form::{Argument, Boxed};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Constant, Op, Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, lemma_plain_options, lemma_test, lemma_usual};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, plainly};
#[cfg(verus_keep_ghost)]
use crate::made::{compares, constant_says, each, put_in, says, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::texts::time::instant_in;
#[cfg(verus_keep_ghost)]
use crate::told::exact::only;
#[cfg(verus_keep_ghost)]
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, asks, gives, lemma_asks_worth, lemma_constant_worth, lemma_plain_gives, lemma_typed,
    plain, value_in, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::{Elements, Truth as Word};
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::Compare;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::Expr;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, lemma_compared_ones};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Depends, OnFailure, Repeats};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::condition_proof::lemma_stays_truth_of;
#[cfg(verus_keep_ghost)]
use super::fits::{const_of, gives_converted, read_as_meant, text_of};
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
    any(vs.map_values(compared_to(e, own, op, v)))
}

/// What a test of `v` against one value says.
pub(super) open spec fn compared_to(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    v: Value,
) -> spec_fn(Value) -> Truth {
    |x: Value| compare(e, own, plain(op, Case::Exact), unlisted(v), unlisted(x))
}

/// A value of the lowering that is worth `v`, one value where it says so.
pub(super) open spec fn held(w: World, at: Scope, of: Val, v: Value) -> bool {
    &&& plainly(of.term.formal())
    &&& stays_worth(w, of.term, at, v)
    &&& of.one ==> !(v is List)
}

/// A question that belongs to the run.
pub(super) open spec fn asked(q: Asked, w: World) -> bool {
    &&& admits(w.module, w.env)
    &&& q.env == w.env
    &&& q.own == w.module.tokenizers
}

pub(super) open spec fn held_each(w: World, at: Scope, of: Seq<Val>, vs: Seq<Value>) -> bool {
    &&& vs.len() == of.len()
    &&& forall|i: int| 0 <= i < of.len() ==> held(w, at, #[trigger] of[i], vs[i])
}

/// The operators whose test is the usual one.
pub(super) open spec fn usual_op(op: Op, m: means::Op) -> bool {
    &&& match op {
        Op::Eq(None) | Op::Lt | Op::Le | Op::Gt | Op::Ge | Op::Cidr => true,
        _ => false,
    }
    &&& crate::made::op_says(op, m)
}

/// The terms of some values.
pub(super) open spec fn terms_of(of: Seq<Val>) -> Seq<Term> {
    of.map_values(|x: Val| x.term)
}

/// Whether the test of a value against these takes one element: where one of
/// them may be a list.
pub(super) open spec fn single_test(of: Val, values: Seq<Val>) -> bool {
    !of.one || exists|i: int| 0 <= i < values.len() && !(#[trigger] values[i]).one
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

// Whether a value is one of some others ------------------------------------------
/// The values a text may stand for, beside a value of any type.
pub(super) open spec fn readings_of(s: Text) -> Seq<Value> {
    let time = match meaning::dated(s) {
        Some(at) => seq![Value::Time(at)],
        None => Seq::empty(),
    };
    let ip = match meaning::addressed(s) {
        Some(address) => seq![address],
        None => Seq::empty(),
    };
    let truth = if boolean_word(fold(Case::Ascii, s)) {
        seq![Value::Bool(fold(Case::Ascii, s) == "true"@)]
    } else {
        Seq::empty()
    };
    seq![Value::Str(s)] + time + ip + truth
}

/// Whether a text, in lower case, is one that people write for a boolean.
pub(super) open spec fn boolean_word(s: Text) -> bool {
    s == "true"@ || s == "false"@ || s == "yes"@ || s == "no"@ || s == "on"@ || s == "off"@
}

/// Whether a value is a text that is a date with more than milliseconds, as the
/// lowering reads it.
pub(super) open spec fn is_finer(of: Val) -> bool {
    text_of(of) matches Some(s) && instant_in(s) matches Some(at) && at % 1_000_000 != 0
}

/// The terms of [`readings_of`] are worth them: the text, and what it reads as
/// a date, as an address and as a boolean.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_readings_worth(
    w: World,
    of: Term,
    at: Scope,
    s: Text,
    first: Term,
    time: Seq<Term>,
    moment: i64,
    ip: Seq<Term>,
    own: String,
    truth: Seq<Term>,
)
    requires
        read_as_meant(s),
        stays_worth(w, of, at, Value::Str(s)),
        plainly(of.formal()),
        first.formal() == of.formal(),
        time.len() == (if instant_in(s) is Some {
            1nat
        } else {
            0
        }),
        time.len() == 1 ==> instant_in(s) == Some(moment as int) && plainly(time[0].formal())
            && forall|x: means::Term| #[trigger]
            says_term(time[0].formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Time(moment).says(),
                v,
            )),
        ip.len() == (if address_of(s) is Some {
            1nat
        } else {
            0
        }),
        ip.len() == 1 ==> address_of(s) == Some(own@) && plainly(ip[0].formal()) && forall|
            x: means::Term,
        | #[trigger]
            says_term(ip[0].formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Ip(own).says(),
                v,
            )),
        truth.len() == (if boolean_word(fold(Case::Ascii, s)) {
            1nat
        } else {
            0
        }),
        truth.len() == 1 ==> plainly(truth[0].formal()) && forall|x: means::Term| #[trigger]
            says_term(truth[0].formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Bool(fold(Case::Ascii, s) == "true"@).says(),
                v,
            )),
    ensures
        ({
            let all = seq![first] + time + ip + truth;
            &&& all.len() == readings_of(s).len()
            &&& forall|k: int|
                0 <= k < all.len() ==> plainly((#[trigger] all[k]).formal()) && stays_worth(
                    w,
                    all[k],
                    at,
                    readings_of(s)[k],
                )
        }),
{
    reveal_strlit("true");
    reveal_strlit("false");
    let all = seq![first] + time + ip + truth;
    lemma_same_worth(w, of, first, at, Value::Str(s));
    if time.len() == 1 {
        lemma_read_constant(w, Constant::Time(moment), time[0], at);
    }
    if ip.len() == 1 {
        lemma_ip_worth(w, own, ip[0], at);
    }
    if truth.len() == 1 {
        lemma_read_constant(w, Constant::Bool(fold(Case::Ascii, s) == "true"@), truth[0], at);
    }
    assert forall|k: int| 0 <= k < all.len() implies plainly((#[trigger] all[k]).formal())
        && stays_worth(w, all[k], at, readings_of(s)[k]) by {
        if k == 0 {
        } else if k < 1 + time.len() {
            assert(all[k] == time[0]);
        } else if k < 1 + time.len() + ip.len() {
            assert(all[k] == ip[0]);
        } else {
            assert(all[k] == truth[0]);
        }
    }
}

/// Whether two numbers compare as two `double`s do: Elasticsearch reads a whole number
/// beside a fraction as one, and `9007199254740993 == 9007199254740992.0` is true to it.
pub(super) open spec fn alike_as_doubles(a: Value, b: Value) -> bool {
    let small = |v: Value, w: Value|
        one(v) matches Value::Int(n) ==> one(w) is Real ==> -0x20_0000_0000_0000 <= n
            <= 0x20_0000_0000_0000;
    small(a, b) && small(b, a)
}

/// What the two sides of an `==` have to be for the lowering to read them as
/// `meaning` does: each with the type it has, the text the query writes and its
/// value. Elasticsearch refuses what the last lines leave out: an `IN` whose
/// value is a text and whose list holds what is no text, `"true" IN (flag)`.
pub(super) open spec fn agrees_pair(
    ta: Ty,
    a_text: Option<Text>,
    a: Value,
    tb: Ty,
    b_text: Option<Text>,
    b: Value,
) -> bool {
    &&& plain_address(a) && plain_address(b) && alike_as_doubles(a, b)
    &&& a_text matches Some(s) ==> a == Value::Str(s) && read_as_meant(s)
    &&& b_text matches Some(s) ==> b == Value::Str(s) && read_as_meant(s) && (ta is Time
        ==> meaning::dated(s) is Some) && (ta is Ip ==> meaning::addressed(
        s,
    ) is Some)
    // Beside a boolean in a column of no known type the theorem reads `true` and
    // `false` alone.
    &&& b_text matches Some(s) ==> (ta is Unknown && one(a) is Bool ==> fold(Case::Ascii, s)
        == "true"@ || fold(Case::Ascii, s) == "false"@)
    &&& a_text is Some && b_text is None ==> (tb is Text || tb is Unknown || tb is Null) && (one(
        b,
    ) is Str || one(b) is Missing || one(b) is List) && (meaning::finer(a_text->0) ==> !(
    tb is Unknown))
}

/// Whether the engine says how the value and one of the others compare.
pub(super) open spec fn outright(of: Val, values: Seq<Val>) -> bool {
    exists|i: int|
        0 <= i < values.len() && meaning::asks_outright(
            of.ty,
            text_of(of),
            (#[trigger] values[i]).ty,
            text_of(values[i]),
        )
}

/// What `meaning` says of an `==` of the value with each of the others, as of a
/// `==` and of an `IN`.
pub(super) open spec fn equal_truth(
    q: Asked,
    of: Val,
    values: Seq<Val>,
    v: Value,
    vs: Seq<Value>,
) -> Truth {
    if outright(of, values) {
        meaning::as_truth(meaning::boxed(q, "=="@, seq![v] + vs))
    } else {
        any(Seq::new(values.len(), each_compared(q, of, values, v, vs)))
    }
}

/// What `meaning` says of the value and the one of the others at a place.
pub(super) open spec fn each_compared(
    q: Asked,
    of: Val,
    values: Seq<Val>,
    v: Value,
    vs: Seq<Value>,
) -> spec_fn(int) -> Truth {
    |i: int|
        meaning::compared(
            q,
            Compare::Eq,
            v,
            of.ty,
            text_of(of),
            vs[i],
            values[i].ty,
            text_of(values[i]),
            "esql:mapping"@,
        )
}

pub(super) open spec fn equal_premise(
    q: Asked,
    of: Val,
    values: Seq<Val>,
    v: Value,
    vs: Seq<Value>,
) -> bool {
    &&& forall|i: int|
        0 <= i < values.len() ==> agrees_pair(
            of.ty,
            text_of(of),
            v,
            (#[trigger] values[i]).ty,
            text_of(values[i]),
            vs[i],
        )
    // The engine answers its `==` with a boolean or a null.
    &&& outright(of, values) ==> one(meaning::boxed(q, "=="@, seq![v] + vs)) is Bool || one(
        meaning::boxed(q, "=="@, seq![v] + vs),
    ) is Missing
}

/// What one of the others is tested as, beside a value of the type `ty`.
pub(super) open spec fn tested_as(ty: Ty, of: Val, v: Value) -> Seq<Value> {
    match text_of(of) {
        Some(s) => if ty is Unknown {
            readings_of(s)
        } else {
            seq![meaning::converted(ty, v)]
        },
        None => seq![v],
    }
}

/// What the first `n` of the others are tested as.
pub(super) open spec fn all_tested_as(ty: Ty, values: Seq<Val>, vs: Seq<Value>, n: nat) -> Seq<
    Value,
>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        all_tested_as(ty, values, vs, (n - 1) as nat) + tested_as(ty, values[n - 1], vs[n - 1])
    }
}

/// The texts among the others that `equal` reads, as they are read.
pub(super) open spec fn texts_read(ty: Ty, values: Seq<Val>, vs: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < values.len() ==> (text_of(#[trigger] values[i]) matches Some(s) ==> vs[i]
            == Value::Str(s) && read_as_meant(s) && (ty is Time ==> meaning::dated(s) is Some) && (
        ty is Ip ==> meaning::addressed(s) is Some))
}

/// `==` of two values of a module is that of `meaning`.
pub(super) proof fn lemma_meet(q: Asked, w: World, a: Value, b: Value)
    requires
        asked(q, w),
        plain_address(a),
        plain_address(b),
    ensures
        compare(
            w.env,
            w.module.tokenizers,
            plain(means::Op::Eq, Case::Exact),
            unlisted(a),
            unlisted(b),
        ) == meaning::meet(q, Compare::Eq, a, b),
{
    lemma_one_twice(a);
    lemma_one_twice(b);
    let x = one(a);
    let y = one(b);
    match (x, y) {
        (Value::Ip(p, n), Value::Ip(r, m)) => {
            assert((meaning::mapped(p, n) == meaning::mapped(r, m)) == (p == r && n == m));
        },
        _ => {},
    }
}

/// One more test, of an address in the form that no value is held in, changes no answer.
pub(super) proof fn lemma_mapped_dropped(w: World, v: Value, xs: Seq<Value>, a: Value)
    requires
        plain_address(v),
        mapped_address(a),
        xs.len() > 0,
    ensures
        compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, xs.push(a)) == compared_any(
            w.env,
            w.module.tokenizers,
            means::Op::Eq,
            v,
            xs,
        ),
{
    let f = compared_to(w.env, w.module.tokenizers, means::Op::Eq, v);
    let before = xs.map_values(f);
    assert(xs.push(a).map_values(f) =~= before.push(f(a)));
    lemma_eq_scalar(w, v, a);
    lemma_one_twice(v);
    assert(before[0] == f(xs[0]));
    assert(before.contains(before[0]));
    assert forall|t: Truth| #[trigger]
        before.push(f(a)).contains(t) <==> before.contains(t) || t == f(a) by {
        if before.contains(t) {
            let i = choose|i: int| 0 <= i < before.len() && before[i] == t;
            assert(before.push(f(a))[i] == t);
        }
        assert(before.push(f(a))[before.len() as int] == f(a));
    }
}

/// `==` with a single value is the equality of what each is.
proof fn lemma_eq_scalar(w: World, v: Value, r: Value)
    requires
        !(r is List) && !(r is Missing),
    ensures
        compare(
            w.env,
            w.module.tokenizers,
            plain(means::Op::Eq, Case::Exact),
            unlisted(v),
            unlisted(r),
        ) == if one(v) is Missing || one(v) is List {
            Truth::Unknown
        } else if key(one(v)) == key(r) {
            Truth::True
        } else {
            Truth::False
        },
{
    lemma_one_twice(v);
}

/// The readings of a text hold the one that `meaning` takes beside a value.
pub(super) proof fn lemma_readings(q: Asked, w: World, v: Value, s: Text)
    requires
        asked(q, w),
        plain_address(v),
        read_as_meant(s),
        one(v) is Bool ==> fold(Case::Ascii, s) == "true"@ || fold(Case::Ascii, s) == "false"@,
        one(v) is Time ==> !meaning::finer(s),
    ensures
        compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, readings_of(s)) == meaning::meet(
            q,
            Compare::Eq,
            v,
            meaning::beside_unknown(v, s),
        ),
{
    hide(compare);
    hide(key);
    hide(meaning::meet);
    hide(meaning::beside_unknown);
    hide(readings_of);
    let cmp = compared_to(w.env, w.module.tokenizers, means::Op::Eq, v);
    let readings = readings_of(s);
    let said = readings.map_values(cmp);
    let y = meaning::beside_unknown(v, s);
    let x = one(v);
    lemma_beside(v, s);
    lemma_meet(q, w, v, y);
    lemma_reading_kinds(s);
    assert forall|i: int| 0 <= i < said.len() implies #[trigger] said[i] == if x is Missing
        || x is List {
        Truth::Unknown
    } else if key(x) == key(readings[i]) {
        Truth::True
    } else {
        Truth::False
    } by {
        assert(!(readings[i] is List) && !(readings[i] is Missing));
        lemma_eq_scalar(w, v, readings[i]);
    }
    lemma_eq_scalar(w, v, y);
    if x is Missing || x is List {
        assert(said[0] == Truth::Unknown);
        assert(said.contains(Truth::Unknown));
        assert(!said.contains(Truth::True));
    } else {
        assert(!said.contains(Truth::Unknown));
        if key(x) == key(y) {
            if !(y is Str) {
                lemma_reading_there(s, v);
            }
            assert(readings.contains(y));
            let i = choose|i: int| 0 <= i < readings.len() && readings[i] == y;
            assert(said[i] == Truth::True);
        } else {
            assert forall|i: int| 0 <= i < said.len() implies said[i] != Truth::True by {
                if key(x) == key(readings[i]) {
                    lemma_reading_taken(s, v, i);
                }
            }
        }
    }
}

/// The readings of a text are single values, the text first.
proof fn lemma_reading_kinds(s: Text)
    ensures
        readings_of(s).len() > 0,
        readings_of(s)[0] == Value::Str(s),
        forall|i: int|
            0 <= i < readings_of(s).len() ==> !((#[trigger] readings_of(s)[i]) is List) && !(
            readings_of(s)[i] is Missing),
{
}

/// What `meaning` takes a text to be beside a value is a single value, with a
/// plain address where it is one.
pub(super) proof fn lemma_beside(v: Value, s: Text)
    requires
        read_as_meant(s),
    ensures
        !(meaning::beside_unknown(v, s) is List),
        !(meaning::beside_unknown(v, s) is Missing),
        plain_address(meaning::beside_unknown(v, s)),
        meaning::beside_unknown(v, s) is Str ==> meaning::beside_unknown(v, s) == Value::Str(s),
        one(v) is Str || one(v) is Missing || one(v) is List ==> meaning::beside_unknown(v, s)
            == Value::Str(s),
{
}

/// What `meaning` takes a text to be is one of its readings.
proof fn lemma_reading_there(s: Text, v: Value)
    requires
        !(meaning::beside_unknown(v, s) is Str),
        read_as_meant(s),
        one(v) is Bool ==> fold(Case::Ascii, s) == "true"@ || fold(Case::Ascii, s) == "false"@,
        one(v) is Time ==> !meaning::finer(s),
    ensures
        readings_of(s).contains(meaning::beside_unknown(v, s)),
{
    reveal_strlit("true");
    reveal_strlit("false");
    assert(fold(Case::Ascii, "false"@) =~= "false"@) by {
        assert(fold(Case::Ascii, "false"@).len() == 5);
    }
    let y = meaning::beside_unknown(v, s);
    let readings = readings_of(s);
    let time = match meaning::dated(s) {
        Some(at) => seq![Value::Time(at)],
        None => Seq::<Value>::empty(),
    };
    let ip = match meaning::addressed(s) {
        Some(address) => seq![address],
        None => Seq::<Value>::empty(),
    };
    if y is Time {
        assert(readings[1] == y);
    } else if y is Ip {
        assert(readings[1 + time.len() as int] == y);
    } else {
        assert(y is Bool);
        assert(readings[1 + time.len() + ip.len() as int] == y);
    }
}

/// A single value with the key of a text, a time, an address or a boolean is
/// that value.
proof fn lemma_same_key(x: Value, r: Value)
    requires
        r is Str || r is Time || r is Ip || r is Bool,
        !(x is List),
        key(x) == key(r),
    ensures
        x == r,
{
}

/// Lower-casing `false` leaves it as it is.
#[verifier::spinoff_prover]
proof fn lemma_fold_false()
    ensures
        fold(Case::Ascii, "false"@) =~= "false"@,
{
    reveal_strlit("false");
    assert(fold(Case::Ascii, "false"@).len() == 5);
}

/// A reading of a text is a text, a time, an address or a boolean.
#[verifier::spinoff_prover]
proof fn lemma_reading_kind(s: Text, i: int)
    requires
        0 <= i < readings_of(s).len(),
    ensures
        readings_of(s)[i] is Str || readings_of(s)[i] is Time || readings_of(s)[i] is Ip
            || readings_of(s)[i] is Bool,
{
    let r = readings_of(s)[i];
    let time = match meaning::dated(s) {
        Some(at) => seq![Value::Time(at)],
        None => Seq::<Value>::empty(),
    };
    let ip = match meaning::addressed(s) {
        Some(address) => seq![address],
        None => Seq::<Value>::empty(),
    };
    if i == 0 {
        assert(r == Value::Str(s));
    } else if i < 1 + time.len() {
        assert(r == time[0]);
    } else if i < 1 + time.len() + ip.len() {
        assert(r == ip[0]);
    } else {
        assert(r == Value::Bool(fold(Case::Ascii, s) == "true"@));
    }
}

/// A reading that a value equals is the one `meaning` takes.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_reading_taken(s: Text, v: Value, i: int)
    requires
        read_as_meant(s),
        one(v) is Bool ==> fold(Case::Ascii, s) == "true"@ || fold(Case::Ascii, s) == "false"@,
        one(v) is Time ==> !meaning::finer(s),
        0 <= i < readings_of(s).len(),
        key(one(v)) == key(readings_of(s)[i]),
        !(one(v) is List),
    ensures
        meaning::beside_unknown(v, s) == one(v),
{
    hide(key);
    lemma_fold_false();
    lemma_reading_kind(s, i);
    lemma_same_key(one(v), readings_of(s)[i]);
}

/// What one of the others is tested as says what `meaning` says of the two.
#[verifier::spinoff_prover]
proof fn lemma_pair(
    q: Asked,
    w: World,
    ta: Ty,
    a_text: Option<Text>,
    v: Value,
    ty: Ty,
    of: Val,
    b: Value,
)
    requires
        asked(q, w),
        agrees_pair(ta, a_text, v, of.ty, text_of(of), b),
        !meaning::asks_outright(ta, a_text, of.ty, text_of(of)),
        a_text is None ==> ty == ta,
        a_text is Some ==> ty is Text || ty is Unknown || ty is Null,
    ensures
        compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, tested_as(ty, of, b))
            == meaning::compared(
            q,
            Compare::Eq,
            v,
            ta,
            a_text,
            b,
            of.ty,
            text_of(of),
            "esql:mapping"@,
        ),
{
    let b_text = text_of(of);
    assert(b_text is Some ==> of.ty is Text);
    if b_text is Some && ty is Unknown {
        lemma_pair_read(q, w, ta, a_text, v, ty, of, b);
    } else {
        lemma_pair_one(q, w, ta, a_text, v, ty, of, b);
    }
}

/// The same of a text beside a value of a type that only the mapping says.
#[verifier::spinoff_prover]
proof fn lemma_pair_read(
    q: Asked,
    w: World,
    ta: Ty,
    a_text: Option<Text>,
    v: Value,
    ty: Ty,
    of: Val,
    b: Value,
)
    requires
        asked(q, w),
        agrees_pair(ta, a_text, v, of.ty, text_of(of), b),
        !meaning::asks_outright(ta, a_text, of.ty, text_of(of)),
        a_text is None ==> ty == ta,
        text_of(of) is Some,
        of.ty is Text,
        ty is Unknown,
    ensures
        compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, tested_as(ty, of, b))
            == meaning::compared(
            q,
            Compare::Eq,
            v,
            ta,
            a_text,
            b,
            of.ty,
            text_of(of),
            "esql:mapping"@,
        ),
{
    hide(compare);
    hide(meaning::meet);
    hide(meaning::beside_unknown);
    hide(meaning::converted);
    hide(readings_of);
    let s = text_of(of)->0;
    assert(tested_as(ty, of, b) == readings_of(s));
    lemma_beside(v, s);
    lemma_readings(q, w, v, s);
    reveal(meaning::compared);
}

/// The same of a value that is tested as one.
#[verifier::spinoff_prover]
proof fn lemma_pair_one(
    q: Asked,
    w: World,
    ta: Ty,
    a_text: Option<Text>,
    v: Value,
    ty: Ty,
    of: Val,
    b: Value,
)
    requires
        asked(q, w),
        agrees_pair(ta, a_text, v, of.ty, text_of(of), b),
        a_text is None ==> ty == ta,
        a_text is Some ==> ty is Text || ty is Unknown || ty is Null,
        text_of(of) is Some ==> of.ty is Text && !(ty is Unknown),
        !meaning::asks_outright(ta, a_text, of.ty, text_of(of)),
    ensures
        compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, tested_as(ty, of, b))
            == meaning::compared(
            q,
            Compare::Eq,
            v,
            ta,
            a_text,
            b,
            of.ty,
            text_of(of),
            "esql:mapping"@,
        ),
{
    hide(compare);
    hide(meaning::meet);
    hide(readings_of);
    reveal(meaning::compared);
    let cmp = compared_to(w.env, w.module.tokenizers, means::Op::Eq, v);
    let tested = tested_as(ty, of, b);
    let b_text = text_of(of);
    let x = tested[0];
    assert(tested =~= seq![x]);
    assert(tested.map_values(cmp) =~= seq![cmp(x)]);
    lemma_any_one(cmp(x));
    if b_text is Some {
        assert(b == Value::Str(b_text->0));
        assert(plain_address(x));
    }
    lemma_meet(q, w, v, x);
    if a_text is Some && b_text is None {
        lemma_beside(b, a_text->0);
        lemma_meet(q, w, meaning::converted(of.ty, v), b);
        lemma_meet(q, w, meaning::beside_unknown(b, a_text->0), b);
    }
}

/// The tests of all the others say what `meaning` says of the value with each.
pub(super) proof fn lemma_all_pairs(
    q: Asked,
    w: World,
    first: Val,
    v: Value,
    ty: Ty,
    values: Seq<Val>,
    vs: Seq<Value>,
    n: nat,
)
    requires
        asked(q, w),
        n <= values.len(),
        vs.len() == values.len(),
        forall|i: int|
            0 <= i < values.len() ==> agrees_pair(
                first.ty,
                text_of(first),
                v,
                (#[trigger] values[i]).ty,
                text_of(values[i]),
                vs[i],
            ),
        !outright(first, values),
        text_of(first) is None ==> ty == first.ty,
        text_of(first) is Some ==> ty is Text || ty is Unknown || ty is Null,
    ensures
        compared_any(w.env, w.module.tokenizers, means::Op::Eq, v, all_tested_as(ty, values, vs, n))
            == any(Seq::new(n, each_compared(q, first, values, v, vs))),
    decreases n,
{
    let cmp = compared_to(w.env, w.module.tokenizers, means::Op::Eq, v);
    let each = each_compared(q, first, values, v, vs);
    if n == 0 {
        assert(all_tested_as(ty, values, vs, n).map_values(cmp) =~= Seq::new(n, each));
    } else {
        let m = (n - 1) as nat;
        lemma_all_pairs(q, w, first, v, ty, values, vs, m);
        let before = all_tested_as(ty, values, vs, m);
        let last = tested_as(ty, values[m as int], vs[m as int]);
        lemma_pair(q, w, first.ty, text_of(first), v, ty, values[m as int], vs[m as int]);
        assert((before + last).map_values(cmp) =~= before.map_values(cmp) + last.map_values(cmp));
        lemma_any_add(before.map_values(cmp), Seq::new(m, each), last.map_values(cmp));
        assert(Seq::new(n, each) =~= Seq::new(m, each).push(each(m as int)));
    }
}

/// The lowering asks the engine how the value and the others compare exactly
/// where `meaning` does, but for what `agrees_pair` leaves out.
pub(super) proof fn lemma_outright(of: Val, values: Seq<Val>, v: Value, vs: Seq<Value>)
    requires
        forall|i: int|
            0 <= i < values.len() ==> agrees_pair(
                of.ty,
                text_of(of),
                v,
                (#[trigger] values[i]).ty,
                text_of(values[i]),
                vs[i],
            ),
    ensures
        outright(of, values) == (values.len() > 0 && (of.ty is Vector || exists|i: int|
            0 <= i < values.len() && (#[trigger] values[i]).ty is Vector) || of.ty is Unknown
            && exists|i: int| 0 <= i < values.len() && is_finer(#[trigger] values[i])),
{
    assert forall|i: int| 0 <= i < values.len() implies meaning::asks_outright(
        of.ty,
        text_of(of),
        (#[trigger] values[i]).ty,
        text_of(values[i]),
    ) == (of.ty is Vector || values[i].ty is Vector || of.ty is Unknown && is_finer(values[i])) by {
        assert(agrees_pair(of.ty, text_of(of), v, values[i].ty, text_of(values[i]), vs[i]));
        assert(of.ty is Unknown ==> text_of(of) is None);
        assert(values[i].ty is Unknown ==> text_of(values[i]) is None);
    }
    if values.len() > 0 && of.ty is Vector {
        assert(meaning::asks_outright(of.ty, text_of(of), values[0].ty, text_of(values[0])));
    }
}

/// The box of a call that its arguments decide asks the engine of them.
pub(super) proof fn lemma_box_asks(of: Boxed, x: means::Term, args: Seq<Term>)
    requires
        x matches means::Term::Opaque(call) && box_says(of, call),
        of.args@ == args.map_values(|x: Term| Argument::Of(x)),
        of.reads == Some(Depends::Args),
        of.same_answer == Some(Repeats::Always),
        of.on_failure == Some(OnFailure::Missing),
    ensures
        asks(x, of.name@, args),
{
    let call = x->Opaque_0;
    assert forall|i: int| 0 <= i < args.len() && plainly((#[trigger] args[i]).formal()) implies (
    call.args[i] matches means::Argument::Term(None, t) && says_term(args[i].formal(), t)) by {
        assert(argument_says(of.args@[i], call.args[i]));
    }
}

/// What the engine answers of an order, as a truth value.
pub(super) open spec fn ordered_box(e: Env, op: Compare, a: Value, b: Value) -> Truth {
    meaning::as_truth(answer(e, meaning::sign_of(op), seq![a, b]))
}

/// The truth of the box of two values is the engine's answer of them.
pub(super) proof fn lemma_ordered_boxed(
    w: World,
    r: Predicate,
    of: Boxed,
    term: Term,
    args: Seq<Term>,
    at: Scope,
    name: Text,
    a: Value,
    b: Value,
)
    requires
        admits(w.module, w.env),
        args.len() == 2,
        plainly(args[0].formal()),
        plainly(args[1].formal()),
        stays_worth(w, args[0], at, a),
        stays_worth(w, args[1], at, b),
        of.name@ == name,
        of.args@ == args.map_values(|x: Term| Argument::Of(x)),
        of.reads == Some(Depends::Args),
        of.same_answer == Some(Repeats::Always),
        of.on_failure == Some(OnFailure::Missing),
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Truth(x) && says_term(
                term.formal(),
                x,
            )),
    ensures
        stays_truth(w, r, at, meaning::as_truth(answer(w.env, name, seq![a, b]))),
{
    let v = answer(w.env, name, seq![a, b]);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, term, here, v) by {
        assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(
            w,
            x,
            here,
            v,
        ) by {
            lemma_box_asks(of, x, args);
            assert(stays_worth(w, args[0], at, a));
            assert(worth(w, args[0], here, a));
            assert(worth(w, args[1], here, b));
            lemma_asks_worth(w, x, name, args, here, seq![a, b]);
        }
    }
    lemma_stays_truth_of(w, r, term, at, v);
}

/// A test of the box that `==` asks the engine for.
pub(super) proof fn lemma_equal_boxed(
    q: Asked,
    w: World,
    r: Predicate,
    same: Term,
    yes: Term,
    args: Seq<Term>,
    of: Val,
    values: Seq<Val>,
    at: Scope,
    v: Value,
    vs: Seq<Value>,
)
    requires
        asked(q, w),
        held(w, at, of, v),
        held_each(w, at, values, vs),
        equal_premise(q, of, values, v, vs),
        outright(of, values),
        compares(r.formal(), same.formal(), Op::Eq(None), each(seq![yes]), Word::Unknown.formal()),
        forall|x: means::Term| #[trigger] says_term(same.formal(), x) ==> asks(x, "=="@, args),
        args.len() == values.len() + 1,
        args[0].formal() == of.term.formal(),
        forall|i: int|
            0 <= i < values.len() ==> #[trigger] args[i + 1].formal() == values[i].term.formal(),
        forall|x: means::Term| #[trigger]
            says_term(yes.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Bool(true).says(),
                v,
            )),
    ensures
        stays_truth(w, r, at, equal_truth(q, of, values, v, vs)),
{
    let asked_for = seq![v] + vs;
    let b = meaning::boxed(q, "=="@, asked_for);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, same, here, b) by {
        assert forall|x: means::Term| #[trigger] says_term(same.formal(), x) implies gives(
            w,
            x,
            here,
            b,
        ) by {
            assert forall|i: int| 0 <= i < args.len() implies plainly((#[trigger] args[i]).formal())
                && worth(w, args[i], here, asked_for[i]) by {
                let from = if i == 0 {
                    of
                } else {
                    values[i - 1]
                };
                assert(args[i].formal() == from.term.formal()) by {
                    if i > 0 {
                        assert(args[(i - 1) + 1].formal() == values[i - 1].term.formal());
                    }
                }
                assert(held(w, at, from, asked_for[i]));
                lemma_same_worth(w, from.term, args[i], at, asked_for[i]);
            }
            lemma_asks_worth(w, x, "=="@, args, here, asked_for);
        }
    }
    let truth = Value::Bool(true);
    lemma_read_constant(w, Constant::Bool(true), yes, at);
    lemma_one_twice(b);
    lemma_one_twice(truth);
    assert(one(truth) == truth);
    lemma_tests_say(
        w,
        r,
        r,
        same,
        Op::Eq(None),
        means::Op::Eq,
        seq![yes],
        false,
        at,
        b,
        seq![truth],
    );
    let cmp = compared_to(w.env, w.module.tokenizers, means::Op::Eq, b);
    assert(seq![truth].map_values(cmp) =~= seq![cmp(truth)]);
    lemma_any_one(cmp(truth));
}

// What `equal` puts in its test ---------------------------------------------------
/// The readings of one of the others, put after the ones before.
pub(super) proof fn lemma_held_read(
    w: World,
    at: Scope,
    other: Val,
    vs: Seq<Value>,
    i: int,
    ty: Ty,
    read: Seq<Term>,
    before: Seq<Val>,
    after: Seq<Val>,
    xs: Seq<Value>,
)
    requires
        held(w, at, other, vs[i]),
        ty is Unknown,
        text_of(other) matches Some(s) && vs[i] == Value::Str(s) && read_as_meant(s),
        held_each(w, at, before, xs),
        forall|w: World, at: Scope, s: Text|
            #![trigger stays_worth(w, other.term, at, Value::Str(s))]
            text_of(other) == Some(s) && stays_worth(w, other.term, at, Value::Str(s)) && plainly(
                other.term.formal(),
            ) && read_as_meant(s) ==> read.len() == readings_of(s).len() && forall|k: int|
                0 <= k < read.len() ==> plainly((#[trigger] read[k]).formal()) && stays_worth(
                    w,
                    read[k],
                    at,
                    readings_of(s)[k],
                ),
        after.len() == before.len() + read.len(),
        forall|j: int| 0 <= j < before.len() ==> #[trigger] after[j] == before[j],
        forall|k: int|
            0 <= k < read.len() ==> (#[trigger] after[before.len() + k]).term.formal()
                == read[k].formal() && after[before.len() + k].one,
    ensures
        held_each(w, at, after, xs + tested_as(ty, other, vs[i])),
{
    let s = text_of(other)->0;
    assert(stays_worth(w, other.term, at, Value::Str(s)));
    lemma_reading_kinds(s);
    let all = xs + tested_as(ty, other, vs[i]);
    assert(tested_as(ty, other, vs[i]) == readings_of(s));
    assert forall|j: int| 0 <= j < after.len() implies held(w, at, #[trigger] after[j], all[j]) by {
        if j < before.len() {
            assert(held(w, at, before[j], xs[j]));
        } else {
            let k = j - before.len();
            assert(after[before.len() + k].term.formal() == read[k].formal());
            lemma_same_worth(w, read[k], after[j].term, at, readings_of(s)[k]);
            assert(all[j] == readings_of(s)[k]);
        }
    }
}

/// One of the others, converted, put after the ones before.
pub(super) proof fn lemma_held_one(
    w: World,
    at: Scope,
    other: Val,
    vs: Seq<Value>,
    i: int,
    ty: Ty,
    made: Val,
    before: Seq<Val>,
    after: Seq<Val>,
    xs: Seq<Value>,
)
    requires
        held(w, at, other, vs[i]),
        !(ty is Unknown && text_of(other) is Some),
        text_of(other) matches Some(s) ==> vs[i] == Value::Str(s) && read_as_meant(s) && (ty is Time
            ==> meaning::dated(s) is Some) && (ty is Ip ==> meaning::addressed(s) is Some),
        gives_converted(other, ty, made),
        held_each(w, at, before, xs),
        after == before.push(made),
    ensures
        held_each(w, at, after, xs + tested_as(ty, other, vs[i])),
{
    let x = if text_of(other) is Some {
        meaning::converted(ty, vs[i])
    } else {
        vs[i]
    };
    assert(tested_as(ty, other, vs[i]) =~= seq![x]);
    assert(held(w, at, made, x)) by {
        assert(stays_worth(w, other.term, at, vs[i]));
        if text_of(other) is Some {
            assert(stays_worth(w, made.term, at, meaning::converted(ty, vs[i])));
            assert(!(x is List));
        } else {
            assert(made.term.formal() == other.term.formal());
            lemma_same_worth(w, other.term, made.term, at, vs[i]);
        }
    }
    let all = xs + seq![x];
    assert forall|j: int| 0 <= j < after.len() implies held(w, at, #[trigger] after[j], all[j]) by {
        if j < before.len() {
            assert(held(w, at, before[j], xs[j]));
        }
    }
}

/// The texts among the others are read as `equal` reads them.
pub(super) proof fn lemma_read_beside(of: Val, values: Seq<Val>, v: Value, vs: Seq<Value>, ty: Ty)
    requires
        forall|i: int|
            0 <= i < values.len() ==> agrees_pair(
                of.ty,
                text_of(of),
                v,
                (#[trigger] values[i]).ty,
                text_of(values[i]),
                vs[i],
            ),
        ty == if text_of(of) is Some && values.len() > 0 {
            values[0].ty
        } else {
            of.ty
        },
    ensures
        texts_read(ty, values, vs),
        text_of(of) is None ==> ty == of.ty,
        text_of(of) is Some ==> ty is Text || ty is Unknown || ty is Null,
{
    if text_of(of) is Some && values.len() > 0 {
        assert(agrees_pair(of.ty, text_of(of), v, values[0].ty, text_of(values[0]), vs[0]));
        assert(text_of(values[0]) is Some ==> values[0].ty is Text);
    }
    assert forall|i: int| 0 <= i < values.len() implies (text_of(#[trigger] values[i]) matches Some(
        s,
    ) ==> vs[i] == Value::Str(s) && read_as_meant(s) && (ty is Time ==> meaning::dated(s) is Some)
        && (ty is Ip ==> meaning::addressed(s) is Some)) by {
        assert(agrees_pair(of.ty, text_of(of), v, values[i].ty, text_of(values[i]), vs[i]));
    }
}

/// A value that is written the same is held the same.
pub(super) proof fn lemma_same_held(w: World, at: Scope, of: Val, r: Val, v: Value)
    requires
        held(w, at, of, v),
        r.term.formal() == of.term.formal(),
        r.one == of.one,
    ensures
        held(w, at, r, v),
{
    lemma_same_worth(w, of.term, r.term, at, v);
}

// What a test says ----------------------------------------------------------------
/// A value that no comparison is decided with: none, or a list of nothing.
spec fn undecided_with(v: Value) -> bool {
    one(v) is Missing || one(v) == Value::List(Seq::empty())
}

/// Two tests of one operator and case compare values that are worth the same
/// alike.
proof fn lemma_compare_same(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    other: means::Test,
    a: Value,
    b: Value,
    c: Value,
    d: Value,
)
    requires
        p.op == other.op,
        p.case == other.case,
        p.convert == other.convert,
        one(a) == one(c) || (undecided_with(a) && undecided_with(c)),
        one(b) == one(d) || (undecided_with(b) && undecided_with(d)),
    ensures
        compare(e, own, p, a, b) == compare(e, own, other, c, d),
{
}

/// What a usual test of these says of a value and the values it is read against.
proof fn lemma_test_says(w: World, p: means::Test, single: bool, v: Value, vs: Seq<Value>)
    requires
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
        p.op is Eq || p.op is Lt || p.op is Le || p.op is Gt || p.op is Ge || p.op is Cidr,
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
    hide(compare);
    reveal(opentide_semantics::test::test);
    let e = w.env;
    let own = w.module.tokenizers;
    let how = if single {
        Elements::Single
    } else {
        Elements::Any
    };
    let against = compared_with(vs, how);
    if !single {
        lemma_compared_ones(vs, how);
    }
    assert(against.len() == vs.len());
    let tested = opentide_semantics::test::tested_as(v, how);
    let ours = vs.map_values(compared_to(e, own, p.op, v));
    assert forall|i: int| 0 <= i < vs.len() implies compare(
        e,
        own,
        p,
        tested,
        #[trigger] against[i],
    ) == ours[i] by {
        lemma_one_twice(v);
        lemma_one_twice(vs[i]);
        lemma_empty_list(v);
        lemma_empty_list(vs[i]);
        lemma_compare_same(
            e,
            own,
            p,
            plain(p.op, Case::Exact),
            tested,
            against[i],
            unlisted(v),
            unlisted(vs[i]),
        );
    }
    assert forall|f: spec_fn(Value) -> Truth|
        (forall|i: int|
            0 <= i < against.len() ==> f(#[trigger] against[i])
                == ours[i]) implies #[trigger] against.map_values(f) == ours by {
        assert(against.map_values(f) =~= ours);
    }
    if tested is Missing && exists|i: int|
        0 <= i < against.len() && (#[trigger] against[i]) is Missing {
        let i = choose|i: int| 0 <= i < against.len() && (#[trigger] against[i]) is Missing;
        assert forall|j: int| 0 <= j < ours.len() implies #[trigger] ours[j] == Truth::Unknown by {
            assert(compare(e, own, p, tested, against[j]) == ours[j]);
            lemma_missing_compared(e, own, p, against[j]);
        }
        assert(ours[i] == Truth::Unknown);
        assert(ours.contains(Truth::Unknown));
        assert(!ours.contains(Truth::True));
    }
}

/// Nothing is decided with no value.
proof fn lemma_missing_compared(e: Env, own: Map<Text, Text>, p: means::Test, b: Value)
    ensures
        compare(e, own, p, Value::Missing, b) == Truth::Unknown,
{
    assert(one(Value::Missing) == Value::Missing);
}

/// A list of one value that is no list of nothing.
proof fn lemma_empty_list(v: Value)
    ensures
        one(v) matches Value::List(items) ==> (items.len() == 0 ==> one(v) == Value::List(
            Seq::empty(),
        )),
{
    if let Value::List(items) = one(v) {
        if items.len() == 0 {
            assert(items =~= Seq::<Value>::empty());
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
        assert forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) implies crate::told::exact::comes_to(w, p, here, only(t)) by {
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

/// What a test says of the values that its terms are worth, at one place.
pub(super) proof fn lemma_tests_say_here(
    w: World,
    r: Predicate,
    first: Predicate,
    of: Term,
    op: Op,
    m: means::Op,
    values: Seq<Term>,
    single: bool,
    here: Scope,
    v: Value,
    vs: Seq<Value>,
)
    requires
        tests_these(r, first, of, op, values, single),
        usual_op(op, m),
        worth(w, of, here, v),
        vs.len() == values.len(),
        forall|i: int| 0 <= i < values.len() ==> worth(w, #[trigger] values[i], here, vs[i]),
        !single ==> !(one(v) is List) && forall|i: int|
            0 <= i < vs.len() ==> !(one(#[trigger] vs[i]) is List),
    ensures
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> crate::told::exact::comes_to(
                w,
                p,
                here,
                only(compared_any(w.env, w.module.tokenizers, m, v, vs)),
            ),
{
    reveal_strlit("elements");
    reveal_strlit("match");
    reveal_strlit("negated");
    reveal_strlit("both_missing");
    reveal_strlit("as");
    let t = compared_any(w.env, w.module.tokenizers, m, v, vs);
    let listed = each(values);
    let missing = Word::Unknown.formal();
    assert forall|p: means::Predicate| #[trigger]
        says(r.formal(), p) implies crate::told::exact::comes_to(w, p, here, only(t)) by {
        lemma_plain_options(first.formal(), of.formal(), op, listed, missing);
        if single {
            lemma_test(first.formal(), r.formal(), of.formal(), op, listed, missing, p);
            Elements::Single.lemma_reads();
        } else {
            lemma_usual(r.formal(), of.formal(), op, listed, missing, p);
        }
        Word::Unknown.lemma_reads();
        let test = p->Test_0;
        assert(says_term(of.formal(), test.test));
        assert(test.values.len() == values.len());
        assert forall|i: int| 0 <= i < vs.len() implies crate::told::gives(
            w,
            #[trigger] test.values[i],
            here,
            vs[i],
        ) by {
            assert(worth(w, values[i], here, vs[i]));
            assert(listed->List_0[i] == values[i].formal());
            assert(says_term(listed->List_0[i], test.values[i]));
        }
        crate::told::exact::lemma_test_comes(w, test, here, v, vs);
        lemma_test_says(w, test, single, v, vs);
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
        assert forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) implies crate::told::gives(w, x, here, v) by {
            assert(constant_says(Constant::Ip(text).says(), x->Const_0));
            lemma_plain_gives(w, x, here, v);
        }
    }
}

} // verus!
