//! Two values beside each other: what a sign says of them, by what their types ask.
//!
//! A number that is written or computed asks for numbers, a text that is written or made
//! for texts, and two fields are numbers where both read as one. Of a value like
//! `coalesce(a,"5")` only a row says which it is: where that would change the answer, the
//! place is told of (`Lowering::guess`), and nothing is claimed of it.
#[cfg(verus_keep_ghost)]
use super::{Meant, base_test, compare_holds, held_by, one_value, told_val};
use super::{Val, is};
#[cfg(verus_keep_ghost)]
use crate::called::{how_many, is_mapped, lemma_mapped_worth, over_each};
use crate::called::{mapped, size};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, each_says, lemma_plain_options, lemma_test, op_says, plainly, put_in,
    says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::spl::compared::lemma_has_seconds;
#[cfg(verus_keep_ghost)]
use crate::spl::compared::lemma_pred_is_test;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::plain as as_splunk_has;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::Ty;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{
    as_numbers, as_texts, compared, element_text, has_text, lists_equal, same_texts, signed, some,
    standing,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{as_number, as_text_of};
use crate::spl::plain::Sign;
use crate::spl::table::{Kind, whole};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_all_tells, lemma_any_tells, lemma_literal_tells, lemma_plain_gives, tells,
    true_when, worth,
};
use crate::words::{As, Elements, Truth};
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Quantor};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::lemma_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, stands_for, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, key, keys, listed, one, texts};
use vstd::prelude::*;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// What the types of two sides ask of their comparison.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Ask {
    /// Both as texts.
    Texts,
    /// Both as numbers.
    Numbers,
    /// As numbers where both read as one, else as texts.
    Either,
    /// Nothing: a number that is computed beside a text that is made.
    Never,
    /// Only a row says which.
    ByRow,
}

verus! {

// ---- What is known of one side
/// Whether a value has the shape that its type says: a text is a text, a number a number
/// or a time, and no value of a list is a list, nothing or a time.
pub(in crate::spl) open spec fn typed(a: Meant) -> bool {
    match a.v {
        Value::Missing => true,
        Value::List(items) => 0 < items.len() <= 0x7fff_ffff_ffff_ffff && forall|i: int|
            0 <= i < items.len() ==> of_a_list(#[trigger] items[i]),
        Value::Map(_) | Value::Bool(_) | Value::Duration(_) => false,
        v => match a.ty {
            Ty::Num => v is Int || v is Real || v is Time,
            // One value of a list of numbers is a text to Splunk.
            Ty::Str => v is Str || v is Int || v is Real || v is Ip,
            Ty::Field => true,
            Ty::Bool => false,
        },
    }
}

/// Whether this is one of the values that a list has.
pub(in crate::spl) open spec fn of_a_list(x: Value) -> bool {
    !(x is Missing) && !(x is List) && !(x is Map) && !(x is Time) && !(x is Bool) && !(
    x is Duration)
}

/// Whether a value may be a number that is written or computed.
pub(super) open spec fn may_be_number(of: Val) -> bool {
    of.types.num && !(of.kind is Str)
}

/// Whether a value may be a text that is written or made.
pub(super) open spec fn may_be_text(of: Val) -> bool {
    of.types.text && (of.kind is Str || of.kind is Text)
}

/// What two sides ask by what each may be.
pub(super) open spec fn asked_by(a: Val, b: Val) -> Ask {
    let (f, n, t) = (a.types.field, may_be_number(a), may_be_text(a));
    let (g, m, u) = (b.types.field, may_be_number(b), may_be_text(b));
    let numbers = n && (m || g) || f && m;
    let texts = t && (u || g) || f && u;
    let never = n && u || t && m;
    let either = f && g;
    if numbers {
        if texts || never || either {
            Ask::ByRow
        } else {
            Ask::Numbers
        }
    } else if texts {
        if never || either {
            Ask::ByRow
        } else {
            Ask::Texts
        }
    } else if never {
        if either {
            Ask::ByRow
        } else {
            Ask::Never
        }
    } else {
        Ask::Either
    }
}

/// What a value is to a test: a time is its seconds.
pub(super) open spec fn side(a: Meant) -> Value {
    as_splunk_has(a.v)
}

// ---- What a test says of two single values
/// How two values stand when they are compared so; none where that is undecided.
pub(super) open spec fn stand(ask: Ask, x: Value, y: Value) -> Option<
    opentide_semantics::value::Order,
> {
    let numbers = match (number(x), number(y)) {
        (Some(p), Some(q)) => Some(keys(key(p), key(q))),
        _ => None,
    };
    let as_written = match (as_text(x), as_text(y)) {
        (Some(p), Some(q)) => Some(texts(p, q)),
        _ => None,
    };
    match ask {
        Ask::Texts => as_written,
        Ask::Numbers => numbers,
        Ask::Either => if numbers is Some {
            numbers
        } else {
            as_written
        },
        _ => None,
    }
}

/// The conversion that asks for this.
pub(super) open spec fn converts(ask: Ask) -> As {
    match ask {
        Ask::Texts => As::Str,
        Ask::Numbers => As::Number,
        _ => As::Auto,
    }
}

/// A sign without its negation.
pub(super) open spec fn bare_sign(sign: Sign) -> Sign {
    match sign {
        Sign::Ne => Sign::Eq,
        of => of,
    }
}

/// The operator of a sign.
pub(super) open spec fn op_said(sign: Sign) -> means::Op {
    match sign {
        Sign::Eq | Sign::Ne => means::Op::Eq,
        Sign::Lt => means::Op::Lt,
        Sign::Le => means::Op::Le,
        Sign::Gt => means::Op::Gt,
        Sign::Ge => means::Op::Ge,
    }
}

/// Whether a test has these options, and its letter case exact.
pub(super) open spec fn opts(p: means::Test, sign: Sign, to: Option<As>, how: Elements) -> bool {
    &&& p.op == op_said(sign)
    &&& p.case == means::Choice::Set(Case::Exact)
    &&& p.matches == means::Choice::Set(Quantor::Any)
    &&& p.elements == means::Choice::Set(how)
    &&& p.negated == means::Choice::Set(sign is Ne)
    &&& p.missing == means::Choice::Set(Truth::False)
    &&& p.both_missing == means::Choice::Set(Truth::False)
    &&& p.convert == match to {
        Some(to) => Some(means::Choice::Set(to)),
        None => None,
    }
}

/// What a comparison says of how two values stand.
pub(super) open spec fn said(sign: Sign, of: Option<opentide_semantics::value::Order>) -> Said {
    match of {
        Some(o) => if signed(bare_sign(sign), o) {
            Said::True
        } else {
            Said::False
        },
        None => Said::Unknown,
    }
}

/// One value beside another, as texts.
#[verifier::spinoff_prover]
proof fn lemma_compare_texts(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    ask: Ask,
    how: Elements,
    x: Value,
    y: Value,
)
    requires
        opts(p, sign, Some(converts(ask)), how),
        ask is Texts,
        !(x is List) && !(x is Bool) && !(x is Map),
        !(y is List) && !(y is Bool) && !(y is Map),
    ensures
        compare(e, own, p, x, y) == said(sign, stand(ask, x, y)),
{
    assert(one(x) == x && one(y) == y);
    if let (Some(a), Some(b)) = (as_text(x), as_text(y)) {
        lemma_texts(a, b);
    }
}

/// The same as numbers.
#[verifier::spinoff_prover]
proof fn lemma_compare_numbers(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    ask: Ask,
    how: Elements,
    x: Value,
    y: Value,
)
    requires
        opts(p, sign, Some(converts(ask)), how),
        ask is Numbers,
        !(x is List) && !(x is Bool) && !(x is Map),
        !(y is List) && !(y is Bool) && !(y is Map),
    ensures
        compare(e, own, p, x, y) == said(sign, stand(ask, x, y)),
{
    assert(one(x) == x && one(y) == y);
    if let (Some(a), Some(b)) = (number(x), number(y)) {
        assert(a is Int || a is Real);
        assert(b is Int || b is Real);
        assert(one(a) == a && one(b) == b);
    }
}

/// The same as numbers where both read as one.
#[verifier::spinoff_prover]
proof fn lemma_compare_either(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    ask: Ask,
    how: Elements,
    x: Value,
    y: Value,
)
    requires
        opts(p, sign, Some(converts(ask)), how),
        ask is Either,
        !(x is List) && !(x is Bool) && !(x is Map),
        !(y is List) && !(y is Bool) && !(y is Map),
    ensures
        compare(e, own, p, x, y) == said(sign, stand(ask, x, y)),
{
    assert(one(x) == x && one(y) == y);
    if number(x) is Some && number(y) is Some {
        let (a, b) = (number(x)->0, number(y)->0);
        assert(a is Int || a is Real);
        assert(b is Int || b is Real);
        assert(one(a) == a && one(b) == b);
    } else if as_text(x) is Some && as_text(y) is Some {
        lemma_texts(as_text(x)->0, as_text(y)->0);
    }
}

/// One value beside another says what [`stand`] does.
#[verifier::spinoff_prover]
proof fn lemma_compare(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    ask: Ask,
    how: Elements,
    x: Value,
    y: Value,
)
    requires
        opts(p, sign, Some(converts(ask)), how),
        ask is Texts || ask is Numbers || ask is Either,
        !(x is List) && !(x is Bool) && !(x is Map),
        !(y is List) && !(y is Bool) && !(y is Map),
    ensures
        compare(e, own, p, x, y) == said(sign, stand(ask, x, y)),
{
    match ask {
        Ask::Texts => lemma_compare_texts(e, own, p, sign, ask, how, x, y),
        Ask::Numbers => lemma_compare_numbers(e, own, p, sign, ask, how, x, y),
        _ => lemma_compare_either(e, own, p, sign, ask, how, x, y),
    }
}

/// A test of single values, or of a list where the sides are asked to be single.
#[verifier::spinoff_prover]
proof fn lemma_single(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    ask: Ask,
    how: Elements,
    u: Value,
    b: Value,
)
    requires
        opts(p, sign, Some(converts(ask)), how),
        how is Single || how is Any && !(u is List) && !(b is List),
        ask is Texts || ask is Numbers || ask is Either,
        one(u) == u && one(b) == b,
        !(u is Bool) && !(u is Map),
        !(b is Bool) && !(b is Map),
    ensures
        (test(e, own, p, u, seq![b]) is True) == (!(u is List) && !(b is List) && (stand(
            ask,
            u,
            b,
        ) matches Some(o) && signed(sign, o))),
{
    hide(compare);
    hide(stand);
    reveal(test);
    let given = compared_with(seq![b], how);
    let y = if b is List && b->List_0.len() > 0 {
        Value::Missing
    } else {
        b
    };
    assert(given =~= seq![y]) by {
        if how is Any {
            let each = seq![b].map_values(|v: Value| stands_for(v));
            assert(each =~= seq![seq![b]]);
            each.lemma_flatten_singleton();
        }
    }
    let x = if u is List && u->List_0.len() > 0 {
        Value::Missing
    } else {
        u
    };
    let matching = |t: Value|
        {
            let each = given.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    let said = compare(e, own, p, x, y);
    assert(matching(x) == said) by {
        let each = given.map_values(|v: Value| compare(e, own, p, x, v));
        assert(each =~= seq![said]);
        assert(each.contains(each[0]));
    }
    if u is List || b is List {
        assert(said is Unknown) by {
            reveal(compare);
        }
    } else {
        lemma_compare(e, own, p, sign, ask, how, u, b);
        assert(stand(ask, u, b) is Some ==> !(u is Missing)) by {
            reveal(stand);
        }
    }
}

/// `any` of comparisons that are each decided.
proof fn lemma_any_decided(of: Seq<Said>)
    requires
        of.len() > 0,
        forall|i: int| 0 <= i < of.len() ==> !((#[trigger] of[i]) is Unknown),
    ensures
        any(of) == if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True {
            Said::True
        } else {
            Said::False
        },
{
    assert forall|i: int| 0 <= i < of.len() implies of.contains(#[trigger] of[i]) by {}
}

/// Whether one of some values is this text.
#[verifier::spinoff_prover]
proof fn lemma_has(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    items: Seq<Value>,
    y: Value,
    of: Seq<Said>,
)
    requires
        opts(p, sign, Some(As::Str), Elements::Any),
        sign is Eq || sign is Ne,
        items.len() > 0,
        forall|i: int| 0 <= i < items.len() ==> of_a_list(#[trigger] items[i]),
        !(y is Missing) && !(y is List) && !(y is Map) && !(y is Bool),
        of.len() == items.len(),
        forall|i: int|
            0 <= i < of.len() ==> (#[trigger] of[i] == compare(e, own, p, items[i], y) || of[i]
                == compare(e, own, p, y, items[i])),
    ensures
        any(of) == if has_text(items, as_text(y)) {
            Said::True
        } else {
            Said::False
        },
{
    hide(compare);
    assert(as_text(y) is Some && one(y) == y);
    assert forall|i: int| 0 <= i < of.len() implies (#[trigger] of[i]) == if element_text(items[i])
        == as_text(y) {
        Said::True
    } else {
        Said::False
    } by {
        let x = items[i];
        assert(of_a_list(x));
        assert(one(x) == x && as_text(x) is Some);
        assert(of[i] == compare(e, own, p, x, y) || of[i] == compare(e, own, p, y, x));
        lemma_compare(e, own, p, sign, Ask::Texts, Elements::Any, x, y);
        lemma_compare(e, own, p, sign, Ask::Texts, Elements::Any, y, x);
        lemma_texts(as_text(x)->0, as_text(y)->0);
        lemma_texts(as_text(y)->0, as_text(x)->0);
    }
    lemma_any_decided(of);
    if has_text(items, as_text(y)) {
        let i = choose|i: int|
            0 <= i < items.len() && element_text(#[trigger] items[i]) == as_text(y);
        assert(of[i] is True);
    }
    if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is True;
        assert(element_text(items[i]) == as_text(y));
    }
}

/// A text beside a list, or a list beside a text: whether one of the list's is it.
#[verifier::spinoff_prover]
proof fn lemma_one_of_a_list(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    u: Value,
    b: Value,
)
    requires
        opts(p, sign, Some(As::Str), Elements::Any),
        sign is Eq || sign is Ne,
        one(u) == u && one(b) == b,
        some(u) && some(b),
        u is List || b is List,
        !(u is Bool) && !(u is Map) && !(b is Bool) && !(b is Map),
        u is List ==> !(b is List) && forall|i: int|
            0 <= i < u->List_0.len() ==> of_a_list(#[trigger] u->List_0[i]),
        b is List ==> !(u is List) && forall|i: int|
            0 <= i < b->List_0.len() ==> of_a_list(#[trigger] b->List_0[i]),
    ensures
        (test(e, own, p, u, seq![b]) is True) == ({
            let has = if u is List {
                has_text(u->List_0, as_text(b))
            } else {
                has_text(listed(b), as_text(u))
            };
            has == (sign is Eq)
        }),
{
    hide(compare);
    hide(has_text);
    reveal(test);
    let given = compared_with(seq![b], Elements::Any);
    let bs = stands_for(b);
    assert(given =~= bs) by {
        let each = seq![b].map_values(|v: Value| stands_for(v));
        assert(each =~= seq![bs]);
        each.lemma_flatten_singleton();
    }
    if b is List {
        assert(b->List_0.len() > 0) by {
            assert(b->List_0.len() == 0 ==> b->List_0 =~= Seq::empty());
        }
        assert(bs =~= b->List_0) by {
            assert forall|i: int| 0 <= i < b->List_0.len() implies one(#[trigger] b->List_0[i])
                == b->List_0[i] by {
                assert(of_a_list(b->List_0[i]));
            }
        }
    } else {
        assert(bs == seq![b]);
    }
    assert forall|i: int| 0 <= i < given.len() implies !((#[trigger] given[i]) is Missing) by {
        if b is List {
            assert(of_a_list(b->List_0[i]));
        }
    }
    let matching = |t: Value|
        {
            let each = given.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    if let Value::List(items) = u {
        assert(items.len() > 0) by {
            assert(items.len() == 0 ==> items =~= Seq::empty());
        }
        let of = items.map_values(matching);
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] == compare(
            e,
            own,
            p,
            items[i],
            b,
        ) by {
            let each = given.map_values(|v: Value| compare(e, own, p, items[i], v));
            let said = compare(e, own, p, items[i], b);
            assert(each =~= seq![said]);
            assert(each.contains(each[0]));
        }
        lemma_has(e, own, p, sign, items, b, of);
    } else {
        let of = given.map_values(|v: Value| compare(e, own, p, u, v));
        let items = listed(b);
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] of[i] == compare(
            e,
            own,
            p,
            u,
            items[i],
        ) by {}
        lemma_has(e, own, p, sign, items, u, of);
    }
}

/// Lists of texts have one key exactly when they are one list.
proof fn lemma_keys_of_texts(xs: Seq<Value>, ys: Seq<Value>)
    requires
        xs.len() > 1,
        ys.len() > 1,
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Str,
        forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Str,
    ensures
        (key(Value::List(xs)) == key(Value::List(ys))) == (xs == ys),
{
    let (k, l) = (key(Value::List(xs)), key(Value::List(ys)));
    let (ks, ls) = (k->List_0, l->List_0);
    assert(ks.len() == xs.len() && ls.len() == ys.len());
    if k == l {
        assert forall|i: int| 0 <= i < xs.len() implies xs[i] == ys[i] by {
            assert(ks[i] == key(xs[i]));
            assert(ls[i] == key(ys[i]));
        }
        assert(xs =~= ys);
    }
}

/// One list beside another, as they are.
#[verifier::spinoff_prover]
proof fn lemma_compare_lists(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    xs: Seq<Value>,
    ys: Seq<Value>,
)
    requires
        opts(p, sign, None, Elements::Whole),
        sign is Eq || sign is Ne,
        xs.len() > 1,
        ys.len() > 1,
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Str,
        forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Str,
    ensures
        compare(e, own, p, Value::List(xs), Value::List(ys)) == if xs == ys {
            Said::True
        } else {
            Said::False
        },
{
    hide(key);
    lemma_keys_of_texts(xs, ys);
    let (u, b) = (Value::List(xs), Value::List(ys));
    assert(one(u) == u && one(b) == b);
    assert(xs != Seq::<Value>::empty() && ys != Seq::<Value>::empty());
}

/// Two lists of several texts, each as one value.
#[verifier::spinoff_prover]
proof fn lemma_whole(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    xs: Seq<Value>,
    ys: Seq<Value>,
)
    requires
        opts(p, sign, None, Elements::Whole),
        sign is Eq || sign is Ne,
        xs.len() > 1,
        ys.len() > 1,
        forall|i: int| 0 <= i < xs.len() ==> (#[trigger] xs[i]) is Str,
        forall|i: int| 0 <= i < ys.len() ==> (#[trigger] ys[i]) is Str,
    ensures
        (test(e, own, p, Value::List(xs), seq![Value::List(ys)]) is True) == ((xs == ys) == (
        sign is Eq)),
{
    hide(compare);
    hide(key);
    lemma_compare_lists(e, own, p, sign, xs, ys);
    reveal(test);
    let (u, b) = (Value::List(xs), Value::List(ys));
    let given = compared_with(seq![b], Elements::Whole);
    assert(given =~= seq![b]);
    let said = compare(e, own, p, u, b);
    let matching = |t: Value|
        {
            let each = given.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert(matching(u) == said) by {
        let each = given.map_values(|v: Value| compare(e, own, p, u, v));
        assert(each =~= seq![said]);
        assert(each.contains(each[0]));
    }
}

/// The test that has these options and nothing else.
pub(super) open spec fn bare_test(sign: Sign, to: Option<As>, how: Elements) -> means::Test {
    means::Test {
        test: means::Term::Now,
        op: op_said(sign),
        values: Seq::empty(),
        matches: means::Choice::Set(Quantor::Any),
        case: means::Choice::Set(Case::Exact),
        convert: match to {
            Some(to) => Some(means::Choice::Set(to)),
            None => None,
        },
        elements: means::Choice::Set(how),
        negated: means::Choice::Set(sign is Ne),
        missing: means::Choice::Set(Truth::False),
        both_missing: means::Choice::Set(Truth::False),
    }
}

/// What such a test says of one side against the other.
#[verifier::opaque]
pub(super) open spec fn says_of(
    w: World,
    sign: Sign,
    to: Option<As>,
    how: Elements,
    u: Value,
    b: Value,
) -> bool {
    test(w.env, w.module.tokenizers, bare_test(sign, to, how), u, seq![b]) is True
}

/// A test says nothing by what it tests or by the values it names: those are given.
pub(super) proof fn lemma_bare(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    to: Option<As>,
    how: Elements,
    u: Value,
    values: Seq<Value>,
)
    requires
        opts(p, sign, to, how),
    ensures
        test(e, own, p, u, values) == test(e, own, bare_test(sign, to, how), u, values),
{
    hide(compare);
    let q = bare_test(sign, to, how);
    assert forall|x: Value, y: Value| #[trigger]
        compare(e, own, p, x, y) == compare(e, own, q, x, y) by {
        reveal(compare);
    }
    reveal(test);
    let given = compared_with(values, how);
    let matching = |p: means::Test|
        |a: Value|
            {
                let each = given.map_values(|b: Value| compare(e, own, p, a, b));
                if taken(e, p.matches) is Any {
                    any(each)
                } else {
                    all(each)
                }
            };
    assert forall|a: Value| #[trigger] matching(p)(a) == matching(q)(a) by {
        assert(given.map_values(|b: Value| compare(e, own, p, a, b)) =~= given.map_values(
            |b: Value| compare(e, own, q, a, b),
        ));
    }
    assert(matching(p) =~= matching(q));
}

// ---- What a draft of a test says
/// Such a draft tells what the test says of its two sides.
#[verifier::spinoff_prover]
proof fn lemma_draft(
    w: World,
    at: Scope,
    base: formal::Json,
    j: Predicate,
    of: Term,
    value: Term,
    sign: Sign,
    to: Option<As>,
    how: Elements,
    u: Value,
    b: Value,
)
    requires
        base == base_test(of.formal(), op_named(sign), value.formal()),
        forall|k: Seq<char>|
            !crate::made::put_later(k) ==> #[trigger] get(j.formal(), k) == get(base, k),
        get(j.formal(), "match"@) is None,
        get(j.formal(), "both_missing"@) is None,
        get(j.formal(), "elements"@) == Some(how.formal()),
        get(j.formal(), "as"@) == match to {
            Some(to) => Some(to.formal()),
            None => None,
        },
        get(j.formal(), "negated"@) == if sign is Ne {
            Some(formal::Json::Bool(true))
        } else {
            None
        },
        worth(w, of, at, u),
        worth(w, value, at, b),
    ensures
        true_when(w, j, at, says_of(w, sign, to, how, u, b)),
{
    letters!["match" "as" "elements" "negated" "both_missing"];
    reveal(says_of);
    let holds = says_of(w, sign, to, how, u, b);
    assert forall|p: means::Predicate| #[trigger] says(j.formal(), p) implies tells(
        w,
        p,
        at,
        holds,
    ) by {
        lemma_test(
            base,
            j.formal(),
            of.formal(),
            op_named(sign),
            one_value(value.formal()),
            Truth::False.formal(),
            p,
        );
        Truth::False.lemma_reads();
        how.lemma_reads();
        if let Some(to) = to {
            to.lemma_reads();
        }
        Case::Exact.lemma_reads();
        crate::tested::lemma_yes();
        let t = p->Test_0;
        assert(one_value(value.formal())->List_0[0] == value.formal());
        assert(t.values.len() == 1 && says_term(value.formal(), t.values[0]));
        assert(opts(t, sign, to, how));
        lemma_bare(w.env, w.module.tokenizers, t, sign, to, how, u, seq![b]);
        lemma_pred_is_test(w, t, at, u, b);
    }
}

/// The operator that a sign is written with.
pub(super) open spec fn op_named(sign: Sign) -> Op {
    match sign {
        Sign::Eq | Sign::Ne => Op::Eq(None),
        Sign::Lt => Op::Lt,
        Sign::Le => Op::Le,
        Sign::Gt => Op::Gt,
        Sign::Ge => Op::Ge,
    }
}

/// Whether two places have these values of two terms.
pub(super) open spec fn both_worth(
    w: World,
    left: Term,
    right: Term,
    at: Scope,
    u: Value,
    b: Value,
) -> bool {
    worth(w, left, at, u) && worth(w, right, at, b)
}

} // verus!

/// A test of one side against the other.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Value, b: Value| #[trigger] both_worth(w, left, right, at, u, b)
            ==> true_when(w, r, at, says_of(w, sign, to, how, u, b)),
)]
fn beside(sign: Sign, left: Term, right: Term, to: Option<As>, how: Elements) -> Predicate {
    let op = match sign {
        Sign::Eq | Sign::Ne => Op::Eq(None),
        Sign::Lt => Op::Lt,
        Sign::Le => Op::Le,
        Sign::Gt => Op::Gt,
        Sign::Ge => Op::Ge,
    };
    let not = matches!(sign, Sign::Ne);
    proof_decl! { let ghost (tested, given) = (left, right); }
    let first = is(left, op, right);
    proof_decl! { let ghost base = first.formal(); }
    let second = match to {
        Some(to) => first.converted(to),
        None => first,
    };
    let third = second.elements(how);
    let r = if not { third.negated() } else { third };
    proof! {
        letters!["match" "as" "elements" "negated" "both_missing"];
        lemma_plain_options(base, tested.formal(), op_named(sign), one_value(given.formal()), Truth::False.formal());
        assert forall|w: World, at: Scope, u: Value, b: Value| #[trigger] both_worth(w, tested, given, at, u, b)
            implies true_when(w, r, at, says_of(w, sign, to, how, u, b)) by {
            lemma_draft(w, at, base, r, tested, given, sign, to, how, u, b);
        }
    }
    r
}

verus! {

/// Whether a value is a list of several.
pub(super) open spec fn several(v: Value) -> bool {
    v is List && v->List_0.len() > 1
}

/// What one of two conditions says, by whether a value is a list of several: nothing is
/// true of a value that is not there.
pub(super) open spec fn by_count(v: Value, many: bool, single: bool) -> bool {
    if several(v) {
        many
    } else {
        !(v is Missing) && single
    }
}

/// Whether a value and two conditions are these at a place.
pub(super) open spec fn weighs(
    w: World,
    of: Val,
    many: Predicate,
    single: Predicate,
    at: Scope,
    a: Meant,
    h: bool,
    k: bool,
) -> bool {
    told_val(of, w, at, a) && true_when(w, many, at, h) && true_when(w, single, at, k)
}

/// A power of 2 is above 0.
proof fn lemma_positive(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_positive((n - 1) as nat);
    }
}

/// What a test has of a side: a time as its seconds, and all else as it is.
pub(super) proof fn lemma_side(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        super::as_tested(of.kind, a.v) == side(a),
        one(side(a)) == side(a),
        side(a) is Missing <==> a.v is Missing,
        side(a) is List <==> a.v is List,
        a.v is List ==> side(a) == a.v,
        some(side(a)) == some(a.v),
        !(side(a) is Bool) && !(side(a) is Map) && !(side(a) is Time),
{
    let v = a.v;
    if of.kind is Time && !(v is Missing) {
        if !(v is List) {
            assert(listed(v)[0] == v);
            assert(crate::spl::meaning::is_of(of.kind, listed(v)[0]));
            lemma_has_seconds(v);
        }
    } else if !(v is Missing) && !(v is List) {
        assert(crate::spl::meaning::is_of(of.kind, listed(v)[0]));
    }
}

/// Two conditions at once.
proof fn lemma_both(
    w: World,
    at: Scope,
    j: Predicate,
    first: Predicate,
    second: Predicate,
    one_holds: bool,
    other_holds: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(j.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![first, second],
                ps,
            )),
        true_when(w, first, at, one_holds),
        true_when(w, second, at, other_holds),
    ensures
        true_when(w, j, at, one_holds && other_holds),
{
    let hold = seq![one_holds, other_holds];
    assert forall|p: means::Predicate| #[trigger] says(j.formal(), p) implies tells(
        w,
        p,
        at,
        one_holds && other_holds,
    ) by {
        let ps = p->All_0;
        let of = seq![first, second];
        assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]));
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(i == 0 || i == 1);
        }
        lemma_all_tells(w, ps, at, hold);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (hold[0] && hold[1]));
    }
}

/// One of two conditions or both.
proof fn lemma_either(
    w: World,
    at: Scope,
    j: Predicate,
    first: Predicate,
    second: Predicate,
    one_holds: bool,
    other_holds: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(j.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(
                seq![first, second],
                ps,
            )),
        true_when(w, first, at, one_holds),
        true_when(w, second, at, other_holds),
    ensures
        true_when(w, j, at, one_holds || other_holds),
{
    let hold = seq![one_holds, other_holds];
    assert forall|p: means::Predicate| #[trigger] says(j.formal(), p) implies tells(
        w,
        p,
        at,
        one_holds || other_holds,
    ) by {
        let ps = p->Any_0;
        let of = seq![first, second];
        assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]));
        assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
            assert(i == 0 || i == 1);
        }
        lemma_any_tells(w, ps, at, hold);
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (hold[0] || hold[1]));
    }
}

/// A count against 1.
proof fn lemma_count(w: World, sign: Sign, v: Value)
    requires
        sign is Gt || sign is Le,
        one(v) == v,
        v is List ==> v->List_0.len() <= 0x7fff_ffff_ffff_ffff,
    ensures
        says_of(w, sign, Some(As::Number), Elements::Single, how_many(v), Value::Int(1)) == (!(
        v is Missing) && several(v) == (sign is Gt)),
{
    reveal(says_of);
    let n = how_many(v);
    lemma_single(
        w.env,
        w.module.tokenizers,
        bare_test(sign, Some(As::Number), Elements::Single),
        sign,
        Ask::Numbers,
        Elements::Single,
        n,
        Value::Int(1),
    );
    if !(v is Missing) {
        assert(n == Value::Int(listed(v).len() as int));
        assert(number(n) == Some(n) && number(Value::Int(1)) == Some(Value::Int(1)));
        let two = opentide_semantics::value::two_to(1074);
        assert(two > 0) by {
            lemma_positive(1074);
        }
        let m = listed(v).len() as int;
        assert(m * two > 1 * two <==> m > 1) by (nonlinear_arith)
            requires
                two > 0,
        ;
    }
}

} // verus!

/// Whether a value that is there is a list of several (`>`), or is not (`<=`).
#[verus_spec(r =>
    requires
        sign is Gt || sign is Le,
    ensures
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) ==> true_when(
            w,
            r,
            at,
            !(a.v is Missing) && several(a.v) == (sign is Gt),
        ),
)]
fn counted(sign: Sign, of: &Val) -> Predicate {
    let held = of.plain();
    proof_decl! { let ghost own = held; }
    let many = size(held);
    let one_more = whole(1);
    proof_decl! { let ghost (n, x) = (many, one_more); }
    let r = beside(sign, many, one_more, Some(As::Number), Elements::Single);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) implies true_when(
            w, r, at, !(a.v is Missing) && several(a.v) == (sign is Gt)) by {
            let v = side(a);
            lemma_side(*of, w, at, a);
            assert(worth(w, of.term, at, a.v));
            assert(worth(w, own, at, v));
            assert(worth(w, n, at, how_many(v)));
            assert(both_worth(w, n, x, at, how_many(v), Value::Int(1)));
            lemma_count(w, sign, v);
        }
    }
    r
}

/// One condition where a value is a list of several, and another where it is one value.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant, h: bool, k: bool| #[trigger] weighs(w, *of, many, single, at, a, h, k)
            ==> true_when(w, r, at, by_count(a.v, h, k)),
)]
fn if_several(of: &Val, many: Predicate, single: Predicate) -> Predicate {
    proof_decl! { let ghost (yes, no) = (many, single); }
    let over = counted(Sign::Gt, of);
    let under = counted(Sign::Le, of);
    proof_decl! { let ghost (above, below) = (over, under); }
    let (lists, singles) = (vec![over, many], vec![under, single]);
    proof! {
        assert(lists@ =~= seq![above, yes]);
        assert(singles@ =~= seq![below, no]);
    }
    let one = Predicate::all(lists);
    let other = Predicate::all(singles);
    proof_decl! { let ghost (first, second) = (one, other); }
    let ways = vec![one, other];
    proof! { assert(ways@ =~= seq![first, second]); }
    let r = Predicate::some_of(ways);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, h: bool, k: bool| #[trigger] weighs(w, *of, yes, no, at, a, h, k)
            implies true_when(w, r, at, by_count(a.v, h, k)) by {
            let (gt, le) = (!(a.v is Missing) && several(a.v), !(a.v is Missing) && !several(a.v));
            assert(told_val(*of, w, at, a));
            lemma_both(w, at, first, above, yes, gt, h);
            lemma_both(w, at, second, below, no, le, k);
            lemma_either(w, at, r, first, second, gt && h, le && k);
        }
    }
    r
}

verus! {

// ---- Lists as texts
/// The text of one value, as a value.
pub(super) open spec fn as_its_text(v: Value) -> Value {
    as_kind(v, crate::words::Kind::Str, None)
}

/// A list of single values with each as its text has as many, each a text.
proof fn lemma_all_texts(items: Seq<Value>)
    requires
        forall|i: int| 0 <= i < items.len() ==> of_a_list(#[trigger] items[i]),
    ensures
        over_each(Value::List(items), |v: Value| as_its_text(v)) == Value::List(
            items.map_values(|v: Value| as_its_text(v)),
        ),
        forall|i: int|
            0 <= i < items.len() ==> as_its_text(#[trigger] items[i]) == Value::Str(
                element_text(items[i])->0,
            ) && element_text(items[i]) is Some,
{
    let of = items.map_values(|v: Value| as_its_text(v));
    assert forall|i: int| 0 <= i < items.len() implies as_its_text(#[trigger] items[i])
        == Value::Str(element_text(items[i])->0) && element_text(items[i]) is Some by {
        assert(of_a_list(items[i]));
        assert(one(items[i]) == items[i]);
    }
    assert forall|i: int| 0 <= i < of.len() implies !((#[trigger] of[i]) is Missing) by {
        assert(of[i] == as_its_text(items[i]));
    }
    crate::told::lemma_all_stay(of, |v: Value| !(v is Missing));
}

/// Two lists are the same as texts exactly when [`same_texts`] says so.
proof fn lemma_same(xs: Seq<Value>, ys: Seq<Value>)
    requires
        forall|i: int| 0 <= i < xs.len() ==> of_a_list(#[trigger] xs[i]),
        forall|i: int| 0 <= i < ys.len() ==> of_a_list(#[trigger] ys[i]),
    ensures
        (xs.map_values(|v: Value| as_its_text(v)) == ys.map_values(|v: Value| as_its_text(v)))
            == same_texts(xs, ys),
{
    lemma_all_texts(xs);
    lemma_all_texts(ys);
    let (us, vs) = (
        xs.map_values(|v: Value| as_its_text(v)),
        ys.map_values(|v: Value| as_its_text(v)),
    );
    if us == vs {
        assert(us.len() == xs.len() && vs.len() == ys.len());
        assert forall|i: int| 0 <= i < xs.len() implies element_text(#[trigger] xs[i])
            == element_text(ys[i]) by {
            assert(us[i] == vs[i]);
            assert(us[i] == as_its_text(xs[i]) && vs[i] == as_its_text(ys[i]));
        }
    }
    if same_texts(xs, ys) {
        assert forall|i: int| 0 <= i < us.len() implies us[i] == vs[i] by {
            assert(us[i] == as_its_text(xs[i]) && vs[i] == as_its_text(ys[i]));
        }
        assert(us =~= vs);
    }
}

} // verus!

/// A value with each that it has as its text.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) ==> worth(
            w,
            r,
            at,
            over_each(side(a), |v: Value| as_its_text(v)),
        ),
)]
pub(super) fn texts_of(of: &Val) -> Term {
    let held = of.plain();
    let element = Term::element("value");
    proof_decl! { let ghost (own, each) = (held, element); }
    let text = as_a(element, crate::words::Kind::Str, None);
    proof_decl! { let ghost make = text; }
    let r = mapped(held, "value", text);
    proof! {
        assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(*of, w, at, a) implies worth(
            w, r, at, over_each(side(a), |v: Value| as_its_text(v))) by {
            let v = side(a);
            lemma_side(*of, w, at, a);
            assert(worth(w, of.term, at, a.v));
            assert(worth(w, own, at, v));
            let f = |v: Value| as_its_text(v);
            assert forall|i: int| 0 <= i < listed(v).len() implies worth(
                w, make, at.element(0, "value"@, #[trigger] listed(v)[i]), f(listed(v)[i])) by {
                let x = listed(v)[i];
                let here = at.element(0, "value"@, x);
                assert(here.elements["value"@] == x);
                assert forall|t: means::Term| #[trigger] says_term(each.formal(), t) implies gives(w, t, here, x) by {
                    lemma_plain_gives(w, t, here, x);
                }
                assert(worth(w, each, here, x));
            }
            lemma_mapped_worth(w, r, own, "value"@, make, at, v, f);
        }
    }
    r
}

verus! {

// ---- What the meaning says of two sides
/// Whether two sides are what the meaning's `a` and `b` are.
pub(in crate::spl) open spec fn told_both(
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
) -> bool {
    told_val(left, w, at, a) && told_val(right, w, at, b)
}

/// What a value's type tells of the sides that are asked about.
pub(super) proof fn lemma_types(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
        some(a.v),
        !(a.v is List),
    ensures
        a.ty is Num ==> may_be_number(of),
        a.ty is Str ==> may_be_text(of),
        a.ty is Field ==> of.types.field,
        !(a.ty is Bool),
{
    assert(listed(a.v)[0] == a.v);
    assert(crate::spl::meaning::is_of(of.kind, listed(a.v)[0]));
}

/// Two single values stand as the types of their sides ask.
#[verifier::spinoff_prover]
proof fn lemma_stands(left: Val, right: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        told_both(left, right, w, at, a, b),
        some(a.v),
        some(b.v),
        !(a.v is List),
        !(b.v is List),
        !(asked_by(left, right) is ByRow),
    ensures
        standing(a, b) == stand(asked_by(left, right), side(a), side(b)),
{
    lemma_types(left, w, at, a);
    lemma_types(right, w, at, b);
}

/// A comparison of single values holds as they stand.
#[verifier::spinoff_prover]
proof fn lemma_meant_single(
    sign: Sign,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        !(asked_by(left, right) is ByRow),
        !(a.v is List),
        !(b.v is List),
    ensures
        compare_holds(sign, a, b) == (stand(asked_by(left, right), side(a), side(b)) matches Some(o)
            && signed(sign, o)),
{
    hide(asked_by);
    hide(standing);
    lemma_side(left, w, at, a);
    lemma_side(right, w, at, b);
    if some(a.v) && some(b.v) {
        lemma_stands(left, right, w, at, a, b);
        assert(one(a.v) == a.v && one(b.v) == b.v);
        lemma_types(left, w, at, a);
        lemma_types(right, w, at, b);
    }
}

/// When a comparison with a list is undecided: in an order, or beside a number.
pub(super) open spec fn undecided(sign: Sign, a: Meant, b: Meant) -> bool {
    ||| !(sign is Eq || sign is Ne)
    ||| !some(a.v)
    ||| !some(b.v)
    ||| a.v is List && !(b.v is List) && b.ty is Num
    ||| b.v is List && !(a.v is List) && a.ty is Num
}

/// Then it does not hold.
#[verifier::spinoff_prover]
proof fn lemma_meant_undecided(sign: Sign, a: Meant, b: Meant)
    requires
        one(a.v) == a.v,
        one(b.v) == b.v,
        a.v is List || b.v is List,
        !(a.ty is Bool) && !(b.ty is Bool),
        undecided(sign, a, b),
    ensures
        !compare_holds(sign, a, b),
{
}

/// A comparison of what is no list, or that a list leaves undecided: what [`says_of`] says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_says_single(
    sign: Sign,
    how: Elements,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        asked_by(left, right) is Texts || asked_by(left, right) is Numbers || asked_by(
            left,
            right,
        ) is Either,
        how is Single || how is Any,
        !(a.v is List) && !(b.v is List) || how is Single && undecided(sign, a, b),
    ensures
        says_of(w, sign, Some(converts(asked_by(left, right))), how, side(a), side(b))
            == compare_holds(sign, a, b),
{
    reveal(says_of);
    lemma_side(left, w, at, a);
    lemma_side(right, w, at, b);
    let ask = asked_by(left, right);
    lemma_single(
        w.env,
        w.module.tokenizers,
        bare_test(sign, Some(converts(ask)), how),
        sign,
        ask,
        how,
        side(a),
        side(b),
    );
    if !(a.v is List) && !(b.v is List) {
        lemma_meant_single(sign, left, right, w, at, a, b);
    } else {
        lemma_meant_undecided(sign, a, b);
    }
}

/// Nothing is compared with nothing.
proof fn lemma_empty_side(e: Env, own: Map<Text, Text>, p: means::Test, x: Value, y: Value)
    requires
        one(x) == x && !some(x) || one(y) == y && !some(y),
    ensures
        compare(e, own, p, x, y) is Unknown,
{
}

/// An empty side is equal to nothing.
#[verifier::spinoff_prover]
proof fn lemma_nothing(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    sign: Sign,
    to: As,
    u: Value,
    b: Value,
)
    requires
        opts(p, sign, Some(to), Elements::Any),
        one(u) == u,
        one(b) == b,
        !some(u) || !some(b),
        b is List ==> forall|i: int|
            0 <= i < b->List_0.len() ==> of_a_list(#[trigger] b->List_0[i]),
    ensures
        !(test(e, own, p, u, seq![b]) is True),
{
    hide(compare);
    reveal(test);
    let given = compared_with(seq![b], Elements::Any);
    assert(given =~= stands_for(b)) by {
        let each = seq![b].map_values(|v: Value| stands_for(v));
        assert(each =~= seq![stands_for(b)]);
        each.lemma_flatten_singleton();
    }
    assert forall|x: Value, i: int| 0 <= i < given.len() && (x == u || some(u)) implies (
    #[trigger] compare(e, own, p, x, given[i])) is Unknown by {
        if b is List && some(b) {
            assert(b->List_0.len() > 0) by {
                assert(b->List_0.len() == 0 ==> b->List_0 =~= Seq::empty());
            }
            assert(of_a_list(b->List_0[i]));
        }
        lemma_empty_side(e, own, p, x, given[i]);
    }
    let matching = |t: Value|
        {
            let each = given.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert forall|x: Value| x == u || some(u) implies (#[trigger] matching(x)) is Unknown by {
        let each = given.map_values(|v: Value| compare(e, own, p, x, v));
        assert forall|t: Said| each.contains(t) implies t is Unknown by {
            let i = choose|i: int| 0 <= i < each.len() && each[i] == t;
            assert(compare(e, own, p, x, given[i]) is Unknown);
        }
        assert(each.len() > 0);
        assert(each.contains(each[0]));
    }
    if u is List && some(u) {
        let of = u->List_0.map_values(matching);
        assert forall|t: Said| of.contains(t) implies t is Unknown by {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == t;
            assert(matching(u->List_0[i]) is Unknown);
        }
        assert(of.len() > 0) by {
            assert(u->List_0.len() == 0 ==> u->List_0 =~= Seq::empty());
        }
        assert(of.contains(of[0]));
    }
}

/// `=` and `!=` of a list and one value that is no number: as texts.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_says_text(
    sign: Sign,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        sign is Eq || sign is Ne,
        a.v is List || b.v is List,
        !(a.v is List && b.v is List) || !some(a.v) || !some(b.v),
        !may_be_number(left) && !may_be_number(right),
    ensures
        says_of(w, sign, Some(As::Str), Elements::Any, side(a), side(b)) == compare_holds(
            sign,
            a,
            b,
        ),
{
    reveal(says_of);
    lemma_side(left, w, at, a);
    lemma_side(right, w, at, b);
    let p = bare_test(sign, Some(As::Str), Elements::Any);
    if some(a.v) && some(b.v) {
        lemma_one_of_a_list(w.env, w.module.tokenizers, p, sign, side(a), side(b));
        if !(a.v is List) {
            lemma_types(left, w, at, a);
        }
        if !(b.v is List) {
            lemma_types(right, w, at, b);
        }
    } else {
        lemma_nothing(w.env, w.module.tokenizers, p, sign, As::Str, side(a), side(b));
    }
}

/// `=` and `!=` of two lists of several: as many texts, each the same.
#[verifier::spinoff_prover]
proof fn lemma_says_whole(
    sign: Sign,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        sign is Eq || sign is Ne,
        several(a.v),
        several(b.v),
    ensures
        says_of(
            w,
            sign,
            None,
            Elements::Whole,
            over_each(side(a), |v: Value| as_its_text(v)),
            over_each(side(b), |v: Value| as_its_text(v)),
        ) == compare_holds(sign, a, b),
{
    hide(same_texts);
    reveal(says_of);
    let (xs, ys) = (a.v->List_0, b.v->List_0);
    lemma_side(left, w, at, a);
    lemma_side(right, w, at, b);
    lemma_all_texts(xs);
    lemma_all_texts(ys);
    lemma_same(xs, ys);
    let (us, vs) = (
        xs.map_values(|v: Value| as_its_text(v)),
        ys.map_values(|v: Value| as_its_text(v)),
    );
    assert forall|i: int| 0 <= i < us.len() implies (#[trigger] us[i]) is Str by {
        assert(us[i] == as_its_text(xs[i]));
    }
    assert forall|i: int| 0 <= i < vs.len() implies (#[trigger] vs[i]) is Str by {
        assert(vs[i] == as_its_text(ys[i]));
    }
    lemma_whole(w.env, w.module.tokenizers, bare_test(sign, None, Elements::Whole), sign, us, vs);
    assert(!(a.ty is Bool) && !(b.ty is Bool));
    assert(some(a.v) && some(b.v));
    assert(one(a.v) == a.v && one(b.v) == b.v);
}

} // verus!

#[verus_verify]
impl Val {
    /// Whether it may be a number that is written or computed.
    #[verus_spec(r => ensures r == may_be_number(*self))]
    pub(super) fn numeric(&self) -> bool {
        self.types.num && !matches!(self.kind, Kind::Str)
    }

    /// Whether it may be a text that is written or made.
    #[verus_spec(r => ensures r == may_be_text(*self))]
    pub(super) fn textual(&self) -> bool {
        self.types.text && matches!(self.kind, Kind::Str | Kind::Text)
    }

    /// Whether nothing is known of its type but that it is no field's.
    #[verus_spec(r => ensures r == (may_be_number(*self) && !self.types.field && !may_be_text(*self)))]
    pub(super) fn only_number(&self) -> bool {
        self.numeric() && !self.types.field && !self.textual()
    }

    /// Whether it can only be a text that is written or made.
    #[verus_spec(r => ensures r == (may_be_text(*self) && !self.types.field && !may_be_number(*self)))]
    pub(super) fn only_text(&self) -> bool {
        self.textual() && !self.types.field && !self.numeric()
    }

    /// Whether only a row says if it is a number or a text, and no field is it: `a+s`.
    #[verus_spec(r => ensures r == (may_be_text(*self) && !self.types.field && may_be_number(*self)))]
    pub(super) fn adds_fields(&self) -> bool {
        self.textual() && !self.types.field && self.numeric()
    }
}

/// What two sides ask by what each may be.
#[verus_spec(r => ensures r == asked_by(*a, *b))]
pub(super) fn asks(a: &Val, b: &Val) -> Ask {
    let (a_number, a_text) = (a.numeric(), a.textual());
    let (b_number, b_text) = (b.numeric(), b.textual());
    let numbers = (a_number && (b_number || b.types.field)) || (a.types.field && b_number);
    let texts = (a_text && (b_text || b.types.field)) || (a.types.field && b_text);
    let never = (a_number && b_text) || (a_text && b_number);
    let either = a.types.field && b.types.field;
    match (numbers, texts, never, either) {
        (true, false, false, false) => Ask::Numbers,
        (false, true, false, false) => Ask::Texts,
        (false, false, true, false) => Ask::Never,
        (false, false, false, _) => Ask::Either,
        _ => Ask::ByRow,
    }
}

verus! {

/// Whether the types of two sides settle how they are compared, also where one is a list.
pub(super) open spec fn is_plain(sign: Sign, left: Val, right: Val) -> bool {
    let ask = asked_by(left, right);
    let equality = sign is Eq || sign is Ne;
    &&& !(ask is ByRow)
    &&& equality && (left.list || right.list) ==> match ask {
        Ask::Numbers => !(left.list && right.list) && (left.list ==> only_a_number(right)) && (
        right.list ==> only_a_number(left)),
        Ask::Never => false,
        _ => !may_be_number(left) && !may_be_number(right),
    }
}

/// Whether a value may only be a number that is written or computed.
pub(super) open spec fn only_a_number(of: Val) -> bool {
    may_be_number(of) && !of.types.field && !may_be_text(of)
}

} // verus!

/// Whether the types of two sides settle how they are compared, also where one is a list.
#[verus_spec(r => ensures r == is_plain(sign, *left, *right))]
pub(super) fn plainly_asked(sign: Sign, left: &Val, right: &Val) -> bool {
    let ask = asks(left, right);
    let equality = matches!(sign, Sign::Eq | Sign::Ne);
    if matches!(ask, Ask::ByRow) {
        false
    } else if equality && (left.list || right.list) {
        match ask {
            Ask::Numbers => match (left.list, right.list) {
                (true, false) => right.only_number(),
                (false, true) => left.only_number(),
                _ => false,
            },
            Ask::Never => false,
            _ => !left.numeric() && !right.numeric(),
        }
    } else {
        true
    }
}

/// What the sides are converted to for what they ask.
#[verus_spec(r => ensures r == converts(ask))]
fn conversion(ask: Ask) -> As {
    match ask {
        Ask::Texts => As::Str,
        Ask::Numbers => As::Number,
        _ => As::Auto,
    }
}

/// Two values compared as their types ask, of which none is a list that matters.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            ==> true_when(w, r, at, says_of(w, sign, Some(converts(ask)), how, side(a), side(b))),
)]
pub(super) fn compared_as(
    sign: Sign,
    ask: Ask,
    how: Elements,
    left: &Val,
    right: &Val,
) -> Predicate {
    let (one, other) = (left.plain(), right.plain());
    proof_decl! { let ghost (x, y) = (one, other); }
    let r = beside(sign, one, other, Some(conversion(ask)), how);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            implies true_when(w, r, at, says_of(w, sign, Some(converts(ask)), how, side(a), side(b))) by {
            lemma_side(*left, w, at, a);
            lemma_side(*right, w, at, b);
            assert(worth(w, left.term, at, a.v) && worth(w, right.term, at, b.v));
            assert(worth(w, x, at, side(a)) && worth(w, y, at, side(b)));
            assert(both_worth(w, x, y, at, side(a), side(b)));
        }
    }
    r
}

/// Two lists beside each other, text by text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            ==> true_when(w, r, at, says_of(w, sign, None, Elements::Whole, over_each(side(a), |v: Value| as_its_text(v)),
                over_each(side(b), |v: Value| as_its_text(v)))),
)]
fn wholly(sign: Sign, left: &Val, right: &Val) -> Predicate {
    let (one, other) = (texts_of(left), texts_of(right));
    proof_decl! { let ghost (x, y) = (one, other); }
    let r = beside(sign, one, other, None, Elements::Whole);
    proof! {
        assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            implies true_when(w, r, at, says_of(w, sign, None, Elements::Whole, over_each(side(a), |v: Value| as_its_text(v)),
                over_each(side(b), |v: Value| as_its_text(v)))) by {
            assert(told_val(*left, w, at, a) && told_val(*right, w, at, b));
            assert(both_worth(w, x, y, at, over_each(side(a), |v: Value| as_its_text(v)), over_each(side(b), |v: Value| as_its_text(v))));
        }
    }
    r
}

verus! {

/// Each value of a side has a text, which is that of the meaning's value.
pub(super) proof fn lemma_typed_text(of: Val, w: World, at: Scope, a: Meant, i: int)
    requires
        told_val(of, w, at, a),
        !(a.v is Missing),
        0 <= i < listed(one(side(a))).len(),
    ensures
        listed(one(side(a))).len() == listed(a.v).len(),
        as_text(listed(one(side(a)))[i]) is Some,
        as_text(listed(one(side(a)))[i]) == as_text(as_splunk_has(listed(a.v)[i])),
{
    lemma_side(of, w, at, a);
    if let Value::List(items) = a.v {
        assert(of_a_list(items[i]));
    }
}

/// A side that is one value by its column has no list.
pub(super) proof fn lemma_no_list(of: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(of, w, at, a),
    ensures
        a.v is List ==> of.list,
        a.v is List && !several(a.v) ==> !some(a.v),
        one(a.v) == a.v,
{
    if let Value::List(items) = a.v {
        if items.len() == 0 {
            assert(items =~= Seq::empty());
        } else if items.len() == 1 {
            assert(of_a_list(items[0]));
            assert(one(items[0]) == items[0]);
        }
    }
}

/// A number that is computed beside a text that is made stands in no way.
proof fn lemma_says_never(
    sign: Sign,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        is_plain(sign, left, right),
        asked_by(left, right) is Never,
    ensures
        !compare_holds(sign, a, b),
{
    lemma_no_list(left, w, at, a);
    lemma_no_list(right, w, at, b);
    if a.v is List || b.v is List {
        lemma_meant_undecided(sign, a, b);
    } else {
        lemma_meant_single(sign, left, right, w, at, a, b);
    }
}

/// Where no side has several by its column, or a list leaves it undecided, one test says it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_says_plain(
    sign: Sign,
    how: Elements,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
)
    requires
        told_both(left, right, w, at, a, b),
        is_plain(sign, left, right),
        !(asked_by(left, right) is Never),
        !(left.list || right.list) && (how is Single || how is Any) || how is Single && (!(
        sign is Eq || sign is Ne) || asked_by(left, right) is Numbers),
    ensures
        says_of(w, sign, Some(converts(asked_by(left, right))), how, side(a), side(b))
            == compare_holds(sign, a, b),
{
    lemma_no_list(left, w, at, a);
    lemma_no_list(right, w, at, b);
    if a.v is List && !(b.v is List) && some(b.v) {
        lemma_types(right, w, at, b);
    }
    if b.v is List && !(a.v is List) && some(a.v) {
        lemma_types(left, w, at, a);
    }
    lemma_says_single(sign, how, left, right, w, at, a, b);
}

/// `=` and `!=` where a side may be a list: by how many each has.
#[verifier::spinoff_prover]
proof fn lemma_says_counted(
    sign: Sign,
    left: Val,
    right: Val,
    w: World,
    at: Scope,
    a: Meant,
    b: Meant,
    one_text: bool,
    single: bool,
    both: bool,
)
    requires
        told_both(left, right, w, at, a, b),
        is_plain(sign, left, right),
        sign is Eq || sign is Ne,
        left.list || right.list,
        asked_by(left, right) is Texts || asked_by(left, right) is Either,
        one_text == says_of(w, sign, Some(As::Str), Elements::Any, side(a), side(b)),
        single == says_of(
            w,
            sign,
            Some(converts(asked_by(left, right))),
            Elements::Single,
            side(a),
            side(b),
        ),
        both == says_of(
            w,
            sign,
            None,
            Elements::Whole,
            over_each(side(a), |v: Value| as_its_text(v)),
            over_each(side(b), |v: Value| as_its_text(v)),
        ),
    ensures
        left.list && right.list ==> by_count(
            a.v,
            by_count(b.v, both, one_text),
            by_count(b.v, one_text, single),
        ) == compare_holds(sign, a, b),
        left.list && !right.list ==> by_count(a.v, one_text, single) == compare_holds(sign, a, b),
        !left.list ==> by_count(b.v, one_text, single) == compare_holds(sign, a, b),
{
    lemma_no_list(left, w, at, a);
    lemma_no_list(right, w, at, b);
    if several(a.v) && several(b.v) {
        lemma_says_whole(sign, left, right, w, at, a, b);
    } else if several(a.v) || several(b.v) {
        lemma_says_text(sign, left, right, w, at, a, b);
        lemma_absent(sign, a, b);
    } else {
        lemma_says_single(sign, Elements::Single, left, right, w, at, a, b);
        lemma_absent(sign, a, b);
    }
}

/// Nothing holds of a side that is not there.
proof fn lemma_absent(sign: Sign, a: Meant, b: Meant)
    ensures
        a.v is Missing || b.v is Missing ==> !compare_holds(sign, a, b),
{
}

} // verus!

/// Two values compared, where their types settle how.
#[verus_spec(r =>
    requires
        is_plain(sign, *left, *right),
    ensures
        forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
            ==> true_when(w, r, at, compare_holds(sign, a, b)),
)]
pub(super) fn weighed(sign: Sign, left: &Val, right: &Val) -> Predicate {
    let ask = asks(left, right);
    let equality = matches!(sign, Sign::Eq | Sign::Ne);
    if matches!(ask, Ask::Never) {
        // Beside the comparison, for a part that is in no condition is lost to the module.
        let sides = compared_as(sign, Ask::Texts, Elements::Single, left, right);
        let never = Predicate::literal(Truth::False);
        proof_decl! { let ghost (x, y) = (sides, never); }
        let both = vec![never, sides];
        proof! { assert(both@ =~= seq![y, x]); }
        let r = Predicate::all(both);
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
                implies true_when(w, r, at, compare_holds(sign, a, b)) by {
                let h = says_of(w, sign, Some(As::Str), Elements::Single, side(a), side(b));
                lemma_says_never(sign, *left, *right, w, at, a, b);
                lemma_literal_tells(w, Truth::False, at);
                lemma_both(w, at, r, y, x, false, h);
            }
        }
        return r;
    }
    if !equality || !(left.list || right.list) || matches!(ask, Ask::Numbers) {
        let how = if equality && !matches!(ask, Ask::Numbers) {
            Elements::Any
        } else {
            Elements::Single
        };
        let r = compared_as(sign, ask, how, left, right);
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
                implies true_when(w, r, at, compare_holds(sign, a, b)) by {
                lemma_says_plain(sign, how, *left, *right, w, at, a, b);
            }
        }
        return r;
    }
    if matches!(ask, Ask::Texts) && !(left.list && right.list) {
        let r = compared_as(sign, ask, Elements::Any, left, right);
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| #[trigger] told_both(*left, *right, w, at, a, b)
                implies true_when(w, r, at, compare_holds(sign, a, b)) by {
                lemma_no_list(*left, w, at, a);
                lemma_no_list(*right, w, at, b);
                if a.v is List || b.v is List {
                    lemma_says_text(sign, *left, *right, w, at, a, b);
                } else {
                    lemma_says_single(sign, Elements::Any, *left, *right, w, at, a, b);
                }
            }
        }
        return r;
    }
    by_lists(sign, ask, left, right)
}

verus! {

/// Whether the types of two sides, of which one may be a list, settle how `=` compares them.
pub(super) open spec fn lists_settled(sign: Sign, ask: Ask, left: Val, right: Val) -> bool {
    &&& is_plain(sign, left, right)
    &&& sign is Eq || sign is Ne
    &&& left.list || right.list
    &&& ask == asked_by(left, right)
    &&& ask is Texts || ask is Either
}

} // verus!

/// `=` and `!=` where a side may be a list.
#[verus_spec(r =>
    ensures
        lists_settled(sign, ask, *left, *right) ==> forall|w: World, at: Scope, a: Meant, b: Meant|
            #[trigger] told_both(*left, *right, w, at, a, b)
            ==> true_when(w, r, at, compare_holds(sign, a, b)),
)]
pub(super) fn by_lists(sign: Sign, ask: Ask, left: &Val, right: &Val) -> Predicate {
    let text = compared_as(sign, Ask::Texts, Elements::Any, left, right);
    let single = compared_as(sign, ask, Elements::Single, left, right);
    proof_decl! { let ghost (x, y) = (text, single); }
    if left.list && right.list {
        let both = wholly(sign, left, right);
        let again = compared_as(sign, Ask::Texts, Elements::Any, left, right);
        proof_decl! { let ghost (z, t) = (both, again); }
        let many = if_several(right, both, text);
        let few = if_several(right, again, single);
        proof_decl! { let ghost (m, n) = (many, few); }
        let r = if_several(left, many, few);
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| lists_settled(sign, ask, *left, *right)
                && #[trigger] told_both(*left, *right, w, at, a, b) implies true_when(w, r, at, compare_holds(sign, a, b)) by {
                let h = says_of(w, sign, Some(As::Str), Elements::Any, side(a), side(b));
                let k = says_of(w, sign, Some(converts(ask)), Elements::Single, side(a), side(b));
                let l = says_of(w, sign, None, Elements::Whole, over_each(side(a), |v: Value| as_its_text(v)),
                    over_each(side(b), |v: Value| as_its_text(v)));
                lemma_says_counted(sign, *left, *right, w, at, a, b, h, k, l);
                assert(weighs(w, *right, z, x, at, b, l, h));
                assert(weighs(w, *right, t, y, at, b, h, k));
                assert(weighs(w, *left, m, n, at, a, by_count(b.v, l, h), by_count(b.v, h, k)));
            }
        }
        r
    } else {
        let which = if left.list { left } else { right };
        let r = if_several(which, text, single);
        proof! {
            assert forall|w: World, at: Scope, a: Meant, b: Meant| lists_settled(sign, ask, *left, *right)
                && #[trigger] told_both(*left, *right, w, at, a, b) implies true_when(w, r, at, compare_holds(sign, a, b)) by {
                let h = says_of(w, sign, Some(As::Str), Elements::Any, side(a), side(b));
                let k = says_of(w, sign, Some(converts(ask)), Elements::Single, side(a), side(b));
                let l = says_of(w, sign, None, Elements::Whole, over_each(side(a), |v: Value| as_its_text(v)),
                    over_each(side(b), |v: Value| as_its_text(v)));
                lemma_says_counted(sign, *left, *right, w, at, a, b, h, k, l);
                if left.list {
                    assert(weighs(w, *which, x, y, at, a, h, k));
                } else {
                    assert(weighs(w, *which, x, y, at, b, h, k));
                }
            }
        }
        r
    }
}
