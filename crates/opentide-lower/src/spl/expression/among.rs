//! `x IN (a, b)`, which is as `=` with each value: one test where all of its values ask for
//! texts, or all for numbers, and else a comparison for each.
use super::Val;
use super::sides::{Ask, asks, plainly_asked};
#[cfg(verus_keep_ghost)]
use super::sides::{
    asked_by, bare_test, converts, is_plain, lemma_bare, lemma_no_list, lemma_says_plain,
    lemma_says_single, lemma_says_text, lemma_side, opts, says_of, side, told_both,
};
#[cfg(verus_keep_ghost)]
use super::{Meant, compare_holds, cut_free, lemma_cut_free_chain, told_val};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, compares, each as each_json, lemma_plain_options, lemma_test, says, says_term,
};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::listed::lemma_some_parts;
use crate::spl::plain::Sign;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, tells, true_when, worth};
use crate::words::{As, Elements, Truth};
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Quantor};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, lemma_compared_plain, test, tested_as};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth as Said, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- What a test with several values says
/// What such a test says of a value: whether it is true with several values to compare with.
#[verifier::opaque]
spec fn any_says(w: World, to: As, how: Elements, u: Value, vs: Seq<Value>) -> bool {
    test(w.env, w.module.tokenizers, bare_test(Sign::Eq, Some(to), how), u, vs) is True
}

/// Whether one of the values that are tested compares with one of those given.
spec fn meets(e: Env, own: Map<Text, Text>, p: means::Test, t: Value, vs: Seq<Value>) -> bool {
    exists|j: int| 0 <= j < vs.len() && compare(e, own, p, t, #[trigger] vs[j]) is True
}

/// The same of what is tested, each value of a list for itself where the test asks for any.
spec fn hits(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    how: Elements,
    u: Value,
    vs: Seq<Value>,
) -> bool {
    match (tested_as(u, how), how) {
        (Value::List(items), Elements::Any) => exists|i: int|
            0 <= i < items.len() && meets(e, own, p, #[trigger] items[i], vs),
        (t, _) => meets(e, own, p, t, vs),
    }
}

/// A test is true where one comparison is.
#[verifier::spinoff_prover]
proof fn lemma_hits(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    how: Elements,
    u: Value,
    vs: Seq<Value>,
)
    requires
        opts(p, Sign::Eq, p_as(p), how),
        how is Any || how is Single,
        forall|j: int| 0 <= j < vs.len() ==> !((#[trigger] vs[j]) is List),
    ensures
        (test(e, own, p, u, vs) is True) == hits(e, own, p, how, u, vs),
{
    hide(compare);
    reveal(test);
    lemma_compared_plain(vs, how);
    let t = tested_as(u, how);
    let matching = |t: Value|
        {
            let each = vs.map_values(|v: Value| compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                opentide_semantics::truth::all(each)
            }
        };
    assert forall|x: Value| (#[trigger] matching(x) is True) == meets(e, own, p, x, vs) by {
        let each = vs.map_values(|v: Value| compare(e, own, p, x, v));
        assert(matching(x) == any(each));
        lemma_any(each);
        if any(each) is True {
            let j = choose|j: int| 0 <= j < each.len() && #[trigger] each[j] is True;
            assert(compare(e, own, p, x, vs[j]) is True);
        }
        if meets(e, own, p, x, vs) {
            let j = choose|j: int|
                0 <= j < vs.len() && compare(e, own, p, x, #[trigger] vs[j]) is True;
            assert(each[j] is True);
        }
    }
    if t is Missing {
        lemma_missing(e, own, p, vs);
    }
    if let (Value::List(items), Elements::Any) = (t, how) {
        let all = items.map_values(matching);
        lemma_any(all);
        if any(all) is True {
            let i = choose|i: int| 0 <= i < all.len() && #[trigger] all[i] is True;
            assert(meets(e, own, p, items[i], vs));
        }
        if hits(e, own, p, how, u, vs) {
            let i = choose|i: int|
                0 <= i < items.len() && meets(e, own, p, #[trigger] items[i], vs);
            assert(all[i] is True);
        }
        if vs.len() == 0 {
            assert(!meets(e, own, p, t, vs));
        }
    }
}

/// What a test converts to.
spec fn p_as(p: means::Test) -> Option<As> {
    match p.convert {
        Some(means::Choice::Set(to)) => Some(to),
        _ => None,
    }
}

/// Nothing compares with what is not there.
proof fn lemma_missing(e: Env, own: Map<Text, Text>, p: means::Test, vs: Seq<Value>)
    ensures
        !meets(e, own, p, Value::Missing, vs),
{
    reveal(compare);
}

/// One of some is true where one of them is.
proof fn lemma_any(of: Seq<Said>)
    ensures
        (any(of) is True) == exists|i: int| 0 <= i < of.len() && #[trigger] of[i] is True,
{
    if any(of) is True {
        assert(of.contains(Said::True));
    }
    if exists|i: int| 0 <= i < of.len() && #[trigger] of[i] is True {
        let i = choose|i: int| 0 <= i < of.len() && #[trigger] of[i] is True;
        assert(of[i] == Said::True);
        assert(of.contains(Said::True));
    }
}

/// With several values it is as with each of them.
#[verifier::spinoff_prover]
proof fn lemma_any_says(w: World, to: As, how: Elements, u: Value, vs: Seq<Value>)
    requires
        how is Any || how is Single,
        forall|j: int| 0 <= j < vs.len() ==> !((#[trigger] vs[j]) is List),
    ensures
        any_says(w, to, how, u, vs) == exists|j: int|
            0 <= j < vs.len() && says_of(w, Sign::Eq, Some(to), how, u, #[trigger] vs[j]),
{
    hide(compare);
    reveal(any_says);
    reveal(says_of);
    let (e, own) = (w.env, w.module.tokenizers);
    let p = bare_test(Sign::Eq, Some(to), how);
    lemma_hits(e, own, p, how, u, vs);
    assert forall|j: int| 0 <= j < vs.len() implies says_of(
        w,
        Sign::Eq,
        Some(to),
        how,
        u,
        #[trigger] vs[j],
    ) == hits(e, own, p, how, u, seq![vs[j]]) by {
        lemma_hits(e, own, p, how, u, seq![vs[j]]);
    }
    lemma_each_hits(e, own, p, how, u, vs);
}

/// Something compares with one of several where it does with one alone.
#[verifier::spinoff_prover]
proof fn lemma_each_hits(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    how: Elements,
    u: Value,
    vs: Seq<Value>,
)
    ensures
        hits(e, own, p, how, u, vs) == exists|j: int|
            0 <= j < vs.len() && hits(e, own, p, how, u, seq![#[trigger] vs[j]]),
{
    hide(compare);
    hide(tested_as);
    let t = tested_as(u, how);
    assert forall|x: Value, j: int| 0 <= j < vs.len() implies #[trigger] meets(
        e,
        own,
        p,
        x,
        seq![#[trigger] vs[j]],
    ) == (compare(e, own, p, x, vs[j]) is True) by {
        let alone = seq![vs[j]];
        assert(alone[0] == vs[j]);
        if compare(e, own, p, x, vs[j]) is True {
            assert(compare(e, own, p, x, alone[0]) is True);
        }
    }
    if hits(e, own, p, how, u, vs) {
        if let (Value::List(items), Elements::Any) = (t, how) {
            let i = choose|i: int|
                0 <= i < items.len() && meets(e, own, p, #[trigger] items[i], vs);
            let j = choose|j: int|
                0 <= j < vs.len() && compare(e, own, p, items[i], #[trigger] vs[j]) is True;
            assert(meets(e, own, p, items[i], seq![vs[j]]));
            assert(hits(e, own, p, how, u, seq![vs[j]]));
        } else {
            let j = choose|j: int|
                0 <= j < vs.len() && compare(e, own, p, t, #[trigger] vs[j]) is True;
            assert(meets(e, own, p, t, seq![vs[j]]));
            assert(hits(e, own, p, how, u, seq![vs[j]]));
        }
    }
    if exists|j: int| 0 <= j < vs.len() && hits(e, own, p, how, u, seq![#[trigger] vs[j]]) {
        let j = choose|j: int| 0 <= j < vs.len() && hits(e, own, p, how, u, seq![#[trigger] vs[j]]);
        if let (Value::List(items), Elements::Any) = (t, how) {
            let i = choose|i: int|
                0 <= i < items.len() && meets(e, own, p, #[trigger] items[i], seq![vs[j]]);
            assert(compare(e, own, p, items[i], vs[j]) is True);
            assert(meets(e, own, p, items[i], vs));
        } else {
            assert(compare(e, own, p, t, vs[j]) is True);
            assert(meets(e, own, p, t, vs));
        }
    }
}

// ---- What a draft of such a test says
/// Whether a place has these values of a term and of several others.
spec fn all_worth(
    w: World,
    left: Term,
    values: Seq<Term>,
    at: Scope,
    u: Value,
    vs: Seq<Value>,
) -> bool {
    &&& worth(w, left, at, u)
    &&& vs.len() == values.len()
    &&& forall|j: int| 0 <= j < vs.len() ==> worth(w, #[trigger] values[j], at, vs[j])
}

/// A test holds as the definition says it does.
#[verifier::spinoff_prover]
proof fn lemma_pred_is(w: World, t: means::Test, at: Scope, u: Value, vs: Seq<Value>)
    requires
        gives(w, t.test, at, u),
        t.values.len() == vs.len(),
        forall|j: int| 0 <= j < vs.len() ==> gives(w, #[trigger] t.values[j], at, vs[j]),
    ensures
        tells(w, means::Predicate::Test(t), at, test(w.env, w.module.tokenizers, t, u, vs) is True),
{
    reveal(tells);
    reveal(gives);
    let p = means::Predicate::Test(t);
    let holds = test(w.env, w.module.tokenizers, t, u, vs) is True;
    let n = vs.len();
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(s)
        && (s is True <==> holds)) by {
        lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, t.values, here.part(1));
        lemma_each(n, f);
        assert forall|i: int| 0 <= i < n implies #[trigger] f(i) == Ok::<Value, Stop>(vs[i]) by {
            assert(alike(here.part(1).part(i as nat), at));
            assert(gives(w, t.values[i], at, vs[i]));
        }
        if let Ok(all) = each(n, f) {
            assert forall|i: int| 0 <= i < n implies all[i] == vs[i] by {
                assert(f(i) == Ok::<Value, Stop>(all[i]));
            }
            assert(all =~= vs);
        }
    }
}

/// Such a draft tells what the test says.
#[verifier::spinoff_prover]
proof fn lemma_draft(
    w: World,
    at: Scope,
    base: formal::Json,
    j: Predicate,
    of: Term,
    values: Seq<Term>,
    to: As,
    how: Elements,
    u: Value,
    vs: Seq<Value>,
)
    requires
        compares(base, of.formal(), Op::Eq(None), each_json(values), Truth::False.formal()),
        forall|k: Seq<char>|
            !crate::made::put_later(k) ==> #[trigger] get(j.formal(), k) == get(base, k),
        get(j.formal(), "match"@) is None,
        get(j.formal(), "both_missing"@) is None,
        get(j.formal(), "negated"@) is None,
        get(j.formal(), "elements"@) == match how {
            Elements::Any => None,
            how => Some(how.formal()),
        },
        get(j.formal(), "as"@) == Some(to.formal()),
        all_worth(w, of, values, at, u, vs),
    ensures
        true_when(w, j, at, any_says(w, to, how, u, vs)),
{
    letters!["match" "as" "elements" "negated" "both_missing"];
    reveal(any_says);
    let holds = any_says(w, to, how, u, vs);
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
            Op::Eq(None),
            each_json(values),
            Truth::False.formal(),
            p,
        );
        Truth::False.lemma_reads();
        how.lemma_reads();
        to.lemma_reads();
        Case::Exact.lemma_reads();
        let t = p->Test_0;
        let all = each_json(values)->List_0;
        assert(all.len() == values.len() && t.values.len() == values.len());
        assert forall|k: int| 0 <= k < vs.len() implies gives(
            w,
            #[trigger] t.values[k],
            at,
            vs[k],
        ) by {
            assert(all[k] == values[k].formal());
            assert(says_term(all[k], t.values[k]));
            assert(worth(w, values[k], at, vs[k]));
        }
        assert(opts(t, Sign::Eq, Some(to), how));
        lemma_bare(w.env, w.module.tokenizers, t, Sign::Eq, Some(to), how, u, vs);
        lemma_pred_is(w, t, at, u, vs);
    }
}

} // verus!

/// A test of a value with several others, of which one is enough.
#[verus_spec(r =>
    requires
        how is Any || how is Single,
    ensures
        forall|w: World, at: Scope, u: Value, vs: Seq<Value>| #[trigger] all_worth(w, left, values@, at, u, vs)
            ==> true_when(w, r, at, any_says(w, to, how, u, vs)),
)]
fn beside_any(left: Term, values: Vec<Term>, to: As, how: Elements) -> Predicate {
    proof_decl! { let ghost (tested, given) = (left, values@); }
    let first = Predicate::test(left, Op::Eq(None), values, Truth::False);
    proof_decl! { let ghost base = first.formal(); }
    let second = first.converted(to);
    let r = if matches!(how, Elements::Single) {
        second.elements(how)
    } else {
        second
    };
    proof! {
        letters!["match" "as" "elements" "negated" "both_missing"];
        lemma_plain_options(base, tested.formal(), Op::Eq(None), each_json(given), Truth::False.formal());
        assert forall|w: World, at: Scope, u: Value, vs: Seq<Value>| #[trigger] all_worth(w, tested, given, at, u, vs)
            implies true_when(w, r, at, any_says(w, to, how, u, vs)) by {
            lemma_draft(w, at, base, r, tested, given, to, how, u, vs);
        }
    }
    r
}

verus! {

// ---- What the meaning says of `IN`
/// Whether a value and several others are what the meaning's `a` and `bs` are.
pub(in crate::spl) open spec fn told_among(
    tested: Val,
    values: Seq<Val>,
    w: World,
    at: Scope,
    a: Meant,
    bs: Seq<Meant>,
) -> bool {
    &&& told_val(tested, w, at, a)
    &&& bs.len() == values.len()
    &&& forall|j: int| 0 <= j < bs.len() ==> told_val(#[trigger] values[j], w, at, bs[j])
}

/// Whether `=` holds with one of the values.
pub(in crate::spl) open spec fn is_among(a: Meant, bs: Seq<Meant>) -> bool {
    exists|j: int| 0 <= j < bs.len() && compare_holds(Sign::Eq, a, #[trigger] bs[j])
}

/// Whether one test can compare a value with another, among several that ask the same.
spec fn joins(ask: Ask, tested: Val, value: Val) -> bool {
    &&& !value.list
    &&& asked_by(tested, value) == ask
    &&& is_plain(Sign::Eq, tested, value)
}

/// The elements that such a test asks for: a list beside a number leaves it undecided.
spec fn elements_of(ask: Ask) -> Elements {
    if ask is Numbers {
        Elements::Single
    } else {
        Elements::Any
    }
}

/// Such a comparison holds as the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_one_joins(ask: Ask, tested: Val, value: Val, w: World, at: Scope, a: Meant, b: Meant)
    requires
        ask is Texts || ask is Numbers,
        joins(ask, tested, value),
        told_both(tested, value, w, at, a, b),
    ensures
        says_of(w, Sign::Eq, Some(converts(ask)), elements_of(ask), side(a), side(b))
            == compare_holds(Sign::Eq, a, b),
        !(side(b) is List),
{
    lemma_side(value, w, at, b);
    lemma_no_list(tested, w, at, a);
    lemma_no_list(value, w, at, b);
    if ask is Texts && a.v is List {
        lemma_says_text(Sign::Eq, tested, value, w, at, a, b);
    } else if ask is Texts && tested.list {
        lemma_says_single(Sign::Eq, Elements::Any, tested, value, w, at, a, b);
    } else {
        lemma_says_plain(Sign::Eq, elements_of(ask), tested, value, w, at, a, b);
    }
}

/// So one test of several says what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_together(
    ask: Ask,
    tested: Val,
    values: Seq<Val>,
    w: World,
    at: Scope,
    a: Meant,
    bs: Seq<Meant>,
)
    requires
        ask is Texts || ask is Numbers,
        forall|j: int| 0 <= j < values.len() ==> joins(ask, tested, #[trigger] values[j]),
        told_among(tested, values, w, at, a, bs),
    ensures
        any_says(w, converts(ask), elements_of(ask), side(a), bs.map_values(|b: Meant| side(b)))
            == is_among(a, bs),
{
    let vs = bs.map_values(|b: Meant| side(b));
    assert forall|j: int| 0 <= j < bs.len() implies says_of(
        w,
        Sign::Eq,
        Some(converts(ask)),
        elements_of(ask),
        side(a),
        vs[j],
    ) == compare_holds(Sign::Eq, a, #[trigger] bs[j]) && !(vs[j] is List) by {
        assert(told_val(values[j], w, at, bs[j]));
        lemma_one_joins(ask, tested, values[j], w, at, a, bs[j]);
    }
    assert forall|j: int| 0 <= j < vs.len() implies !((#[trigger] vs[j]) is List) by {
        // Names the comparison, which is what the fact above is found by.
        assert(compare_holds(Sign::Eq, a, bs[j]) || true);
    }
    lemma_any_says(w, converts(ask), elements_of(ask), side(a), vs);
    if is_among(a, bs) {
        let j = choose|j: int| 0 <= j < bs.len() && compare_holds(Sign::Eq, a, #[trigger] bs[j]);
        assert(says_of(w, Sign::Eq, Some(converts(ask)), elements_of(ask), side(a), vs[j]));
    }
    if any_says(w, converts(ask), elements_of(ask), side(a), vs) {
        let j = choose|j: int|
            0 <= j < vs.len() && says_of(
                w,
                Sign::Eq,
                Some(converts(ask)),
                elements_of(ask),
                side(a),
                #[trigger] vs[j],
            );
        assert(compare_holds(Sign::Eq, a, bs[j]));
    }
}

} // verus!

/// Whether all of the values ask for the same, so that one test has them.
#[verus_spec(r =>
    ensures
        r ==> forall|j: int| 0 <= j < values@.len() ==> joins(ask, *tested, #[trigger] values@[j]),
)]
fn all_ask(ask: Ask, tested: &Val, values: &[Val]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            forall|j: int| 0 <= j < i ==> joins(ask, *tested, #[trigger] values@[j]),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        let one = &values[i];
        let same = matches!(
            (ask, asks(tested, one)),
            (Ask::Texts, Ask::Texts) | (Ask::Numbers, Ask::Numbers)
        );
        if one.list || !same || !plainly_asked(Sign::Eq, tested, one) {
            return false;
        }
        i += 1;
    }
    true
}

/// What they ask as most rows have them, where only a row says how a value of it compares with
/// any of them and they are of one type: texts, or numbers.
#[verus_spec(r =>
    ensures
        r matches Some(ask) ==> ask is Texts || ask is Numbers,
)]
fn asked_by_most(tested: &Val, values: &[Val]) -> Option<Ask> {
    let first = values.first()?;
    if first.list || plainly_asked(Sign::Eq, tested, first) {
        return None;
    }
    let texts = first.only_text();
    if !texts && (tested.only_text() || !first.only_number()) {
        return None;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(decreases values@.len() - i))]
    while i < values.len() {
        let one = &values[i];
        if one.list
            || !(if texts {
                one.only_text()
            } else {
                one.only_number()
            })
        {
            return None;
        }
        i += 1;
    }
    Some(if texts { Ask::Texts } else { Ask::Numbers })
}

/// One test of a value with all of them. It says what the meaning says where the types of all
/// ask for the same.
#[verus_spec(r =>
    requires
        ask is Texts || ask is Numbers,
    ensures
        (forall|j: int| 0 <= j < values@.len() ==> joins(ask, *tested, #[trigger] values@[j]))
            ==> forall|w: World, at: Scope, a: Meant, bs: Seq<Meant>| #[trigger] told_among(*tested, values@, w, at, a, bs)
            ==> true_when(w, r, at, is_among(a, bs)),
)]
fn together(ask: Ask, tested: &Val, values: &[Val]) -> Predicate {
    let mut terms: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= values@.len(),
            terms@.len() == i,
            forall|w: World, at: Scope, v: Value, j: int| 0 <= j < i && worth(w, values@[j].term, at, v)
                ==> #[trigger] worth(w, terms@[j], at, super::as_tested(values@[j].kind, v)),
        decreases values@.len() - i,
    ))]
    while i < values.len() {
        let one = values[i].plain();
        proof_decl! { let ghost before = terms@; }
        terms.push(one);
        proof! {
            assert forall|w: World, at: Scope, v: Value, j: int| 0 <= j < i + 1 && worth(w, values@[j].term, at, v)
                implies #[trigger] worth(w, terms@[j], at, super::as_tested(values@[j].kind, v)) by {
                if j < i {
                    assert(terms@[j] == before[j]);
                }
            }
        }
        i += 1;
    }
    proof_decl! { let ghost given = terms@; }
    let left = tested.plain();
    proof_decl! { let ghost own = left; }
    let (to, how) = if matches!(ask, Ask::Numbers) {
        (As::Number, Elements::Single)
    } else {
        (As::Str, Elements::Any)
    };
    let r = beside_any(left, terms, to, how);
    proof! {
        if forall|j: int| 0 <= j < values@.len() ==> joins(ask, *tested, #[trigger] values@[j]) {
        assert forall|w: World, at: Scope, a: Meant, bs: Seq<Meant>| #[trigger] told_among(*tested, values@, w, at, a, bs)
            implies true_when(w, r, at, is_among(a, bs)) by {
            let vs = bs.map_values(|b: Meant| side(b));
            lemma_side(*tested, w, at, a);
            assert forall|j: int| 0 <= j < vs.len() implies worth(w, #[trigger] given[j], at, vs[j]) by {
                assert(told_val(values@[j], w, at, bs[j]));
                lemma_side(values@[j], w, at, bs[j]);
                assert(worth(w, given[j], at, super::as_tested(values@[j].kind, bs[j].v)));
            }
            assert(all_worth(w, own, given, at, side(a), vs));
            lemma_together(ask, *tested, values@, w, at, a, bs);
        }
        }
    }
    r
}

#[verus_verify]
impl Lowering<'_> {
    /// `x IN (a, b)`, which is `x=a OR x=b`: one test where the types of the value and of the
    /// list settle one way to compare them all, or most rows do; else a comparison for each.
    #[verus_spec(r =>
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> forall|w: World, at: Scope, a: Meant, bs: Seq<Meant>|
                #[trigger] told_among(*tested, values@, w, at, a, bs) ==> true_when(w, r, at, is_among(a, bs)),
    )]
    pub(super) fn one_of(&mut self, place: ByteSpan, tested: &Val, values: &[Val]) -> Predicate {
        proof! { old(self).lemma_aside_self(); }
        if all_ask(Ask::Texts, tested, values) {
            return together(Ask::Texts, tested, values);
        }
        if all_ask(Ask::Numbers, tested, values) {
            return together(Ask::Numbers, tested, values);
        }
        if let Some(ask) = asked_by_most(tested, values) {
            self.guess(place);
            return together(ask, tested, values);
        }
        let mut parts: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values@.len(),
                parts@.len() == i,
                self.stays_but_aside(*old(self)),
                cut_free(*self, *old(self)) ==> forall|w: World, at: Scope, a: Meant, b: Meant, j: int|
                    0 <= j < i && told_both(*tested, values@[j], w, at, a, b)
                        ==> #[trigger] true_when(w, parts@[j], at, #[trigger] compare_holds(Sign::Eq, a, b)),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            proof_decl! { let ghost (before, was) = (*self, parts@); }
            let one = self.compare(place, Sign::Eq, tested, &values[i]);
            parts.push(one);
            proof! {
                self.lemma_aside_trans(before, *old(self));
                if cut_free(*self, *old(self)) {
                    lemma_cut_free_chain(*old(self), before, *self);
                    assert forall|w: World, at: Scope, a: Meant, b: Meant, j: int|
                        0 <= j < i + 1 && told_both(*tested, values@[j], w, at, a, b)
                        implies #[trigger] true_when(w, parts@[j], at, #[trigger] compare_holds(Sign::Eq, a, b)) by {
                        if j < i {
                            assert(parts@[j] == was[j]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost each = parts@; }
        let r = Predicate::some_of(parts);
        proof! {
            if cut_free(*self, *old(self)) {
                assert forall|w: World, at: Scope, a: Meant, bs: Seq<Meant>|
                    #[trigger] told_among(*tested, values@, w, at, a, bs) implies true_when(w, r, at, is_among(a, bs)) by {
                    let hold = bs.map_values(|b: Meant| compare_holds(Sign::Eq, a, b));
                    assert forall|j: int| 0 <= j < each.len() implies true_when(w, #[trigger] each[j], at, hold[j]) by {
                        assert(told_both(*tested, values@[j], w, at, a, bs[j]));
                        assert(true_when(w, each[j], at, compare_holds(Sign::Eq, a, bs[j])));
                    }
                    lemma_some_parts(w, at, r, each, hold);
                    lemma_same_among(a, bs, hold);
                }
            }
        }
        r
    }
}

verus! {

/// One of the comparisons holds where the value is among them.
proof fn lemma_same_among(a: Meant, bs: Seq<Meant>, hold: Seq<bool>)
    requires
        hold == bs.map_values(|b: Meant| compare_holds(Sign::Eq, a, b)),
    ensures
        is_among(a, bs) == exists|i: int| 0 <= i < hold.len() && hold[i],
{
    if is_among(a, bs) {
        let j = choose|j: int| 0 <= j < bs.len() && compare_holds(Sign::Eq, a, #[trigger] bs[j]);
        assert(hold[j]);
    }
    if exists|i: int| 0 <= i < hold.len() && hold[i] {
        let i = choose|i: int| 0 <= i < hold.len() && hold[i];
        assert(compare_holds(Sign::Eq, a, bs[i]));
    }
}

} // verus!
