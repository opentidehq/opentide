//! A test: one value with several others (specs/mir.md, "Predicates").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{self as formal, compared_with, tested_as};
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, any, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Means, one as formal_one};
use opentide_semantics::words::{Elements, Quantor};

use crate::budget::{Budget, DEFAULT_BUDGET};
use crate::compared::{Comparison, compare_ready, ready};
#[cfg(verus_keep_ghost)]
use crate::compared::{is_of, is_ready};
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::is_unanswered;
use crate::keyed::{again, one};
use crate::members::ones;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{value_of, values_of};

/// How a test compares, its options taken.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Testing<'a> {
    /// How one value compares with one other.
    pub by: Comparison<'a>,
    /// How many of the values must match.
    pub matches: Quantor,
    /// What a tested list does.
    pub elements: Elements,
    /// Whether the operator is written negated.
    pub negated: bool,
    /// The test's value when the comparison is undecided.
    pub missing: Truth,
    /// The same, when both sides are missing.
    pub both_missing: Truth,
}

verus! {

/// Whether these are the options of a test in an environment.
pub open spec fn is_test(of: Testing<'_>, e: Env, own: Map<Text, Text>, p: means::Test) -> bool {
    &&& is_of(of.by, e, own, p)
    &&& of.matches == taken(e, p.matches)
    &&& of.elements == taken(e, p.elements)
    &&& of.negated == taken(e, p.negated)
    &&& of.missing == taken(e, p.missing)
    &&& of.both_missing == taken(e, p.both_missing)
}

/// Several truth values as one: `any` of them or `all`.
pub open spec fn together(how: Quantor, of: Seq<Truth>) -> Truth {
    if how is Any {
        any(of)
    } else {
        all(of)
    }
}

/// Each comparison of one value with several others.
#[verifier::opaque]
pub open spec fn each(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    t: Means,
    against: Seq<Means>,
) -> Seq<Truth> {
    against.map_values(|v: Means| formal::compare(e, own, p, t, v))
}

/// With one more.
proof fn lemma_together(how: Quantor, of: Seq<Truth>, last: Truth)
    ensures
        together(how, of.push(last)) == together(how, seq![together(how, of), last]),
        together(how, Seq::empty()) == if how is Any {
            Truth::False
        } else {
            Truth::True
        },
{
    let more = of.push(last);
    assert(more[of.len() as int] == last);
    assert forall|t: Truth| more.contains(t) == (of.contains(t) || t == last) by {
        if of.contains(t) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == t;
            assert(more[i] == t);
        }
    }
    let two = seq![together(how, of), last];
    assert(two[0] == together(how, of) && two[1] == last);
    assert forall|t: Truth| two.contains(t) == (t == together(how, of) || t == last) by {}
}

} // verus!

/// Two truth values as one.
#[verus_spec(r =>
    ensures
        r == together(how, seq![a, b]),
)]
fn two(how: Quantor, a: Truth, b: Truth) -> Truth {
    proof! {
        let of = seq![a, b];
        assert(of[0] == a && of[1] == b);
        assert forall|t: Truth| of.contains(t) == (t == a || t == b) by {}
    }
    match how {
        Quantor::Any => match (a, b) {
            (Truth::True, _) | (_, Truth::True) => Truth::True,
            (Truth::Unknown, _) | (_, Truth::Unknown) => Truth::Unknown,
            _ => Truth::False,
        },
        Quantor::All => match (a, b) {
            (Truth::False, _) | (_, Truth::False) => Truth::False,
            (Truth::Unknown, _) | (_, Truth::Unknown) => Truth::Unknown,
            _ => Truth::True,
        },
    }
}

/// What nothing gives.
#[verus_spec(r =>
    ensures
        r == together(how, Seq::empty()),
)]
fn none(how: Quantor) -> Truth {
    proof! { lemma_together(how, Seq::empty(), Truth::True); }
    match how {
        Quantor::Any => Truth::False,
        Quantor::All => Truth::True,
    }
}

verus! {

/// One more value compared.
proof fn lemma_one_more(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    t: Means,
    all: Seq<Means>,
    i: int,
    how: Quantor,
)
    requires
        0 <= i < all.len(),
    ensures
        together(how, each(e, own, p, t, all.take(i + 1))) == together(
            how,
            seq![
                together(how, each(e, own, p, t, all.take(i))),
                formal::compare(e, own, p, t, all[i]),
            ],
        ),
{
    hide(formal::compare);
    reveal(each);
    let some = each(e, own, p, t, all.take(i));
    let here = formal::compare(e, own, p, t, all[i]);
    assert(each(e, own, p, t, all.take(i + 1)) =~= some.push(here));
    lemma_together(how, some, here);
}

} // verus!

/// One value with several others.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_of(by, e, own, p) ==> r == together(how, #[trigger] each(
                    e, own, p, value_of(*tested), values_of(*against))),
            Err(why) => is_unanswered(why),
        },
)]
fn matching(
    by: Comparison<'_>,
    how: Quantor,
    tested: &Value,
    against: &Vec<Value>,
    budget: &Budget,
) -> Result<Truth, Ended> {
    let folded = ready(by, tested);
    let mut out = none(how);
    let mut i: usize = 0;
    proof_decl! {
        let ghost t = value_of(*tested);
        let ghost all = values_of(*against);
    }
    proof! {
        assert forall|e: Env, own: Map<Text, Text>, p: means::Test| #[trigger] each(
            e, own, p, t, all.take(0)) == Seq::<Truth>::empty() by {
            reveal(each);
            assert(each(e, own, p, t, all.take(0)) =~= Seq::<Truth>::empty());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= against@.len(),
            folded matches Some(f) ==> is_ready(by, value_of(*tested), f@),
            t == value_of(*tested),
            all == values_of(*against),
            forall|e: Env, own: Map<Text, Text>, p: means::Test| #[trigger] is_of(by, e, own, p)
                ==> out == together(how, #[trigger] each(e, own, p, t, all.take(i as int))),
        decreases against@.len() - i,
    ))]
    while i < against.len() {
        let here = compare_ready(by, &folded, tested, &against[i], budget)?;
        proof_decl! { let ghost was = out; }
        out = two(how, out, here);
        proof! {
            assert forall|e: Env, own: Map<Text, Text>, p: means::Test| #[trigger] is_of(
                by, e, own, p) implies out == together(how, #[trigger] each(
                    e, own, p, t, all.take(i + 1))) by {
                assert(here == formal::compare(e, own, p, t, all[i as int]));
                assert(was == together(how, each(e, own, p, t, all.take(i as int))));
                lemma_one_more(e, own, p, t, all, i as int, how);
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Ok(out)
}

verus! {

/// What one of a test's values stands for.
pub open spec fn stands_for(v: Means, how: Elements) -> Seq<Means> {
    match (formal_one(v), how) {
        (v, Elements::Whole) => seq![v],
        (Means::List(items), _) => if items.len() == 0 {
            seq![Means::List(items)]
        } else if how is Single {
            seq![Means::Missing]
        } else {
            items.map_values(|v: Means| formal_one(v))
        },
        (v, _) => seq![v],
    }
}

/// With one more of them.
proof fn lemma_compared_with(of: Seq<Means>, last: Means, how: Elements)
    ensures
        compared_with(of.push(last), how) == compared_with(of, how) + stands_for(last, how),
        compared_with(Seq::empty(), how) == Seq::<Means>::empty(),
{
    let single = |v: Means|
        match formal_one(v) {
            Means::List(items) => if items.len() == 0 {
                Means::List(items)
            } else {
                Means::Missing
            },
            v => v,
        };
    let whole = |v: Means| formal_one(v);
    let spread = |v: Means|
        match formal_one(v) {
            Means::List(items) => if items.len() == 0 {
                seq![Means::List(items)]
            } else {
                items.map_values(|v: Means| formal_one(v))
            },
            v => seq![v],
        };
    assert(of.push(last).map_values(whole) =~= of.map_values(whole).push(whole(last)));
    assert(of.push(last).map_values(single) =~= of.map_values(single).push(single(last)));
    assert(of.push(last).map_values(spread) =~= of.map_values(spread).push(spread(last)));
    of.map_values(spread).lemma_flatten_push(spread(last));
    assert(Seq::<Means>::empty().map_values(spread) =~= Seq::empty());
    assert(compared_with(Seq::empty(), how) =~= Seq::<Means>::empty());
    assert(compared_with(of.push(last), how) =~= compared_with(of, how) + stands_for(last, how));
}

} // verus!

/// Puts several values behind others.
#[verus_spec(
    ensures
        values_of(*final(all)) == values_of(*old(all)) + values_of(*more),
)]
fn append(all: &mut Vec<Value>, more: &Vec<Value>) {
    let mut i: usize = 0;
    proof! { assert(values_of(*all) =~= values_of(*all) + values_of(*more).take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= more@.len(),
            values_of(*all) == values_of(*old(all)) + values_of(*more).take(i as int),
        decreases more@.len() - i,
    ))]
    while i < more.len() {
        push(all, again(&more[i]));
        i += 1;
        proof! {
            assert(values_of(*all) =~= values_of(*old(all)) + values_of(*more).take(i as int));
        }
    }
    proof! { assert(values_of(*more).take(i as int) =~= values_of(*more)); }
}

/// Puts one value behind others.
#[verus_spec(
    ensures
        values_of(*final(all)) == values_of(*old(all)).push(value_of(last)),
)]
fn push(all: &mut Vec<Value>, last: Value) {
    all.push(last);
    proof! { assert(values_of(*all) =~= values_of(*old(all)).push(value_of(last))); }
}

/// What a test compares with: "a list among `values` stands for its elements,
/// except that it too is `missing` under `single` and one value under
/// `whole`". An empty list stays one.
#[verus_spec(r =>
    ensures
        values_of(r) == compared_with(values_of(*of), how),
)]
fn spread(of: &Vec<Value>, how: Elements) -> Vec<Value> {
    if matches!(how, Elements::Whole) {
        return ones(of);
    }
    let mut all: Vec<Value> = Vec::new();
    let mut i: usize = 0;
    proof_decl! { let ghost given = values_of(*of); }
    proof! {
        lemma_compared_with(Seq::empty(), Means::Missing, how);
        assert(given.take(0) =~= Seq::empty());
        assert(values_of(all) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            given == values_of(*of),
            !(how is Whole),
            values_of(all) == compared_with(given.take(i as int), how),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            assert(given.take(i + 1) =~= given.take(i as int).push(given[i as int]));
            lemma_compared_with(given.take(i as int), given[i as int], how);
        }
        proof_decl! { let ghost was = values_of(all); }
        match (one(&of[i]), how) {
            (Value::List(items), _) => {
                proof! { assert(values_of(*items).len() == items@.len()); }
                if items.is_empty() {
                    let empty: Vec<Value> = Vec::new();
                    proof! { assert(values_of(empty) =~= values_of(*items)); }
                    push(&mut all, Value::List(empty));
                } else if matches!(how, Elements::Single) {
                    push(&mut all, Value::Missing);
                } else {
                    append(&mut all, &ones(items));
                }
            }
            (v, _) => push(&mut all, again(v)),
        }
        proof! { assert(values_of(all) =~= was + stands_for(given[i as int], how)); }
        i += 1;
    }
    proof! { assert(given.take(i as int) =~= given); }
    all
}

/// Whether one of some values is missing.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < values_of(*of).len() && (#[trigger] values_of(*of)[i])
            is Missing,
)]
fn has_missing(of: &Vec<Value>) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] values_of(*of)[k]) is Missing),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { assert(values_of(*of)[i as int] == value_of(of@[i as int])); }
        if matches!(of[i], Value::Missing) {
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// What each element of a tested list gives.
#[verifier::opaque]
pub open spec fn by_element(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    how: Quantor,
    items: Seq<Means>,
    against: Seq<Means>,
) -> Seq<Truth> {
    items.map_values(|t: Means| together(how, each(e, own, p, t, against)))
}

} // verus!

/// Each element of a list with several other values, and what they give
/// together.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_of(by, e, own, p) ==> r == together(over, #[trigger] by_element(
                    e, own, p, how, values_of(*items), values_of(*against))),
            Err(why) => is_unanswered(why),
        },
)]
fn elements(
    by: Comparison<'_>,
    how: Quantor,
    over: Quantor,
    items: &Vec<Value>,
    against: &Vec<Value>,
    budget: &Budget,
) -> Result<Truth, Ended> {
    let mut out = none(over);
    let mut i: usize = 0;
    proof_decl! {
        let ghost tested = values_of(*items);
        let ghost with = values_of(*against);
    }
    proof! {
        assert forall|e: Env, own: Map<Text, Text>, p: means::Test| #[trigger] by_element(
            e, own, p, how, tested.take(0), with) == Seq::<Truth>::empty() by {
            reveal(by_element);
            assert(by_element(e, own, p, how, tested.take(0), with) =~= Seq::<Truth>::empty());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            tested == values_of(*items),
            with == values_of(*against),
            forall|e: Env, own: Map<Text, Text>, p: means::Test| #[trigger] is_of(by, e, own, p)
                ==> out == together(over, #[trigger] by_element(
                    e, own, p, how, tested.take(i as int), with)),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        let here = matching(by, how, &items[i], against, budget)?;
        out = two(over, out, here);
        proof! {
            assert forall|e: Env, own: Map<Text, Text>, p: means::Test| #[trigger] is_of(
                by, e, own, p) implies out == together(over, #[trigger] by_element(
                    e, own, p, how, tested.take(i + 1), with)) by {
                reveal(by_element);
                let some = by_element(e, own, p, how, tested.take(i as int), with);
                assert(here == together(how, each(e, own, p, tested[i as int], with)));
                assert(by_element(e, own, p, how, tested.take(i + 1), with) =~= some.push(here));
                lemma_together(over, some, here);
            }
        }
        i += 1;
    }
    proof! { assert(tested.take(i as int) =~= tested); }
    Ok(out)
}

verus! {

/// What the comparisons of a test give, before its options for an undecided
/// one and for a negated operator.
#[verifier::opaque]
pub open spec fn compared(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    tested: Means,
    against: Seq<Means>,
) -> Truth {
    let (how, matches) = (taken(e, p.elements), taken(e, p.matches));
    match (tested, how) {
        _ if against.len() == 0 => together(matches, each(e, own, p, tested, against)),
        (Means::List(items), Elements::Any) if items.len() > 0 => any(
            by_element(e, own, p, matches, items, against),
        ),
        (Means::List(items), Elements::All) if items.len() > 0 => all(
            by_element(e, own, p, matches, items, against),
        ),
        (Means::List(_), Elements::Any | Elements::All) => Truth::Unknown,
        _ => together(matches, each(e, own, p, tested, against)),
    }
}

/// A test's value is made of it.
proof fn lemma_test(e: Env, own: Map<Text, Text>, p: means::Test, tested: Means, values: Seq<Means>)
    ensures
        formal::test(e, own, p, tested, values) == {
            let against = compared_with(values, taken(e, p.elements));
            let tested = tested_as(tested, taken(e, p.elements));
            let out = compared(e, own, p, tested, against);
            if tested is Missing && exists|i: int|
                0 <= i < against.len() && (#[trigger] against[i]) is Missing {
                taken(e, p.both_missing)
            } else if out is Unknown {
                taken(e, p.missing)
            } else if taken(e, p.negated) {
                not(out)
            } else {
                out
            }
        },
{
    reveal(formal::test);
    reveal(each);
    reveal(by_element);
    reveal(compared);
    let against = compared_with(values, taken(e, p.elements));
    let matching = |t: Means|
        {
            let each = against.map_values(|v: Means| formal::compare(e, own, p, t, v));
            if taken(e, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert forall|t: Means| #[trigger]
        matching(t) == together(taken(e, p.matches), each(e, own, p, t, against)) by {}
    if let Means::List(items) = tested_as(tested, taken(e, p.elements)) {
        assert(items.map_values(matching) =~= by_element(
            e,
            own,
            p,
            taken(e, p.matches),
            items,
            against,
        ));
    }
}

} // verus!

/// What the comparisons of a test give.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_test(of, e, own, p) ==> r == #[trigger] compared(
                    e, own, p, value_of(*tested), values_of(*against)),
            Err(why) => is_unanswered(why),
        },
)]
fn outcome(
    of: Testing<'_>,
    tested: &Value,
    against: &Vec<Value>,
    budget: &Budget,
) -> Result<Truth, Ended> {
    proof! {
        reveal(compared);
        assert(values_of(*against).len() == against@.len());
    }
    // "With none, there is nothing to compare."
    if against.is_empty() {
        return matching(of.by, of.matches, tested, against, budget);
    }
    match (tested, of.elements) {
        (Value::List(items), Elements::Any | Elements::All) => {
            proof! { assert(values_of(*items).len() == items@.len()); }
            if items.is_empty() {
                return Ok(Truth::Unknown);
            }
            let over = if matches!(of.elements, Elements::Any) {
                Quantor::Any
            } else {
                Quantor::All
            };
            elements(of.by, of.matches, over, items, against, budget)
        }
        _ => matching(of.by, of.matches, tested, against, budget),
    }
}

/// A test's value.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_test(of, e, own, p) ==> r == #[trigger] formal::test(
                    e, own, p, value_of(*tested), values_of(*values)),
            Err(why) => is_unanswered(why),
        },
)]
pub(crate) fn test_within(
    of: Testing<'_>,
    tested: &Value,
    values: &Vec<Value>,
    budget: &Budget,
) -> Result<Truth, Ended> {
    proof! {
        assert forall|e: Env, own: Map<Text, Text>, p: means::Test| true implies
            #[trigger] formal::test(e, own, p, value_of(*tested), values_of(*values)) == {
                let against = compared_with(values_of(*values), taken(e, p.elements));
                let tested = tested_as(value_of(*tested), taken(e, p.elements));
                let out = compared(e, own, p, tested, against);
                if tested is Missing && exists|i: int|
                    0 <= i < against.len() && (#[trigger] against[i]) is Missing {
                    taken(e, p.both_missing)
                } else if out is Unknown {
                    taken(e, p.missing)
                } else if taken(e, p.negated) {
                    not(out)
                } else {
                    out
                }
            } by {
            lemma_test(e, own, p, value_of(*tested), values_of(*values));
        }
    }
    let none = Value::Missing;
    let tested = match (one(tested), of.elements) {
        (Value::List(items), Elements::Single) => {
            proof! { assert(values_of(*items).len() == items@.len()); }
            // "A list of several that counts as `missing` under `single` is."
            if items.is_empty() { one(tested) } else { &none }
        }
        (tested, _) => tested,
    };
    let against = spread(values, of.elements);
    if matches!(tested, Value::Missing) && has_missing(&against) {
        return Ok(of.both_missing);
    }
    let out = outcome(of, tested, &against, budget)?;
    Ok(match (out, of.negated) {
        (Truth::Unknown, _) => of.missing,
        (Truth::True, true) => Truth::False,
        (Truth::False, true) => Truth::True,
        (out, false) => out,
    })
}

/// The same, with the steps of one evaluation. It fails for a regular
/// expression that is not read, or that takes more steps.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|e: Env, own: Map<Text, Text>, p: means::Test|
                #[trigger] is_test(of, e, own, p) ==> r == #[trigger] formal::test(
                    e, own, p, value_of(*tested), values_of(*values)),
            Err(why) => is_unanswered(why),
        },
)]
pub fn test(of: Testing<'_>, tested: &Value, values: &Vec<Value>) -> Result<Truth, Ended> {
    test_within(of, tested, values, &Budget::new(DEFAULT_BUDGET))
}
