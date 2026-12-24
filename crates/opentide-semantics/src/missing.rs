//! A test's **missing outcome in place** (specs/mir.md, "Three readings"):
//! "what happens to the row when the tested value is missing".

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::meaning::{World, over_elements, pred, preds, term, terms};
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::part::parts;
use crate::part::{At, Part, Way};
#[cfg(verus_keep_ghost)]
use crate::test::{compare, compared_with, test};
use crate::truth::Truth;
#[cfg(verus_keep_ghost)]
use crate::truth::{all, any, not, settle};
use crate::value::*;
use crate::words::*;

verus! {

/// What happens to the row.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InPlace {
    /// "`true` keeps the row."
    Stays,
    /// "`false` or `unknown` drops it."
    Goes,
    /// "When it depends on other tests, it is neither."
    Depends,
}

/// Whether an option may have a value: the one written, or a candidate, or any
/// where nothing says.
pub open spec fn may_take<T>(c: Choice<T>, v: T) -> bool {
    match c {
        Choice::Set(own) => v == own,
        Choice::Open(open) => match open.candidates {
            Some(of) => of.len() == 0 || exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == v,
            None => true,
        },
    }
}

/// Whether some values may be those of some terms: a constant is known.
pub open spec fn could_be(of: Seq<Term>, values: Seq<Value>) -> bool {
    &&& values.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]) matches Term::Const(v) ==> values[i] == v)
}

/// Whether one of some values is missing to a test.
pub open spec fn one_misses(values: Seq<Value>, how: Elements) -> bool {
    exists|i: int|
        0 <= i < compared_with(values, how).len() && (#[trigger] compared_with(
            values,
            how,
        )[i]) is Missing
}

/// "Any" of no comparison is false, and "all" is true; and the other way round
/// where the test is negated.
pub open spec fn of_none(q: Quantor, negated: bool) -> Truth {
    if (q is All) != negated {
        Truth::True
    } else {
        Truth::False
    }
}

/// Whether a test may give this when its tested value is missing and these are
/// what it compares with: its `missing`; its `both_missing` when one of them is
/// missing too; and with none, what it says of none.
pub open spec fn leaves(p: Test, how: Elements, values: Seq<Value>, t: Truth) -> bool {
    if one_misses(values, how) {
        may_take(p.both_missing, t)
    } else if values.len() == 0 {
        exists|q: Quantor, negated: bool|
            may_take(p.matches, q) && may_take(p.negated, negated) && t == #[trigger] of_none(
                q,
                negated,
            )
    } else {
        may_take(p.missing, t)
    }
}

/// Whether a test may give this when its tested value is missing.
pub open spec fn when_missing(p: Test, t: Truth) -> bool {
    exists|how: Elements, values: Seq<Value>|
        may_take(p.elements, how) && could_be(p.values, values) && #[trigger] leaves(
            p,
            how,
            values,
            t,
        )
}

/// The rest of a way into the part with a number, when it goes there.
pub open spec fn beneath(hit: Option<Way>, i: nat) -> Option<Way> {
    match hit {
        Some(way) => if way.len() > 0 && way[0] == i {
            Some(way.skip(1))
        } else {
            None
        },
        None => None,
    }
}

/// Any list of outcomes.
pub open spec fn outcomes(said: Seq<Truth>) -> bool {
    true
}

/// Whether each outcome is one that is allowed, and, when `marked`, one of them
/// is one that `the_one` allows.
pub open spec fn one_of(
    said: Seq<Truth>,
    the_one: spec_fn(Truth) -> bool,
    marked: bool,
    each: spec_fn(Truth) -> bool,
) -> bool {
    if marked {
        exists|k: int|
            0 <= k < said.len() && the_one(#[trigger] said[k]) && forall|i: int|
                0 <= i < said.len() && i != k ==> each(#[trigger] said[i])
    } else {
        forall|i: int| 0 <= i < said.len() ==> each(#[trigger] said[i])
    }
}

/// Whether a predicate may give this, whatever the outcome of its tests, when
/// the value tested at a way is missing. Each test and each open value is taken
/// to be free of the others.
pub open spec fn may(p: Predicate, hit: Option<Way>, t: Truth) -> bool
    decreases p,
{
    match p {
        Predicate::All(of) => exists|said: Seq<Truth>| #[trigger]
            outcomes(said) && said.len() == of.len() && t == all(said) && forall|i: int|
                0 <= i < of.len() ==> may(#[trigger] of[i], beneath(hit, i as nat), said[i]),
        Predicate::Any(of) => exists|said: Seq<Truth>| #[trigger]
            outcomes(said) && said.len() == of.len() && t == any(said) && forall|i: int|
                0 <= i < of.len() ==> may(#[trigger] of[i], beneath(hit, i as nat), said[i]),
        Predicate::Not(p) => may(*p, beneath(hit, 0), not(t)),
        // "False when p is unknown, else p."
        Predicate::Settle(p) => match t {
            Truth::True => may(*p, beneath(hit, 0), Truth::True),
            Truth::False => may(*p, beneath(hit, 0), Truth::False) || may(
                *p,
                beneath(hit, 0),
                Truth::Unknown,
            ),
            Truth::Unknown => false,
        },
        Predicate::Lit(own) => t == own,
        // "Never unknown."
        Predicate::Present(..) => !(t is Unknown),
        Predicate::Truth(_) => true,
        Predicate::Some(_, _, p) => {
            ||| beneath(hit, 1) is None && t is Unknown
            ||| exists|said: Seq<Truth>| #[trigger]
                outcomes(said) && t == any(said) && one_of(
                    said,
                    |t: Truth| may(*p, beneath(hit, 1), t),
                    beneath(hit, 1) is Some,
                    |t: Truth| may(*p, None, t),
                )
        },
        Predicate::Every(_, _, p) => {
            ||| beneath(hit, 1) is None && t is Unknown
            ||| exists|said: Seq<Truth>| #[trigger]
                outcomes(said) && t == all(said) && one_of(
                    said,
                    |t: Truth| may(*p, beneath(hit, 1), t),
                    beneath(hit, 1) is Some,
                    |t: Truth| may(*p, None, t),
                )
        },
        Predicate::Test(p) => match hit {
            Some(way) => way.len() == 0 ==> when_missing(p, t),
            None => true,
        },
        Predicate::Open(open) => match open.candidates {
            Some(of) => {
                ||| of.len() == 0 && t is Unknown
                ||| exists|i: int|
                    0 <= i < of.len() && may(#[trigger] of[i], beneath(hit, i as nat), t)
            },
            None => true,
        },
    }
}

/// Whether a way leads through predicates alone to a test.
pub open spec fn hits(p: Predicate, hit: Way) -> bool
    decreases p,
{
    match p {
        Predicate::Test(_) => hit.len() == 0,
        Predicate::All(of) | Predicate::Any(of) => hit.len() > 0 && hit[0] < of.len() && hits(
            of[hit[0] as int],
            hit.skip(1),
        ),
        Predicate::Not(p) | Predicate::Settle(p) => hit.len() > 0 && hit[0] == 0 && hits(
            *p,
            hit.skip(1),
        ),
        Predicate::Some(_, _, p) | Predicate::Every(_, _, p) => hit.len() > 0 && hit[0] == 1
            && hits(*p, hit.skip(1)),
        Predicate::Open(open) => match open.candidates {
            Some(of) => hit.len() > 0 && hit[0] < of.len() && hits(of[hit[0] as int], hit.skip(1)),
            None => false,
        },
        _ => false,
    }
}

/// "The conjunct of the outermost `all` that holds it", and the way there.
pub open spec fn conjunct(p: Predicate, hit: Way) -> (Predicate, Way) {
    match p {
        Predicate::All(of) if hit.len() > 0 && hit[0] < of.len() => (
            of[hit[0] as int],
            hit.skip(1),
        ),
        _ => (p, hit),
    }
}

/// What happens to a row when the value tested at a way in a filter's predicate
/// is missing.
pub open spec fn in_place(p: Predicate, hit: Way) -> InPlace {
    let (p, hit) = conjunct(p, hit);
    if !may(p, Some(hit), Truth::True) {
        InPlace::Goes
    } else if !may(p, Some(hit), Truth::False) && !may(p, Some(hit), Truth::Unknown) {
        InPlace::Stays
    } else {
        InPlace::Depends
    }
}

/// The predicate of the filter that a way leads to a test of, and the way from
/// there.
pub open spec fn held(of: Part, way: Way) -> Option<(Predicate, Way)>
    decreases way.len(),
{
    if way.len() == 0 || way[0] >= parts(of).len() {
        None
    } else {
        match (of, parts(of)[way[0] as int].0) {
            (Part::Plan(Plan::Filter { .. }), Part::Predicate(p)) if hits(p, way.skip(1)) => Some(
                (p, way.skip(1)),
            ),
            (_, next) => held(next, way.skip(1)),
        }
    }
}

/// **`missing_in_place`**: what happens to a filter's row when the value that
/// the test at a place tests is missing. `None` when no test of a filter is
/// there.
pub open spec fn missing_in_place(m: Module, place: At) -> Option<InPlace> {
    if m.plans.contains_key(place.plan) {
        match held(Part::Plan(m.plans[place.plan]), place.way) {
            Some((p, hit)) => Some(in_place(p, hit)),
            None => None,
        }
    } else {
        None
    }
}

/// Whether the value tested at a way is missing when the predicate is
/// evaluated, for an element of each list on the way.
pub open spec fn misses(w: World, p: Predicate, hit: Way, at: Scope) -> bool
    decreases p,
{
    match p {
        Predicate::Test(p) => hit.len() == 0 && (term(w, p.test, at.part(0)) matches Ok(v) && one(
            v,
        ) is Missing),
        Predicate::All(of) | Predicate::Any(of) => hit.len() > 0 && hit[0] < of.len() && misses(
            w,
            of[hit[0] as int],
            hit.skip(1),
            at.part(hit[0]),
        ),
        Predicate::Not(p) | Predicate::Settle(p) => hit.len() > 0 && hit[0] == 0 && misses(
            w,
            *p,
            hit.skip(1),
            at,
        ),
        Predicate::Some(x, name, p) | Predicate::Every(x, name, p) => hit.len() > 0 && hit[0] == 1
            && (term(w, x, at.part(0)) matches Ok(v) && !(v is Missing) && exists|k: int|
            0 <= k < listed(v).len() && misses(
                w,
                *p,
                hit.skip(1),
                #[trigger] at.part(1).element(k as nat, name, listed(v)[k]),
            )),
        Predicate::Open(open) => match open.candidates {
            Some(of) => hit.len() > 0 && hit[0] < of.len() && hit[0] == candidate(w.env, open)
                && misses(w, of[hit[0] as int], hit.skip(1), at),
            None => false,
        },
        _ => false,
    }
}

/// The same where there is no way.
pub open spec fn misses_if(w: World, p: Predicate, hit: Option<Way>, at: Scope) -> bool {
    hit matches Some(way) ==> misses(w, p, way, at)
}

/// What an environment gives an option it may have.
proof fn lemma_taken<T: Word>(e: Env, c: Choice<T>)
    ensures
        may_take(c, taken(e, c)),
{
    if let Choice::Open(open) = c {
        if let Some(of) = open.candidates {
            if of.len() > 0 {
                assert(of[candidate(e, open)] == taken(e, c));
            }
        }
    }
}

/// Each of several, one by one.
broadcast proof fn lemma_every<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    ensures
        #[trigger] each(n, f) matches Ok(all) ==> all.len() == n && forall|i: int|
            0 <= i < n ==> f(i) == Ok::<T, Stop>(#[trigger] all[i]),
    decreases n,
{
    if n > 0 {
        lemma_every((n - 1) as nat, f);
    }
}

/// `any` and `all` of nothing but unknowns are unknown.
proof fn lemma_unknown(of: Seq<Truth>)
    requires
        of.len() > 0,
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] is Unknown,
    ensures
        any(of) is Unknown,
        all(of) is Unknown,
{
    assert(of.contains(of[0]));
}

/// What a test compares with has something for each value.
proof fn lemma_compared(values: Seq<Value>, how: Elements)
    ensures
        compared_with(values, how).len() == 0 <==> values.len() == 0,
{
    if how is Any || how is All {
        let each = values.map_values(
            |v: Value|
                match one(v) {
                    Value::List(items) => if items.len() == 0 {
                        seq![Value::Missing]
                    } else {
                        items
                    },
                    v => seq![v],
                },
        );
        if values.len() > 0 {
            assert(each =~= seq![each[0]] + each.skip(1));
            assert(each.drop_first() =~= each.skip(1));
            assert(each[0].len() > 0);
            assert(each.flatten() == each[0] + each.drop_first().flatten());
        }
    }
}

/// A test whose tested value is missing gives what `when_missing` allows.
#[verifier::spinoff_prover]
proof fn lemma_test(e: Env, own: Map<Text, Text>, p: Test, tested: Value, values: Seq<Value>)
    requires
        one(tested) is Missing,
        could_be(p.values, values),
    ensures
        when_missing(p, test(e, own, p, tested, values)),
{
    let how = taken(e, p.elements);
    let t = test(e, own, p, tested, values);
    let against = compared_with(values, how);
    lemma_taken(e, p.elements);
    lemma_taken(e, p.both_missing);
    lemma_taken(e, p.missing);
    lemma_taken(e, p.matches);
    lemma_taken(e, p.negated);
    lemma_compared(values, how);
    if !one_misses(values, how) {
        let each = against.map_values(|v: Value| compare(e, own, p, one(tested), v));
        if against.len() > 0 {
            assert forall|i: int| 0 <= i < each.len() implies #[trigger] each[i] is Unknown by {
                assert(one(one(tested)) is Missing);
            }
            lemma_unknown(each);
        } else {
            assert(each =~= Seq::empty());
            assert(t == of_none(taken(e, p.matches), taken(e, p.negated)));
        }
    }
    assert(leaves(p, how, values, t));
}

/// What is said of each element.
broadcast proof fn lemma_over(v: Fate<Value>, name: Text, p: crate::keys::Says, at: Scope)
    ensures
        #[trigger] over_elements(v, name, p, at) matches Ok(said) ==> {
            &&& v matches Ok(v)
            &&& said is None <==> v is Missing
            &&& said matches Some(said) ==> said.len() == listed(v).len() && forall|i: int|
                0 <= i < said.len() ==> p(
                    #[trigger] at.part(1).element(i as nat, name, listed(v)[i]),
                ) == Ok::<Truth, Stop>(said[i])
        },
{
    if let Ok(v) = v {
        let f = |i: int| p(at.part(1).element(i as nat, name, listed(v)[i]));
        lemma_every(listed(v).len(), f);
        if let Ok(Some(said)) = over_elements(Ok(v), name, p, at) {
            assert forall|i: int| 0 <= i < said.len() implies p(
                #[trigger] at.part(1).element(i as nat, name, listed(v)[i]),
            ) == Ok::<Truth, Stop>(said[i]) by {
                assert(f(i) == Ok::<Truth, Stop>(said[i]));
            }
        }
    }
}

/// Whether these are what several predicates say.
spec fn those(w: World, of: Seq<Predicate>, at: Scope, said: Seq<Truth>) -> bool {
    &&& said.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> pred(w, #[trigger] of[i], at.part(i as nat)) == Ok::<Truth, Stop>(
            said[i],
        )
}

/// Whether these are what a predicate says of each element.
spec fn these(
    w: World,
    p: Predicate,
    at: Scope,
    name: Text,
    of: Seq<Value>,
    said: Seq<Truth>,
) -> bool {
    &&& said.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> pred(w, p, #[trigger] at.part(1).element(i as nat, name, of[i]))
            == Ok::<Truth, Stop>(said[i])
}

/// What each of several says, when their `all` says something.
#[verifier::spinoff_prover]
proof fn lemma_all_of(w: World, of: Seq<Predicate>, at: Scope)
    ensures
        pred(w, Predicate::All(of), at) matches Ok(t) ==> exists|said: Seq<Truth>| #[trigger]
            those(w, of, at, said) && t == all(said),
{
    hide(term);
    hide(terms);
    hide(test);
    hide(over_elements);
    hide(each);
    hide(all);
    hide(any);
    broadcast use lemma_every;

    if pred(w, Predicate::All(of), at) is Ok {
        let said = preds(w, of, at)->Ok_0;
        assert(those(w, of, at, said));
    }
}

/// What each of several says, when their `any` says something.
#[verifier::spinoff_prover]
proof fn lemma_any_of(w: World, of: Seq<Predicate>, at: Scope)
    ensures
        pred(w, Predicate::Any(of), at) matches Ok(t) ==> exists|said: Seq<Truth>| #[trigger]
            those(w, of, at, said) && t == any(said),
{
    hide(term);
    hide(terms);
    hide(test);
    hide(over_elements);
    hide(each);
    hide(all);
    hide(any);
    broadcast use lemma_every;

    if pred(w, Predicate::Any(of), at) is Ok {
        let said = preds(w, of, at)->Ok_0;
        assert(those(w, of, at, said));
    }
}

/// What each element says, when `some` says something.
#[verifier::spinoff_prover]
proof fn lemma_some_of(w: World, x: Term, name: Text, p: Box<Predicate>, at: Scope)
    ensures
        pred(w, Predicate::Some(x, name, p), at) matches Ok(t) ==> {
            &&& term(w, x, at.part(0)) is Ok
            &&& term(w, x, at.part(0)) == Ok::<Value, Stop>(Value::Missing) ==> t is Unknown
            &&& term(w, x, at.part(0)) != Ok::<Value, Stop>(Value::Missing) ==> exists|
                said: Seq<Truth>,
            | #[trigger]
                these(w, *p, at, name, listed(term(w, x, at.part(0))->Ok_0), said) && t == any(said)
        },
{
    hide(terms);
    hide(preds);
    hide(test);
    hide(each);
    hide(all);
    hide(any);
    hide(listed);
    hide(over_elements);
    hide(crate::function::call);
    hide(crate::meaning::table);
    broadcast use lemma_over;

    if let Ok(t) = pred(w, Predicate::Some(x, name, p), at) {
        let v = term(w, x, at.part(0));
        let f = |at: Scope| pred(w, *p, at);
        if v != Ok::<Value, Stop>(Value::Missing) {
            let g = choose|g: crate::keys::Says|
                (#[trigger] over_elements(v, name, g, at) matches Ok(Some(said)) && t == any(said))
                    && forall|s: Scope| #[trigger] g(s) == f(s);
            assert(g =~= f);
            let said = over_elements(v, name, f, at)->Ok_0->0;
            assert(these(w, *p, at, name, listed(v->Ok_0), said));
        }
    }
}

/// What each element says, when `every` says something.
#[verifier::spinoff_prover]
proof fn lemma_every_of(w: World, x: Term, name: Text, p: Box<Predicate>, at: Scope)
    ensures
        pred(w, Predicate::Every(x, name, p), at) matches Ok(t) ==> {
            &&& term(w, x, at.part(0)) is Ok
            &&& term(w, x, at.part(0)) == Ok::<Value, Stop>(Value::Missing) ==> t is Unknown
            &&& term(w, x, at.part(0)) != Ok::<Value, Stop>(Value::Missing) ==> exists|
                said: Seq<Truth>,
            | #[trigger]
                these(w, *p, at, name, listed(term(w, x, at.part(0))->Ok_0), said) && t == all(said)
        },
{
    hide(terms);
    hide(preds);
    hide(test);
    hide(each);
    hide(all);
    hide(any);
    hide(listed);
    hide(over_elements);
    hide(crate::function::call);
    hide(crate::meaning::table);
    broadcast use lemma_over;

    if let Ok(t) = pred(w, Predicate::Every(x, name, p), at) {
        let v = term(w, x, at.part(0));
        let f = |at: Scope| pred(w, *p, at);
        if v != Ok::<Value, Stop>(Value::Missing) {
            let g = choose|g: crate::keys::Says|
                (#[trigger] over_elements(v, name, g, at) matches Ok(Some(said)) && t == all(said))
                    && forall|s: Scope| #[trigger] g(s) == f(s);
            assert(g =~= f);
            let said = over_elements(v, name, f, at)->Ok_0->0;
            assert(these(w, *p, at, name, listed(v->Ok_0), said));
        }
    }
}

/// What a test gives, by its values.
proof fn lemma_test_of(w: World, p: Test, at: Scope)
    ensures
        pred(w, Predicate::Test(p), at) matches Ok(t) ==> {
            &&& term(w, p.test, at.part(0)) matches Ok(v)
            &&& terms(w, p.values, at.part(1)) matches Ok(values)
            &&& t == test(w.env, w.module.tokenizers, p, v, values)
        },
{
    hide(preds);
    hide(over_elements);
    hide(test);
    hide(each);
}

/// Each of several gives what it may.
proof fn lemma_may_each(w: World, of: Seq<Predicate>, hit: Option<Way>, at: Scope, said: Seq<Truth>)
    requires
        those(w, of, at, said),
        hit matches Some(way) ==> way.len() > 0 && way[0] < of.len() && misses(
            w,
            of[way[0] as int],
            way.skip(1),
            at.part(way[0]),
        ),
    ensures
        forall|i: int| 0 <= i < of.len() ==> may(#[trigger] of[i], beneath(hit, i as nat), said[i]),
    decreases of, 0nat,
{
    hide(pred);
    hide(misses);
    hide(may);
    assert forall|i: int| 0 <= i < of.len() implies may(
        #[trigger] of[i],
        beneath(hit, i as nat),
        said[i],
    ) by {
        lemma_may(w, of[i], beneath(hit, i as nat), at.part(i as nat));
    }
}

/// And so does each element.
proof fn lemma_may_elements(
    w: World,
    p: Predicate,
    hit: Option<Way>,
    at: Scope,
    name: Text,
    of: Seq<Value>,
    said: Seq<Truth>,
)
    requires
        these(w, p, at, name, of, said),
        hit matches Some(way) ==> exists|k: int|
            0 <= k < of.len() && misses(
                w,
                p,
                way,
                #[trigger] at.part(1).element(k as nat, name, of[k]),
            ),
    ensures
        one_of(said, |t: Truth| may(p, hit, t), hit is Some, |t: Truth| may(p, None, t)),
    decreases p, 1nat,
{
    hide(pred);
    hide(misses);
    hide(may);
    assert forall|i: int| 0 <= i < said.len() implies may(p, None, #[trigger] said[i]) by {
        lemma_may(w, p, None, at.part(1).element(i as nat, name, of[i]));
    }
    if let Some(way) = hit {
        let k = choose|k: int|
            0 <= k < of.len() && misses(
                w,
                p,
                way,
                #[trigger] at.part(1).element(k as nat, name, of[k]),
            );
        lemma_may(w, p, hit, at.part(1).element(k as nat, name, of[k]));
        assert(may(p, hit, said[k]));
    }
}

/// **M8**: what a predicate gives, with the value tested at a way missing, is
/// one of the outcomes that `may` allows.
#[verifier::spinoff_prover]
pub proof fn lemma_may(w: World, p: Predicate, hit: Option<Way>, at: Scope)
    requires
        misses_if(w, p, hit, at),
    ensures
        pred(w, p, at) matches Ok(t) ==> may(p, hit, t),
    decreases p, 0nat,
{
    hide(term);
    hide(terms);
    hide(preds);
    hide(test);
    hide(when_missing);
    hide(over_elements);
    hide(all);
    hide(any);
    hide(listed);
    if let Ok(t) = pred(w, p, at) {
        match p {
            Predicate::All(of) => {
                lemma_all_of(w, of, at);
                let said = choose|said: Seq<Truth>| #[trigger]
                    those(w, of, at, said) && t == all(said);
                lemma_may_each(w, of, hit, at, said);
                assert(outcomes(said));
                assert(may(p, hit, t));
            },
            Predicate::Any(of) => {
                lemma_any_of(w, of, at);
                let said = choose|said: Seq<Truth>| #[trigger]
                    those(w, of, at, said) && t == any(said);
                lemma_may_each(w, of, hit, at, said);
                assert(outcomes(said));
                assert(may(p, hit, t));
            },
            Predicate::Not(p) => {
                lemma_may(w, *p, beneath(hit, 0), at);
                assert(not(not(pred(w, *p, at)->Ok_0)) == pred(w, *p, at)->Ok_0);
                assert(may(*p, beneath(hit, 0), not(t)));
            },
            Predicate::Settle(of) => {
                lemma_may(w, *of, beneath(hit, 0), at);
                assert(may(p, hit, t));
            },
            Predicate::Some(x, name, of) => {
                lemma_some_of(w, x, name, of, at);
                if term(w, x, at.part(0)) != Ok::<Value, Stop>(Value::Missing) {
                    let v = listed(term(w, x, at.part(0))->Ok_0);
                    let said = choose|said: Seq<Truth>| #[trigger]
                        these(w, *of, at, name, v, said) && t == any(said);
                    lemma_may_elements(w, *of, beneath(hit, 1), at, name, v, said);
                    assert(outcomes(said));
                    assert(may(p, hit, t));
                }
            },
            Predicate::Every(x, name, of) => {
                lemma_every_of(w, x, name, of, at);
                if term(w, x, at.part(0)) != Ok::<Value, Stop>(Value::Missing) {
                    let v = listed(term(w, x, at.part(0))->Ok_0);
                    let said = choose|said: Seq<Truth>| #[trigger]
                        these(w, *of, at, name, v, said) && t == all(said);
                    lemma_may_elements(w, *of, beneath(hit, 1), at, name, v, said);
                    assert(outcomes(said));
                    assert(may(p, hit, t));
                }
            },
            Predicate::Test(q) => {
                lemma_test_of(w, q, at);
                if hit is Some {
                    lemma_constants(w, q.values, at.part(1));
                    lemma_tested(w, q, hit->0, at);
                    lemma_test(
                        w.env,
                        w.module.tokenizers,
                        q,
                        term(w, q.test, at.part(0))->Ok_0,
                        terms(w, q.values, at.part(1))->Ok_0,
                    );
                }
            },
            Predicate::Open(open) => {
                if let Some(of) = open.candidates {
                    let nth = candidate(w.env, open);
                    if 0 <= nth < of.len() {
                        lemma_may(w, of[nth], beneath(hit, nth as nat), at);
                        assert(may(p, hit, t));
                    }
                }
            },
            Predicate::Lit(_) => assert(may(p, hit, t)),
            Predicate::Present(..) => assert(may(p, hit, t)),
            Predicate::Truth(_) => assert(may(p, hit, t)),
        }
    }
}

/// What it is for a test to miss.
proof fn lemma_tested(w: World, p: Test, hit: Way, at: Scope)
    requires
        misses(w, Predicate::Test(p), hit, at),
    ensures
        hit.len() == 0,
        term(w, p.test, at.part(0)) matches Ok(v) && one(v) is Missing,
{
    hide(term);
}

/// A constant is its value.
proof fn lemma_constant(w: World, v: Value, at: Scope)
    ensures
        term(w, Term::Const(v), at) == Ok::<Value, Stop>(v),
{
    hide(pred);
    hide(terms);
}

/// The values of some terms, one by one.
#[verifier::spinoff_prover]
proof fn lemma_terms(w: World, of: Seq<Term>, at: Scope)
    ensures
        terms(w, of, at) matches Ok(all) ==> all.len() == of.len() && forall|i: int|
            0 <= i < of.len() ==> term(w, #[trigger] of[i], at.part(i as nat)) == Ok::<Value, Stop>(
                all[i],
            ),
{
    hide(pred);
    hide(preds);
    hide(each);
    broadcast use lemma_every;

}

/// A constant is its value, each of several.
proof fn lemma_constants(w: World, of: Seq<Term>, at: Scope)
    ensures
        terms(w, of, at) matches Ok(values) ==> could_be(of, values),
{
    hide(term);
    hide(terms);
    hide(pred);
    lemma_terms(w, of, at);
    if let Ok(values) = terms(w, of, at) {
        assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] of[i]) matches Term::Const(v)
            ==> values[i] == v) by {
            if let Term::Const(v) = of[i] {
                lemma_constant(w, v, at.part(i as nat));
            }
        }
    }
}

/// **M8**: a row that is said to go does, whatever the other tests say; and of
/// one that is said to stay, the conjunct that holds the test is true.
pub proof fn missing_in_place_is_right(w: World, p: Predicate, hit: Way, at: Scope)
    requires
        misses(w, p, hit, at),
    ensures
        in_place(p, hit) is Goes ==> pred(w, p, at) != Ok::<_, Stop>(Truth::True),
        in_place(p, hit) is Stays ==> {
            let (own, _) = conjunct(p, hit);
            let there = if p is All {
                at.part(hit[0])
            } else {
                at
            };
            pred(w, own, there) matches Ok(t) ==> t is True
        },
{
    hide(term);
    hide(terms);
    hide(pred);
    hide(may);
    let (own, rest) = conjunct(p, hit);
    if let Predicate::All(of) = p {
        lemma_way_on(w, of, hit, at);
        lemma_may(w, own, Some(rest), at.part(hit[0]));
        lemma_all_of(w, of, at);
        if let Ok(t) = pred(w, p, at) {
            let said = choose|said: Seq<Truth>| #[trigger] those(w, of, at, said) && t == all(said);
            let i = hit[0] as int;
            assert(pred(w, of[i], at.part(i as nat)) == Ok::<Truth, Stop>(said[i]));
            assert(said.contains(said[i]));
        }
    } else {
        lemma_may(w, p, Some(hit), at);
    }
}

/// A way in an `all` goes on in one of its parts.
proof fn lemma_way_on(w: World, of: Seq<Predicate>, hit: Way, at: Scope)
    requires
        misses(w, Predicate::All(of), hit, at),
    ensures
        hit.len() > 0,
        hit[0] < of.len(),
        misses(w, of[hit[0] as int], hit.skip(1), at.part(hit[0])),
{
    hide(term);
}

} // verus!
