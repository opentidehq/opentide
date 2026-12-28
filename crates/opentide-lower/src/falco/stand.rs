//! Whether the values of a side stand so beside those of another, as a test.
//!
//! What is proved: the test holds exactly when
//! [`meaning::stands`](super::meaning) says so, for every event, and with the
//! modifier of its operator when [`meaning::compared`](super::meaning) does.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::int_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Case as CaseSaid, Dialect as DialectSaid, Span as SpanSaid, Wildcards as WildcardsSaid,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::field::sort_of;
use super::field::{Many, Operand, Ty};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Sort, Test, asks_every, beside_constants, case_of, compared, holds_beside, just_one,
    of_them, reads_the_first, regex, stands,
};
use super::operator::{Join, Operator, Sign};
use crate::called::count_of;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, counted, counts, holding};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term, Via};
#[cfg(verus_keep_ghost)]
use crate::made::lemma_dressed;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, says, says_term};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{against, lemma_every_tells, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, lemma_compared, lemma_constant_worth, lemma_plain_gives, lemma_settle_tells, tells,
    true_when, worth,
};
use crate::words::{As, Case, Dialect, Span, Truth, Wildcards};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;

/// How one value is compared with another.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Asks {
    Eq,
    Lt,
    Le,
    Gt,
    Ge,
    Prefix,
    Suffix,
    /// With `true`, the letters `A` to `Z` count in either case.
    Contains(bool),
    Glob(bool),
    /// A regular expression over the whole text, in which `.` matches a line
    /// break too.
    Whole(bool),
    /// One in which `^` and `$` match at line breaks.
    Lines,
    Cidr,
}

verus! {

/// The operator of the definition that it is.
pub open spec fn op_in(of: Asks) -> means::Op {
    match of {
        Asks::Eq => means::Op::Eq,
        Asks::Lt => means::Op::Lt,
        Asks::Le => means::Op::Le,
        Asks::Gt => means::Op::Gt,
        Asks::Ge => means::Op::Ge,
        Asks::Prefix => means::Op::Prefix,
        Asks::Suffix => means::Op::Suffix,
        Asks::Contains(_) => means::Op::Contains,
        Asks::Glob(_) => means::Op::Glob(means::Choice::Set(WildcardsSaid::StarMark)),
        Asks::Whole(_) => regex("s"@),
        Asks::Lines => regex("m"@),
        Asks::Cidr => means::Op::Cidr,
    }
}

/// The letter case it has.
pub open spec fn case_in(of: Asks) -> CaseSaid {
    match of {
        Asks::Contains(folds) | Asks::Glob(folds) | Asks::Whole(folds) => case_of(folds),
        _ => CaseSaid::Exact,
    }
}

/// The test of the meaning that it is.
pub open spec fn test_in(of: Asks, to: Option<As>) -> Test {
    Test { op: op_in(of), case: case_in(of), to }
}

/// Whether something is asked of what the environment has for this event.
pub open spec fn speaks_of(q: Asked, w: World, at: Scope) -> bool {
    q.env == w.env && q.own == w.module.tokenizers && q.row == at.row
}

/// Whether a term has a value for an event, wherever it stands.
pub open spec fn is_worth(w: World, of: Term, row: Record, v: Value) -> bool {
    forall|at: Scope| at.row == row ==> #[trigger] worth(w, of, at, v)
}

/// The same of some terms.
pub open spec fn are_worth(w: World, of: Seq<Term>, row: Record, values: Seq<Value>) -> bool {
    &&& of.len() == values.len()
    &&& forall|i: int| 0 <= i < of.len() ==> is_worth(w, #[trigger] of[i], row, values[i])
}

/// The parts of a way to put values together that the meaning has.
pub open spec fn stood(q: Asked, way: Way, v: Value, values: Seq<Value>) -> bool {
    let t = test_in(way.asks, way.to);
    if way.may_be_empty && way.every {
        !(v is Missing) && forall|i: int|
            0 <= i < listed(v).len() ==> stands(
                q,
                t,
                way.not,
                #[trigger] listed(v)[i],
                way.every,
                against(values),
                way.each,
            )
    } else {
        stands(q, t, way.not, v, way.every, against(values), way.each)
    }
}

/// Whether a predicate is true exactly when the values stand so, where it is.
pub open spec fn stands_here(r: Predicate, of: Term, way: Way, terms: Seq<Term>) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, values: Seq<Value>|
        #![trigger worth(w, of, at, v), all_worth(w, terms, at, values), speaks_of(q, w, at)]
        speaks_of(q, w, at) && worth(w, of, at, v) && all_worth(w, terms, at, values) ==> true_when(
            w,
            r,
            at,
            stood(q, way, v, values),
        )
}

/// Whether a predicate is true of an event exactly when the values stand so.
pub open spec fn stands_so(r: Predicate, of: Term, way: Way, terms: Seq<Term>) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, values: Seq<Value>|
        #![trigger is_worth(w, of, q.row, v), are_worth(w, terms, q.row, values), speaks_of(q, w, at)]
        speaks_of(q, w, at) && is_worth(w, of, q.row, v) && are_worth(w, terms, q.row, values)
            ==> true_when(w, r, at, stood(q, way, v, values))
}

/// Whether a predicate is true of an event exactly when a side of a sort stands
/// so beside the constants, with the modifier of its operator or without.
pub open spec fn compares_so(
    r: Predicate,
    of: Term,
    sort: Sort,
    op: Operator,
    t: Test,
    terms: Seq<Term>,
    first: bool,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, values: Seq<Value>|
        #![trigger is_worth(w, of, q.row, v), are_worth(w, terms, q.row, values), speaks_of(q, w, at)]
        speaks_of(q, w, at) && is_worth(w, of, q.row, v) && are_worth(w, terms, q.row, values)
            ==> true_when(
            w,
            r,
            at,
            if first {
                beside_constants(q, sort, op, t, v, values)
            } else {
                compared(q, sort, op, t, v, values)
            },
        )
}

/// A term once more is worth the same.
pub proof fn lemma_again(w: World, of: Term, again: Term, row: Record, v: Value)
    requires
        again.formal() == of.formal(),
        is_worth(w, of, row, v),
    ensures
        is_worth(w, again, row, v),
{
    assert forall|at: Scope| at.row == row implies #[trigger] worth(w, again, at, v) by {
        assert(worth(w, of, at, v));
    }
}

/// What holds where a predicate is holds for the event.
proof fn lemma_here(r: Predicate, of: Term, way: Way, terms: Seq<Term>)
    requires
        stands_here(r, of, way, terms),
    ensures
        stands_so(r, of, way, terms),
{
    assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
        #![trigger is_worth(w, of, q.row, v), are_worth(w, terms, q.row, vs), speaks_of(q, w, at)]
        speaks_of(q, w, at) && is_worth(w, of, q.row, v) && are_worth(
            w,
            terms,
            q.row,
            vs,
        ) implies true_when(w, r, at, stood(q, way, v, vs)) by {
        lemma_all_there(w, terms, at, vs);
        assert(worth(w, of, at, v));
    }
}

/// Terms that have their values for an event have them wherever they stand.
proof fn lemma_all_there(w: World, terms: Seq<Term>, at: Scope, vs: Seq<Value>)
    requires
        are_worth(w, terms, at.row, vs),
    ensures
        all_worth(w, terms, at, vs),
{
    assert forall|i: int| 0 <= i < terms.len() implies worth(w, #[trigger] terms[i], at, vs[i]) by {
        assert(is_worth(w, terms[i], at.row, vs[i]));
    }
}

/// Whether the options of a test put it together one way.
spec fn is_way(how: How, way: Way) -> bool {
    &&& how.all == (way.each != way.not)
    &&& (how.every == Some(true)) == (way.every != way.not)
    &&& how.converted == way.to
    &&& how.negated == way.not
    &&& how.missing is False
}

/// What passes a test with those options stands so.
proof fn lemma_passes_so(q: Asked, way: Way, how: How, v: Value, vs: Seq<Value>)
    requires
        !way.may_be_empty,
        is_way(how, way),
    ensures
        passes(q.env, q.own, op_in(way.asks), case_in(way.asks), how, v, vs) == stood(
            q,
            way,
            v,
            vs,
        ),
{
    hide(crate::tested::decided);
    let (t, is, others) = (test_in(way.asks, way.to), !way.not, against(vs));
    opentide_semantics::test::lemma_compared_some(vs, opentide_semantics::words::Elements::Any);
    if vs.len() == 0 {
        assert(others.len() == 0);
        return ;
    }
    assert(others.len() > 0);
    let of = listed(one(v));
    let left = |a: Value| of_them(others, way.each, |c: Value| holds_beside(q, t, way.not, a, c));
    assert forall|a: Value| #[trigger]
        left(a) == crate::tested::beside(
            q.env,
            q.own,
            t.op,
            t.case,
            t.to,
            a,
            others,
            is,
            how.all == is,
        ) by {
        let of = |c: Value| holds_beside(q, t, way.not, a, c);
        assert forall|j: int| 0 <= j < others.len() implies of(#[trigger] others[j])
            == crate::tested::decided(q.env, q.own, t.op, t.case, t.to, a, others[j], is) by {}
        if left(a) && !way.each {
            let j = choose|j: int| 0 <= j < others.len() && of(#[trigger] others[j]);
            assert(crate::tested::decided(q.env, q.own, t.op, t.case, t.to, a, others[j], is));
        }
    }
    assert(stands(q, t, way.not, v, way.every, others, way.each) == (of.len() > 0 && of_them(
        of,
        way.every,
        left,
    )));
    if of_them(of, way.every, left) && !way.every {
        let i = choose|i: int| 0 <= i < of.len() && left(#[trigger] of[i]);
        assert(left(of[i]));
    }
    if one(v) is Missing {
        // Nothing is decided of what is not there.
        assert(of =~= seq![Value::Missing]);
        assert(!left(Value::Missing) || others.len() == 0) by {
            reveal(crate::tested::decided);
            assert forall|c: Value| !#[trigger] holds_beside(q, t, way.not, Value::Missing, c) by {}
            if others.len() > 0 {
                assert(!holds_beside(q, t, way.not, Value::Missing, others[0]));
            }
        }
        assert forall|i: int| 0 <= i < of.len() implies left(#[trigger] of[i]) == left(
            Value::Missing,
        ) by {}
        assert(of[0] is Missing);
    }
}

/// A test that is put together one way tells whether the values stand so.
proof fn lemma_plainly(
    q: Asked,
    w: World,
    p: means::Predicate,
    of: Term,
    way: Way,
    op: Op,
    terms: Seq<Term>,
    how: How,
    at: Scope,
    v: Value,
    vs: Seq<Value>,
)
    requires
        speaks_of(q, w, at),
        made_so(p, of, op, terms, how),
        forall|o: means::Op| #[trigger] op_says(op, o) ==> o == op_in(way.asks),
        forall|c: means::Choice<CaseSaid>| #[trigger]
            case_says(op, c) ==> c == means::Choice::Set(case_in(way.asks)),
        is_way(how, way),
        !way.may_be_empty,
        worth(w, of, at, v),
        all_worth(w, terms, at, vs),
    ensures
        tells(w, p, at, stood(q, way, v, vs)),
{
    lemma_made_so_tells(w, p, of, op, terms, how, at, v, vs);
    let t = p->Test_0;
    assert(op_says(op, t.op) && case_says(op, t.case));
    lemma_passes_so(q, way, how, v, vs);
}

/// A power of two is above zero.
proof fn lemma_above_zero(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_above_zero((n - 1) as nat);
    }
}

/// A number is one when it equals 1.
proof fn lemma_is_one(q: Asked, n: int)
    ensures
        stood(q, is_one(), int_value(n), seq![Value::Int(1)]) == (n == 1),
{
    let t = test_in(Asks::Eq, None);
    let (v, ones) = (int_value(n), seq![Value::Int(1)]);
    lemma_compared(ones);
    lemma_above_zero(1074);
    let unit = two_to(1074) as int;
    assert(n * unit == 1 * unit ==> n == 1) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    let of = listed(one(v));
    assert(of =~= seq![v]);
    let left = |a: Value| of_them(against(ones), false, |c: Value| holds_beside(q, t, false, a, c));
    let meets = |c: Value| holds_beside(q, t, false, v, c);
    assert(meets(against(ones)[0]) == (n == 1));
    assert(left(of[0]) == (n == 1)) by {
        if n == 1 {
            assert(meets(against(ones)[0]));
        }
    }
}

/// The way of a test that a number is one.
spec fn is_one() -> Way {
    Way {
        asks: Asks::Eq,
        to: None,
        not: false,
        every: false,
        each: false,
        listed: false,
        may_be_empty: false,
    }
}

/// What does not hold of `missing` holds of as many values without it.
proof fn lemma_present(of: Seq<Value>, hold: spec_fn(Value) -> bool)
    requires
        !hold(Value::Missing),
    ensures
        holding(present(of), hold) == holding(of, hold),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_present(of.drop_last(), hold);
        if !(of.last() is Missing) {
            assert(present(of) =~= present(of.drop_last()).push(of.last()));
            assert(present(of).drop_last() =~= present(of.drop_last()));
        }
    }
}

/// Nothing stands beside what is not there.
proof fn lemma_none_beside(q: Asked, way: Way, v: Value)
    requires
        !way.may_be_empty,
    ensures
        !stood(q, way, v, seq![Value::Missing]),
{
    let t = test_in(way.asks, way.to);
    let none = seq![Value::Missing];
    let others = against(none);
    lemma_compared(none);
    assert(others =~= none);
    let of = listed(one(v));
    let left = |a: Value| of_them(others, way.each, |c: Value| holds_beside(q, t, way.not, a, c));
    assert forall|a: Value| !#[trigger] left(a) by {
        let meets = |c: Value| holds_beside(q, t, way.not, a, c);
        assert(!meets(others[0]));
    }
    if of.len() > 0 {
        assert(!left(of[0]));
    }
}

/// The count of the values a side stands beside, which is one or is not.
proof fn lemma_counted(
    q: Asked,
    w: World,
    r: Predicate,
    count: Term,
    left: Term,
    way: Way,
    terms: Seq<Term>,
    name: Text,
    holds: Predicate,
    element: Term,
    number: Term,
    at: Scope,
    v: Value,
    vs: Seq<Value>,
)
    requires
        speaks_of(q, w, at),
        !way.may_be_empty,
        stands_here(holds, left, way, seq![element]),
        forall|x: means::Term| #[trigger]
            says_term(element.formal(), x) ==> x == means::Term::Element(name),
        counts(count, terms, name, holds),
        stands_here(r, count, is_one(), seq![number]),
        worth(w, number, at, Value::Int(1)),
        is_worth(w, left, at.row, v),
        are_worth(w, terms, at.row, vs),
    ensures
        true_when(w, r, at, just_one(vs, |c: Value| stood(q, way, v, seq![c]))),
{
    let hold = |c: Value| stood(q, way, v, seq![c]);
    let items = present(vs);
    lemma_all_there(w, terms, at, vs);
    assert forall|i: int| 0 <= i < items.len() implies true_when(
        w,
        holds,
        at.element(0, name, #[trigger] items[i]),
        hold(items[i]),
    ) by {
        let there = at.element(0, name, items[i]);
        lemma_plain_gives(w, means::Term::Element(name), there, items[i]);
        assert(worth(w, element, there, items[i]));
        assert(all_worth(w, seq![element], there, seq![items[i]]));
        assert(worth(w, left, there, v));
        assert(speaks_of(q, w, there));
    }
    assert(counted(w, terms, name, holds, at, vs, hold));
    lemma_none_beside(q, way, v);
    lemma_present(vs, hold);
    let n = holding(vs, hold);
    assert(worth(w, count, at, int_value(n)));
    assert(all_worth(w, seq![number], at, seq![Value::Int(1)]));
    lemma_is_one(q, n);
    assert(true_when(w, r, at, stood(q, is_one(), int_value(n), seq![Value::Int(1)])));
}

/// What says the same of every value counts the same.
proof fn lemma_same_count(
    of: Seq<Value>,
    some: spec_fn(Value) -> bool,
    other: spec_fn(Value) -> bool,
)
    requires
        forall|v: Value| #[trigger] some(v) == other(v),
    ensures
        holding(of, some) == holding(of, other),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_same_count(of.drop_last(), some, other);
        assert(some(of.last()) == other(of.last()));
    }
}

/// The way an operator with its modifier puts the values of a sort together.
pub open spec fn way_of(sort: Sort, op: Operator, asks: Asks, to: Option<As>, way: Way) -> bool {
    &&& way.asks == asks && way.to == to
    &&& way.not == (op.sign is Ne)
    &&& way.every == asks_every(sort, op.sign)
    &&& way.each == match op.modifier {
        None | Some(Join::One) => op.sign is Ne,
        Some(Join::Any) => false,
        Some(Join::All) => true,
    }
    &&& way.may_be_empty == (sort.may_be_empty && op.modifier is None)
}

/// That way is what the meaning says.
proof fn lemma_way(
    q: Asked,
    sort: Sort,
    op: Operator,
    asks: Asks,
    to: Option<As>,
    way: Way,
    v: Value,
    vs: Seq<Value>,
)
    requires
        way_of(sort, op, asks, to, way),
    ensures
        compared(q, sort, op, test_in(asks, to), v, vs) == if op.modifier == Some(Join::One)
            && vs.len() != 1 {
            just_one(vs, |c: Value| stood(q, way, v, seq![c]))
        } else {
            stood(q, way, v, vs)
        },
{
    let t = test_in(asks, to);
    if op.modifier == Some(Join::One) {
        let some = |c: Value| stood(q, way, v, seq![c]);
        let other = |c: Value| stands(q, t, way.not, v, way.every, against(seq![c]), way.not);
        lemma_same_count(vs, some, other);
        assert(compared(q, sort, op, t, v, vs) == just_one(vs, other)) by {
            let beside = |cs: Seq<Value>, each: bool|
                if sort.may_be_empty && way.every && op.modifier is None {
                    !(v is Missing) && forall|i: int|
                        0 <= i < listed(v).len() ==> stands(
                            q,
                            t,
                            way.not,
                            #[trigger] listed(v)[i],
                            way.every,
                            cs,
                            each,
                        )
                } else {
                    stands(q, t, way.not, v, way.every, cs, each)
                };
            let third = |c: Value| beside(against(seq![c]), way.not);
            lemma_same_count(vs, third, other);
            assert(compared(q, sort, op, t, v, vs) == just_one(vs, third));
        }
        if vs.len() == 1 {
            assert(vs =~= seq![vs[0]]);
            assert(vs.drop_last() =~= Seq::<Value>::empty());
            reveal_with_fuel(holding, 3);
            assert(some(vs[0]) == stood(q, way, v, vs));
        }
    }
}

/// Every one of the values of a list, each beside the others.
proof fn lemma_each_stands(
    q: Asked,
    w: World,
    every: Predicate,
    p: means::Predicate,
    left: Term,
    element: Term,
    each: Predicate,
    name: Text,
    way: Way,
    terms: Seq<Term>,
    at: Scope,
    v: Value,
    vs: Seq<Value>,
)
    requires
        speaks_of(q, w, at),
        way.may_be_empty && way.every,
        p matches means::Predicate::Settle(e) && says(every.formal(), *e),
        forall|p: means::Predicate| #[trigger]
            says(every.formal(), p) ==> (p matches means::Predicate::Every(x, of, m) && says_term(
                left.formal(),
                x,
            ) && of == name && says(each.formal(), *m)),
        forall|x: means::Term| #[trigger]
            says_term(element.formal(), x) ==> x == means::Term::Element(name),
        stands_here(each, element, Way { may_be_empty: false, listed: false, ..way }, terms),
        is_worth(w, left, at.row, v),
        are_worth(w, terms, at.row, vs),
    ensures
        tells(w, p, at, stood(q, way, v, vs)),
{
    let inner = *(p->Settle_0);
    assert(says(every.formal(), inner));
    let (x, m) = (inner->Every_0, *(inner->Every_2));
    let one = Way { may_be_empty: false, listed: false, ..way };
    let hold = |a: Value| stood(q, one, a, vs);
    assert(worth(w, left, at, v));
    assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, at) implies tells(
        w,
        m,
        #[trigger] here.element(i as nat, name, listed(v)[i]),
        hold(listed(v)[i]),
    ) by {
        let there = here.element(i as nat, name, listed(v)[i]);
        lemma_plain_gives(w, means::Term::Element(name), there, listed(v)[i]);
        assert(worth(w, element, there, listed(v)[i]));
        lemma_all_there(w, terms, there, vs);
        assert(speaks_of(q, w, there));
        assert(true_when(w, each, there, stood(q, one, listed(v)[i], vs)));
    }
    lemma_every_tells(w, x, name, m, at, v, hold);
    assert((!(v is Missing) && forall|i: int|
        0 <= i < listed(v).len() ==> hold(#[trigger] listed(v)[i])) == stood(q, way, v, vs)) by {
        assert forall|i: int| 0 <= i < listed(v).len() implies hold(#[trigger] listed(v)[i])
            == stands(
            q,
            test_in(way.asks, way.to),
            way.not,
            listed(v)[i],
            way.every,
            against(vs),
            way.each,
        ) by {}
    }
    lemma_settle_tells(w, inner, at, stood(q, way, v, vs));
}

} // verus!

/// The letter case of an operator: of one that takes `A` to `Z` in either.
#[verus_spec(r =>
    ensures
        r == case_of(folds),
)]
fn folded(folds: bool) -> Case {
    if folds { Case::Ascii } else { Case::Exact }
}

#[verus_verify]
impl Asks {
    #[verus_spec(r =>
        ensures
            forall|o: means::Op| #[trigger] op_says(r, o) ==> o == op_in(self),
            forall|c: means::Choice<CaseSaid>| #[trigger] case_says(r, c) ==> c == means::Choice::Set(case_in(self)),
    )]
    fn op(self) -> Op {
        proof! {
            Case::Exact.lemma_reads();
            Case::Ascii.lemma_reads();
            Wildcards::StarMark.lemma_reads();
            Dialect::Re2.lemma_reads();
            Span::Whole.lemma_reads();
        }
        match self {
            Self::Eq => Op::Eq(None),
            Self::Lt => Op::Lt,
            Self::Le => Op::Le,
            Self::Gt => Op::Gt,
            Self::Ge => Op::Ge,
            Self::Prefix => Op::Prefix(Choice::of(folded(false))),
            Self::Suffix => Op::Suffix(Choice::of(folded(false))),
            Self::Contains(folds) => Op::Contains(Choice::of(folded(folds))),
            Self::Glob(folds) => Op::Glob(Choice::of(folded(folds)), Wildcards::StarMark),
            Self::Whole(folds) => {
                Op::Regex(Choice::of(folded(folds)), Dialect::Re2, "s", Span::Whole)
            }
            Self::Lines => Op::Regex(Choice::of(folded(false)), Dialect::Re2, "m", Span::Whole),
            Self::Cidr => Op::Cidr,
        }
    }
}

/// How the values of a side are put beside those of the other.
#[verus_verify]
#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each says one thing that the meaning asks by itself"
)]
pub struct Way {
    pub asks: Asks,
    /// What both are read as first.
    pub to: Option<As>,
    /// Whether they have to differ.
    pub not: bool,
    /// Whether every value of the side has to, and not one of them.
    pub every: bool,
    /// Whether beside every one of the others, and not one of them.
    pub each: bool,
    /// Whether the side may be a list.
    pub listed: bool,
    /// Whether an empty list is there, and every one of its values does.
    pub may_be_empty: bool,
}

/// Where a part is written, with the definitions around it.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Place<'v> {
    pub at: ByteSpan,
    pub via: &'v [Via],
}

#[verus_verify]
impl Place<'_> {
    /// A predicate with it says what it said.
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(of.formal(), p),
    )]
    pub fn put(self, of: Predicate) -> Predicate {
        let r = of.at(self.at, self.via);
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies says(of.formal(), p) by {
                lemma_dressed(r.formal(), of.formal(), p);
            }
        }
        r
    }
}

/// A side beside some values, one way.
#[verus_spec(r =>
    requires
        !way.may_be_empty,
    ensures
        stands_here(r, left, way, values@),
)]
fn plainly_beside(left: Term, way: Way, values: Vec<Term>, place: Place<'_>) -> Predicate {
    // What has to differ holds where the test that they are equal is decided
    // not to, so what it asks of the values is the other way round.
    let every = way.every != way.not;
    let how = How {
        all: way.each != way.not,
        every: if way.listed || every {
            Some(every)
        } else {
            None
        },
        converted: way.to,
        negated: way.not,
        missing: Truth::False,
    };
    proof_decl! { let ghost terms = values@; }
    let op = way.asks.op();
    let made = tested(left, op, values, how);
    let r = place.put(made);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger worth(w, left, at, v), all_worth(w, terms, at, vs), speaks_of(q, w, at)]
            speaks_of(q, w, at) && worth(w, left, at, v) && all_worth(w, terms, at, vs)
            implies true_when(w, r, at, stood(q, way, v, vs)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, stood(q, way, v, vs)) by {
                assert(says(made.formal(), p));
                lemma_plainly(q, w, p, left, way, op, terms, how, at, v, vs);
            }
        }
    }
    r
}

/// A side beside some values, one way, also where an empty list is there.
#[verus_spec(r =>
    ensures
        stands_so(r, left, way, values@),
)]
pub(super) fn beside(left: Term, way: Way, values: Vec<Term>, place: Place<'_>) -> Predicate {
    const VALUE: &str = "of";
    proof_decl! { let ghost terms = values@; }
    if !(way.may_be_empty && way.every) {
        proof_decl! { let ghost way_is = way; }
        let way = Way {
            may_be_empty: false,
            ..way
        };
        let r = plainly_beside(left, way, values, place);
        proof! {
            lemma_here(r, left, way, terms);
            assert forall|q: Asked, v: Value, vs: Seq<Value>| stood(q, way_is, v, vs) == #[trigger] stood(q, way, v, vs) by {}
        }
        return r;
    }
    // Every one of no values is in the set.
    let one = Way {
        may_be_empty: false,
        listed: false,
        ..way
    };
    let element = Term::element(VALUE);
    let each = plainly_beside(element, one, values, place);
    let made = place.put(Predicate::every(left, VALUE, each));
    let settled = Predicate::settle(made);
    let r = place.put(settled);
    proof! {
        assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger is_worth(w, left, q.row, v), are_worth(w, terms, q.row, vs), speaks_of(q, w, at)]
            speaks_of(q, w, at) && is_worth(w, left, q.row, v) && are_worth(w, terms, q.row, vs)
            implies true_when(w, r, at, stood(q, way, v, vs)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, stood(q, way, v, vs)) by {
                assert(says(settled.formal(), p));
                lemma_each_stands(q, w, made, p, left, element, each, VALUE@, way, terms, at, v, vs);
            }
        }
    }
    r
}

/// The number of the values that a side stands so beside is one.
#[verus_spec(r =>
    requires
        !way.may_be_empty,
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger is_worth(w, left, q.row, v), are_worth(w, values@, q.row, vs), speaks_of(q, w, at)]
            speaks_of(q, w, at) && is_worth(w, left, q.row, v) && are_worth(w, values@, q.row, vs)
                ==> true_when(w, r, at, just_one(vs, |c: Value| stood(q, way, v, seq![c]))),
)]
fn exactly_one(left: Term, way: Way, values: Vec<Term>, place: Place<'_>) -> Predicate {
    const VALUE: &str = "value";
    proof_decl! { let ghost terms = values@; }
    let element = Term::element(VALUE);
    let of = vec![element];
    proof_decl! { let ghost given = of@; }
    let holds = plainly_beside(left, way, of, place);
    let count = count_of(values, VALUE, holds);
    let number = Term::constant(Constant::Int(1));
    let one = vec![number];
    proof_decl! { let ghost ones = one@; }
    let equal = Way {
        asks: Asks::Eq,
        to: None,
        not: false,
        every: false,
        each: false,
        listed: false,
        may_be_empty: false,
    };
    let r = plainly_beside(count, equal, one, place);
    proof! {
        assert(given =~= seq![element]);
        assert(ones =~= seq![number]);
        assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger is_worth(w, left, q.row, v), are_worth(w, terms, q.row, vs), speaks_of(q, w, at)]
            speaks_of(q, w, at) && is_worth(w, left, q.row, v) && are_worth(w, terms, q.row, vs)
            implies true_when(w, r, at, just_one(vs, |c: Value| stood(q, way, v, seq![c]))) by {
            lemma_constant_worth(w, Constant::Int(1), number, at);
            lemma_counted(q, w, r, count, left, way, terms, VALUE@, holds, element, number, at, v, vs);
        }
    }
    r
}

#[verus_verify]
impl Sign {
    /// Whether it asks every value of a side, and not one of them.
    #[verus_spec(r =>
        ensures
            forall|sort: Sort| sort.ty == ty && sort.many == many ==> r == #[trigger] asks_every(sort, self),
    )]
    pub(super) fn asks_every(self, ty: Ty, many: Many) -> bool {
        match self {
            // A field of no known type may be a list.
            Self::In => {
                matches!(many, Many::List)
                    || (matches!(many, Many::One) && matches!(ty, Ty::Unknown))
            }
            Self::Ne => !matches!(many, Many::Ancestors),
            _ => false,
        }
    }
}

/// A side beside the constants of a comparison.
#[verus_spec(r =>
    ensures
        compares_so(r, left.term, sort_of(*left), op, test_in(asks, to), values@, false),
)]
fn with_modifier(
    left: &Operand,
    op: Operator,
    asks: Asks,
    to: Option<As>,
    values: Vec<Term>,
    place: Place<'_>,
) -> Predicate {
    let not = matches!(op.sign, Sign::Ne);
    let way = Way {
        asks,
        to,
        not,
        every: op.sign.asks_every(left.ty, left.many),
        each: match op.modifier {
            None | Some(Join::One) => not,
            Some(Join::Any) => false,
            Some(Join::All) => true,
        },
        listed: !matches!(left.many, Many::One),
        may_be_empty: left.may_be_empty && op.modifier.is_none(),
    };
    let of = left.term.again();
    proof_decl! { let ghost terms = values@; }
    let counts = matches!(op.modifier, Some(Join::One)) && values.len() != 1;
    let r = if counts {
        exactly_one(of, way, values, place)
    } else {
        beside(of, way, values, place)
    };
    proof! {
        let sort = sort_of(*left);
        assert(way_of(sort, op, asks, to, way));
        assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
            #![trigger is_worth(w, left.term, q.row, v), are_worth(w, terms, q.row, vs), speaks_of(q, w, at)]
            speaks_of(q, w, at) && is_worth(w, left.term, q.row, v) && are_worth(w, terms, q.row, vs)
            implies true_when(w, r, at, compared(q, sort, op, test_in(asks, to), v, vs)) by {
            lemma_again(w, left.term, of, q.row, v);
            lemma_way(q, sort, op, asks, to, way, v, vs);
        }
    }
    r
}

/// The same, with only the first of them where Falco reads no other.
#[verus_spec(r =>
    ensures
        compares_so(r, left.term, sort_of(*left), op, test_in(asks, to), values@, true),
)]
pub(super) fn beside_the_constants(
    left: &Operand,
    op: Operator,
    asks: Asks,
    to: Option<As>,
    mut values: Vec<Term>,
    place: Place<'_>,
) -> Predicate {
    let first = match left.many {
        Many::Nets => true,
        Many::Ends | Many::Ancestors => op.modifier.is_some(),
        Many::One | Many::List => false,
    };
    if first && !values.is_empty() {
        proof_decl! { let ghost terms = values@; }
        values.truncate(1);
        let alone = Operator {
            modifier: None,
            ..op
        };
        proof_decl! { let ghost one = values@; }
        let r = with_modifier(left, alone, asks, to, values, place);
        proof! {
            let sort = sort_of(*left);
            assert(reads_the_first(sort, op));
            assert forall|q: Asked, w: World, at: Scope, v: Value, vs: Seq<Value>|
                #![trigger is_worth(w, left.term, q.row, v), are_worth(w, terms, q.row, vs), speaks_of(q, w, at)]
                speaks_of(q, w, at) && is_worth(w, left.term, q.row, v) && are_worth(w, terms, q.row, vs)
                implies true_when(w, r, at, beside_constants(q, sort, op, test_in(asks, to), v, vs)) by {
                assert(is_worth(w, terms[0], q.row, vs[0]));
                assert(are_worth(w, one, q.row, seq![vs[0]]));
                assert(true_when(w, r, at, compared(q, sort, alone, test_in(asks, to), v, seq![vs[0]])));
            }
        }
        return r;
    }
    with_modifier(left, op, asks, to, values, place)
}
