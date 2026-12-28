//! What the nodes of an EQL sequence are written to say, and how the definition reads
//! them: the contracts of `sequence.rs` and `steps.rs` are in these words.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, each, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_field, lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, test};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{all, any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dir, Elements, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Context;
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::form::{Choice, Order, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{lemma_order, lemma_order_key, says_order};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_each, plain, tells, usual};

verus! {

// The columns a request names.
/// The field of the time: the request's, or `@timestamp`.
pub open spec fn time_field(context: Context<'_>) -> Text {
    match context.timestamp {
        Some(name) => name@,
        None => "@timestamp"@,
    }
}

/// The column of the time.
pub open spec fn time_column(context: Context<'_>) -> Text {
    column_of(time_field(context))
}

/// The column of the field that breaks ties, where the request names one.
pub open spec fn tie_column(context: Context<'_>) -> Option<Text> {
    match context.tiebreaker {
        Some(name) => Some(doubled(name@)),
        None => None,
    }
}

// What a step asks of its row beside the rows of other steps.
/// What holds of a row of a step, by where it is read.
pub type Holds = spec_fn(World, Scope) -> bool;

/// Whether a value is read as a predicate that holds exactly then, wherever it stands.
pub open spec fn tells_always(j: formal::Json, holds: Holds) -> bool {
    forall|p: means::Predicate, w: World, at: Scope|
        #![trigger says(j, p), tells(w, p, at, holds(w, at))]
        says(j, p) ==> tells(w, p, at, holds(w, at))
}

/// The name of step `n`: its number, from 1.
pub open spec fn name_of_step(n: int) -> Text {
    decimal((n + 1) as nat)
}

/// The row of step `n` beside the row that is asked; none where it has no row yet.
pub open spec fn row_at(at: Scope, n: int) -> Record {
    if at.of.contains_key(name_of_step(n)) {
        at.of[name_of_step(n)]
    } else {
        Seq::empty()
    }
}

/// What a column of a row holds.
pub open spec fn held(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// Whether a test of a module finds two times equal.
pub open spec fn is_same_time(w: World, own: Value, other: Value) -> bool {
    test(w.env, w.module.tokenizers, plain(means::Op::Eq, Case::Exact), own, seq![other]) is True
}

/// Whether a row is at another time than the row of each of these steps, by the column of
/// the time. A `None` among them is no step.
pub open spec fn is_apart_from(w: World, at: Scope, time: Text, steps: Seq<Option<usize>>) -> bool {
    forall|i: int|
        0 <= i < steps.len() && (#[trigger] steps[i]) is Some ==> !is_same_time(
            w,
            held(at.row, time),
            held(row_at(at, steps[i]->0 as int), time),
        )
}

/// That a row is at another time than the row of one step.
pub open spec fn apart_from_one(time: Text, n: int) -> Holds {
    |w: World, at: Scope| !is_same_time(w, held(at.row, time), held(row_at(at, n), time))
}

// The order.
/// A key of an order that goes up by a column.
pub open spec fn up_by(column: Text, missing: Place) -> means::OrderKey {
    means::OrderKey {
        by: means::Term::Field(column, None),
        dir: means::Choice::Set(Dir::Asc),
        missing: means::Choice::Set(missing),
    }
}

/// The time going up, and after it the column that breaks ties, the events without that
/// column where `untied` says.
pub open spec fn order_said(context: Context<'_>, untied: Place) -> Seq<means::OrderKey> {
    match tie_column(context) {
        Some(column) => seq![up_by(time_column(context), Place::First), up_by(column, untied)],
        None => seq![up_by(time_column(context), Place::First)],
    }
}

/// What is read of the order that is written is that.
pub proof fn lemma_order_said(of: Order, context: Context<'_>, untied: Place, o: means::Choice<Seq<means::OrderKey>>)
    requires
        says_order(of.formal(), o),
        of.0@.len() == order_said(context, untied).len(),
        forall|i: int| 0 <= i < of.0@.len() ==> is_key(#[trigger] of.0@[i], order_said(context, untied)[i]),
    ensures
        o == means::Choice::Set(order_said(context, untied)),
{
    lemma_order(of, o);
    let keys = o->Set_0;
    let said = order_said(context, untied);
    assert forall|i: int| 0 <= i < keys.len() implies #[trigger] keys[i] == said[i] by {
        let k = of.0@[i];
        assert(is_key(k, said[i]));
        lemma_order_key(k, keys[i]);
        let dir = said[i].dir->Set_0;
        let missing = said[i].missing->Set_0;
        dir.lemma_reads();
        missing.lemma_reads();
        assert(says_term(k.0.formal(), keys[i].by));
    }
    assert(keys =~= said);
}

/// Whether a key of a draft is written as this key of an order.
pub open spec fn is_key(k: (Term, Choice<Dir>, Choice<Place>), says: means::OrderKey) -> bool {
    &&& forall|x: means::Term| #[trigger] says_term(k.0.formal(), x) ==> x == says.by
    &&& says.dir matches means::Choice::Set(dir) && k.1.formal() == dir.formal()
    &&& says.missing matches means::Choice::Set(missing) && k.2.formal() == missing.formal()
}

/// A column of another step's row has what that row holds.
pub proof fn lemma_side_gives(w: World, x: means::Term, at: Scope, name: Text, side: Text, v: Value)
    requires
        x == means::Term::Field(name, Some(side)),
        v == held(if at.of.contains_key(side) {
            at.of[side]
        } else {
            Seq::empty()
        }, name),
    ensures
        gives(w, x, at, v),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == v) by {
        lemma_field(w, name, Some(side), here);
    }
}

/// A test for equal times says false exactly when the module does not find them equal.
pub proof fn lemma_apart(w: World, p: means::Test, at: Scope, own: Value, other: Value)
    requires
        usual(p),
        p.op is Eq,
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
        gives(w, p.test, at, own),
        p.values.len() == 1,
        gives(w, p.values[0], at, other),
    ensures
        tells(
            w,
            means::Predicate::Not(Box::new(means::Predicate::Test(p))),
            at,
            !is_same_time(w, own, other),
        ),
{
    reveal(tells);
    reveal(gives);
    let q = means::Predicate::Test(p);
    let not_q = means::Predicate::Not(Box::new(q));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, not_q, here) matches Ok(
        t,
    ) && (t is True <==> !is_same_time(w, own, other))) by {
        lemma_pred(w, q, here);
        lemma_pred(w, not_q, here);
        assert(alike(here.part(0), at));
        let values = nth_term(w, p.values, here.part(1));
        lemma_each(1, values);
        assert(alike(here.part(1).part(0), at));
        assert(values(0) is Ok);
        let of = each(1, values)->Ok_0;
        assert(values(0) == Ok::<Value, Stop>(of[0]));
        assert(of =~= seq![other]);
        lemma_same_test(w, p, own, seq![other]);
    }
}

/// A test that has the options of the usual test for equal values gives what that one
/// gives, which is never unknown.
proof fn lemma_same_test(w: World, p: means::Test, v: Value, values: Seq<Value>)
    requires
        usual(p),
        p.op is Eq,
        p.case == means::Choice::Set(Case::Exact),
        p.convert is None,
    ensures
        test(w.env, w.module.tokenizers, p, v, values) == test(
            w.env,
            w.module.tokenizers,
            plain(means::Op::Eq, Case::Exact),
            v,
            values,
        ),
        !(test(w.env, w.module.tokenizers, p, v, values) is Unknown),
{
    hide(compare);
    hide(any);
    hide(all);
    reveal(test);
    let same = plain(means::Op::Eq, Case::Exact);
    let own = w.module.tokenizers;
    let matching = |t: Value|
        {
            let each = compared_with(values, Elements::Any).map_values(
                |v: Value| compare(w.env, own, p, t, v),
            );
            if taken(w.env, p.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    let other = |t: Value|
        {
            let each = compared_with(values, Elements::Any).map_values(
                |v: Value| compare(w.env, own, same, t, v),
            );
            if taken(w.env, same.matches) is Any {
                any(each)
            } else {
                all(each)
            }
        };
    assert forall|t: Value| #[trigger] matching(t) == other(t) by {
        lemma_same_compare(w, p, same, t, compared_with(values, Elements::Any));
    }
    assert(matching =~= other);
}

/// Two tests with the same options of a comparison compare alike.
proof fn lemma_same_compare(w: World, p: means::Test, q: means::Test, t: Value, against: Seq<Value>)
    requires
        p.case == q.case,
        p.op == q.op,
        p.convert == q.convert,
    ensures
        against.map_values(|b: Value| compare(w.env, w.module.tokenizers, p, t, b))
            == against.map_values(|b: Value| compare(w.env, w.module.tokenizers, q, t, b)),
{
    assert(against.map_values(|b: Value| compare(w.env, w.module.tokenizers, p, t, b))
        =~= against.map_values(|b: Value| compare(w.env, w.module.tokenizers, q, t, b)));
}

} // verus!
