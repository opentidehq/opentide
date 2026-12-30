//! The bridge from `opentide_semantics::algebra` to `told`'s words: what two
//! predicates that give the same at every place tell and come to alike, what
//! one part is through `all_of`, `any_of` and `in_order`, the rows `kept`, and
//! a `Choose` of cases.
//!
//! `algebra` states its equalities over `opentide-semantics`' own functions
//! (`equal_pred`, `Seq::filter`, `all`, `any`). A translation proof speaks in
//! `tells`, `comes_to`, `gives` and `kept`, which are this crate's words. This
//! file turns the one into the other, once, so that a language cites
//! `algebra::lemma_equal_tells(..)` instead of proving it again.
//!
//! | Fact | Lemma |
//! | --- | --- |
//! | predicates that give the same tell and come to the same, terms that give the same give the same | `lemma_equal_tells`, `lemma_equal_comes`, `lemma_equal_gives` |
//! | one part through `all_of`, `any_of` and `in_order` | `lemma_all_of_one`, `lemma_in_order_one` |
//! | the rows `kept`: none, equal tests, either order, some, a row more, the two halves of a `case` | `lemma_kept_none`, `lemma_kept_agree`, `lemma_kept_either`, `lemma_kept_some`, `lemma_kept_push`, `lemma_kept_parts` |
//! | a `Choose` of n cases, the first that is so | `lemma_choose_gives` |
//!
//! Only ghost code: a normal build has none of it. Every lemma is called by its
//! path (`algebra::lemma_kept_push(..)`), never glob-imported.
use opentide_semantics::algebra::{kleene, preds, seqs};
use opentide_semantics::env::{Fate, Scope, Stop, Table, Tuple, each};
use opentide_semantics::meaning::{World, first_case, pred, term};
use opentide_semantics::module as means;
use opentide_semantics::sources;
use opentide_semantics::spelled::lemma_choose;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Value};
use vstd::prelude::*;

use super::exact::{May, all_of, any_of, comes_to, drawn, in_order, joined_all, joined_any};
use super::{alike, gives, kept, tells};

verus! {

/// Predicates that give the same at every place tell the same.
pub proof fn lemma_equal_tells(
    w: World,
    p: means::Predicate,
    q: means::Predicate,
    at: Scope,
    holds: bool,
)
    requires
        preds::equal_pred(w, p, q),
        tells(w, q, at, holds),
    ensures
        tells(w, p, at, holds),
{
    reveal(tells);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(t)
        && (t is True <==> holds)) by {
        assert(pred(w, p, here) == pred(w, q, here));
    }
}

/// Predicates that give the same at every place come to the same.
pub proof fn lemma_equal_comes(
    w: World,
    p: means::Predicate,
    q: means::Predicate,
    at: Scope,
    may: May,
)
    requires
        preds::equal_pred(w, p, q),
        comes_to(w, q, at, may),
    ensures
        comes_to(w, p, at, may),
{
    reveal(comes_to);
    assert forall|here: Scope| #[trigger] alike(here, at) implies may(pred(w, p, here)) by {
        assert(pred(w, p, here) == pred(w, q, here));
    }
}

/// Terms that give the same at every place give the same.
pub proof fn lemma_equal_gives(w: World, x: means::Term, y: means::Term, at: Scope, v: Value)
    requires
        preds::equal_term(w, x, y),
        gives(w, y, at, v),
    ensures
        gives(w, x, at, v),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == v) by {
        assert(term(w, x, here) == term(w, y, here));
    }
}

/// The truth values of one part are that one, or the stop of it.
pub proof fn lemma_in_order_one(f: Fate<Truth>)
    ensures
        in_order(seq![f]) == match f {
            Ok(t) => Ok::<Seq<Truth>, Stop>(seq![t]),
            Err(s) => Err(s),
        },
{
    let one = |i: int| seq![f][i];
    assert(one(0) == f);
    assert(each(0nat, one) == Ok::<Seq<Truth>, Stop>(Seq::empty()));
    assert(each(1nat, one) == match f {
        Ok(t) => Ok::<Seq<Truth>, Stop>(Seq::<Truth>::empty().push(t)),
        Err(s) => Err(s),
    });
    if let Ok(t) = f {
        assert(Seq::<Truth>::empty().push(t) =~= seq![t]);
    }
}

/// `all` and `any` of one part come to what that part may.
pub proof fn lemma_all_of_one(may: May)
    ensures
        forall|f: Fate<Truth>| #[trigger] all_of(seq![may])(f) == may(f),
        forall|f: Fate<Truth>| #[trigger] any_of(seq![may])(f) == may(f),
{
    assert forall|f: Fate<Truth>| #[trigger] all_of(seq![may])(f) == may(f) by {
        lemma_one_of(may, f);
    }
    assert forall|f: Fate<Truth>| #[trigger] any_of(seq![may])(f) == may(f) by {
        lemma_one_of(may, f);
    }
}

/// What `all` and `any` of the one outcome of a part join to is that outcome.
proof fn lemma_joined_one(f: Fate<Truth>)
    ensures
        joined_all(seq![f]) == f,
        joined_any(seq![f]) == f,
{
    lemma_in_order_one(f);
    if let Ok(t) = f {
        kleene::lemma_one(t);
    }
}

/// One part is `all_of` and `any_of` itself, at each outcome.
proof fn lemma_one_of(may: May, f: Fate<Truth>)
    ensures
        all_of(seq![may])(f) == may(f),
        any_of(seq![may])(f) == may(f),
{
    if may(f) {
        let fates = seq![f];
        assert(drawn(seq![may], fates));
        lemma_joined_one(f);
    }
    if all_of(seq![may])(f) {
        let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
            drawn(seq![may], fates) && f == joined_all(fates);
        assert(fates =~= seq![fates[0]]);
        lemma_joined_one(fates[0]);
        assert(may(fates[0]));
    }
    if any_of(seq![may])(f) {
        let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
            drawn(seq![may], fates) && f == joined_any(fates);
        assert(fates =~= seq![fates[0]]);
        lemma_joined_one(fates[0]);
        assert(may(fates[0]));
    }
}

/// Where no row is so, none is kept.
pub proof fn lemma_kept_none(rows: Table, holds: spec_fn(Record) -> bool)
    requires
        forall|i: int| 0 <= i < rows.len() ==> !holds(#[trigger] rows[i].row),
    ensures
        kept(rows, holds) == Seq::<Tuple>::empty(),
{
    let f = |one: Tuple| holds(one.row);
    seqs::lemma_filter_none(rows, f);
}

/// Tests that agree on every row keep the same rows.
pub proof fn lemma_kept_agree(rows: Table, a: spec_fn(Record) -> bool, b: spec_fn(Record) -> bool)
    requires
        forall|i: int| 0 <= i < rows.len() ==> a(#[trigger] rows[i].row) == b(rows[i].row),
    ensures
        kept(rows, a) == kept(rows, b),
{
    let f = |one: Tuple| a(one.row);
    let g = |one: Tuple| b(one.row);
    sources::kept_agree(rows, f, g);
}

/// Which test keeps first says nothing.
pub proof fn lemma_kept_either(rows: Table, a: spec_fn(Record) -> bool, b: spec_fn(Record) -> bool)
    ensures
        kept(kept(rows, a), b) == kept(kept(rows, b), a),
{
    let f = |one: Tuple| a(one.row);
    let g = |one: Tuple| b(one.row);
    sources::kept_either(rows, f, g);
}

/// Some row is kept exactly when some row is so.
pub proof fn lemma_kept_some(rows: Table, holds: spec_fn(Record) -> bool)
    ensures
        kept(rows, holds).len() > 0 <==> exists|j: int|
            0 <= j < rows.len() && holds(#[trigger] rows[j].row),
{
    let f = |one: Tuple| holds(one.row);
    seqs::lemma_filter_some(rows, f);
    if exists|j: int| 0 <= j < rows.len() && holds(#[trigger] rows[j].row) {
        let j = choose|j: int| 0 <= j < rows.len() && holds(#[trigger] rows[j].row);
        assert(f(rows[j]));
    }
}

/// A row more is kept when it is so, and is left out when it is not.
pub proof fn lemma_kept_push(rows: Table, one: Tuple, holds: spec_fn(Record) -> bool)
    ensures
        kept(rows.push(one), holds) == if holds(one.row) {
            kept(rows, holds).push(one)
        } else {
            kept(rows, holds)
        },
{
    let f = |t: Tuple| holds(t.row);
    seqs::lemma_filter_push(rows, one, f);
}

/// The rows that are so and those that are not, together, are the rows: a
/// `case` that sends each row to one side loses none and doubles none.
pub proof fn lemma_kept_parts(rows: Table, holds: spec_fn(Record) -> bool)
    ensures
        (kept(rows, holds) + kept(rows, |r: Record| !holds(r))).to_multiset() == rows.to_multiset(),
    decreases rows.len(),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    let not = |r: Record| !holds(r);
    if rows.len() == 0 {
        assert(rows =~= Seq::<Tuple>::empty());
        assert(kept(rows, holds) =~= Seq::<Tuple>::empty());
        assert(kept(rows, not) =~= Seq::<Tuple>::empty());
        assert((kept(rows, holds) + kept(rows, not)) =~= Seq::<Tuple>::empty());
    } else {
        let t = rows.drop_last();
        let x = rows.last();
        lemma_kept_parts(t, holds);
        assert(t.push(x) =~= rows);
        lemma_kept_push(t, x, holds);
        lemma_kept_push(t, x, not);
        vstd::seq_lib::lemma_multiset_commutative(kept(t, holds), kept(t, not));
        if holds(x.row) {
            vstd::seq_lib::lemma_multiset_commutative(kept(t, holds).push(x), kept(t, not));
            assert(kept(t, holds).push(x).to_multiset() =~= kept(t, holds).to_multiset().insert(x));
        } else {
            vstd::seq_lib::lemma_multiset_commutative(kept(t, holds), kept(t, not).push(x));
            assert(kept(t, not).push(x).to_multiset() =~= kept(t, not).to_multiset().insert(x));
        }
        assert(t.push(x).to_multiset() =~= t.to_multiset().insert(x));
    }
}

/// The cases of a `Choose` from number `i` on pick case `k`, the first whose
/// predicate is so, and nothing before `k` is.
proof fn lemma_first_from(
    w: World,
    cases: Seq<(means::Predicate, means::Term)>,
    at: Scope,
    here: Scope,
    k: int,
    holds: Seq<bool>,
    v: Value,
    i: nat,
)
    requires
        alike(here, at),
        holds.len() == cases.len(),
        forall|j: int| 0 <= j < cases.len() ==> tells(w, #[trigger] cases[j].0, at, holds[j]),
        i <= k <= cases.len(),
        forall|j: int| i <= j < k ==> !holds[j],
        k < cases.len() ==> holds[k] && gives(w, cases[k].1, at, v),
    ensures
        first_case(w, cases, here, i) == if k < cases.len() {
            Ok::<Option<Value>, Stop>(Some(v))
        } else {
            Ok::<Option<Value>, Stop>(None)
        },
    decreases k - i,
{
    reveal_with_fuel(first_case, 2);
    if i < cases.len() {
        let part = here.part(i);
        assert(alike(part, at));
        assert(tells(w, cases[i as int].0, at, holds[i as int]));
        reveal(tells);
        if i < k {
            lemma_first_from(w, cases, at, here, k, holds, v, i + 1);
        } else {
            reveal(gives);
        }
    }
}

/// A `Choose` gives the value of the first case whose predicate is so, or what
/// stands after the cases when none is (`missing` if nothing does).
pub proof fn lemma_choose_gives(
    w: World,
    cases: Seq<(means::Predicate, means::Term)>,
    otherwise: Option<Box<means::Term>>,
    at: Scope,
    k: int,
    holds: Seq<bool>,
    v: Value,
)
    requires
        holds.len() == cases.len(),
        forall|i: int| 0 <= i < cases.len() ==> tells(w, #[trigger] cases[i].0, at, holds[i]),
        0 <= k <= cases.len(),
        forall|i: int| 0 <= i < k ==> !holds[i],
        k < cases.len() ==> holds[k] && gives(w, cases[k].1, at, v),
        k == cases.len() ==> match otherwise {
            Some(x) => gives(w, *x, at, v),
            None => v == Value::Missing,
        },
    ensures
        gives(w, means::Term::Choose(cases, otherwise), at, v),
{
    reveal(gives);
    let x = means::Term::Choose(cases, otherwise);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == v) by {
        lemma_choose(w, cases, otherwise, here);
        lemma_first_from(w, cases, at, here, k, holds, v, 0);
        if k == cases.len() {
            if let Some(y) = otherwise {
                assert(alike(here.part(cases.len()), at));
            }
        }
    }
}

// The lemmas of `first_in`, the first rows of a table in an order, join here
// with `opentide_semantics::algebra::orders`.
} // verus!
