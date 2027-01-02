//! What an `INLINE STATS` finds for a row: of the groups, those whose keys are among the
//! row's own, and of each aggregate the values that they have, each value of a list.
//!
//! Verus: proved in #5242
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::{aggregated, by_row, when_empty};
use opentide_semantics::env::{Env, Scope, Stop, Table, Tuple, each, is_order};
use opentide_semantics::function::present;
use opentide_semantics::keys::{Group, as_keys, choices, different_keys, product, those};
use opentide_semantics::meaning::{World, pred, table};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_pred, nth_term};
use opentide_semantics::test::{compare, compared_with, lemma_compared_alone, stands_for, test};
use opentide_semantics::truth::{Truth, any};
use opentide_semantics::value::{Record, Text, Value, column, key, listed, one, over};
use opentide_semantics::words::{As, Case, Elements, ListKey, MissingKey, OnEmpty, Quantor};
use vstd::prelude::*;

use super::super::super::columns_proof::flat;
use super::super::super::staged::lemma_filter_rows;
use super::super::super::stages::{in_any_order, read_values, reordered, shaped};
use super::super::super::stats_values::lemma_present_taken;
use crate::told::groups::each::{
    are_groups, elements_of, is_exactly, is_row_each, is_told, lemma_group_each, read_each,
    read_of, reads_as,
};
use crate::told::groups::{counted, keys_by, keys_in};
use crate::told::rows::within;
use crate::told::{alike, gives, lemma_all_tells, lemma_each, lemma_plain_gives, tells};

verus! {

// The keys -------------------------------------------------------------------------
/// Whether a value is one of those that a row has of a key: the value, or an element of a
/// list; a null is one like another.
pub(in crate::esql) open spec fn is_among(c: Value, v: Value) -> bool {
    exists|i: int|
        0 <= i < choices(v, ListKey::Each).len() && key(#[trigger] choices(v, ListKey::Each)[i])
            == key(c)
}

/// Whether a predicate asks that of a column and of what is passed in under its name.
pub(super) open spec fn is_key_test(p: means::Predicate, name: Text) -> bool {
    p matches means::Predicate::Test(t) && {
        &&& t.test == means::Term::Field(name, None)
        &&& t.values == seq![means::Term::Param(name)]
        &&& t.op is Eq
        &&& t.convert is None
        &&& t.case == means::Choice::Set(Case::Exact)
        &&& t.matches == means::Choice::Set(Quantor::Any)
        &&& t.elements == means::Choice::Set(Elements::Any)
        &&& t.negated == means::Choice::Set(false)
        &&& t.missing == means::Choice::Set(Truth::False)
        &&& t.both_missing == means::Choice::Set(Truth::True)
    }
}

/// A value stands for what a key takes of it, if it is no empty list.
proof fn lemma_stands(v: Value)
    requires
        one(v) != Value::List(Seq::empty()),
    ensures
        stands_for(v) == choices(v, ListKey::Each),
{
    if let Value::List(items) = one(v) {
        if items.len() == 0 {
            assert(items =~= Seq::empty());
        }
    }
}

/// One value is equal to one other where they are one key.
proof fn lemma_equal(e: Env, own: Map<Text, Text>, p: means::Test, name: Text, c: Value, x: Value)
    requires
        is_key_test(means::Predicate::Test(p), name),
        !(one(c) is List),
    ensures
        compare(e, own, p, one(c), x) is True <==> !(one(c) is Missing) && key(x) == key(c),
{
    opentide_semantics::value::lemma_one_is_the_same_key(c);
    opentide_semantics::value::lemma_one_is_the_same_key(x);
    assert(one(one(c)) == one(c));
    assert(key(Value::List(Seq::<Value>::empty())) is List);
    let b = one(x);
    lemma_one_again(x);
    assert(key(b) is Missing <==> b is Missing);
}

/// What stands for a value stands for itself.
proof fn lemma_one_again(v: Value)
    ensures
        one(one(v)) == one(v),
        one(v) matches Value::List(items) ==> items.len() != 1,
    decreases v,
{
    reveal_with_fuel(one, 2);
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_again(items[0]);
        }
    }
}

/// The test of one key, which holds where it is among those of the row.
proof fn lemma_key_test(
    e: Env,
    own: Map<Text, Text>,
    p: means::Test,
    name: Text,
    c: Value,
    v: Value,
)
    requires
        is_key_test(means::Predicate::Test(p), name),
        !(one(c) is List),
        one(v) != Value::List(Seq::empty()),
    ensures
        test(e, own, p, c, seq![v]) is True <==> is_among(c, v),
{
    hide(compare);
    reveal(test);
    let against = compared_with(seq![v], Elements::Any);
    lemma_compared_alone(v);
    lemma_stands(v);
    let all = choices(v, ListKey::Each);
    assert(against == all);
    let each = against.map_values(|x: Value| compare(e, own, p, one(c), x));
    opentide_semantics::value::lemma_one_is_the_same_key(c);
    assert(key(one(c)) is Missing <==> one(c) is Missing);
    assert forall|i: int| 0 <= i < all.len() implies each[i] is True <==> !(one(c) is Missing)
        && key(#[trigger] all[i]) == key(c) by {
        lemma_equal(e, own, p, name, c, all[i]);
    }
    assert forall|i: int| 0 <= i < all.len() implies ((#[trigger] all[i]) is Missing <==> key(
        all[i],
    ) is Missing) by {
        // Each is what one value stands for, so a list of one null is not among them.
        if let Value::List(items) = one(v) {
            lemma_one_again(items[i]);
            lemma_missing_key(items[i]);
        } else {
            lemma_one_again(v);
            lemma_missing_key(v);
        }
    }
    if is_among(c, v) {
        let i = choose|i: int| 0 <= i < all.len() && key(#[trigger] all[i]) == key(c);
        if one(c) is Missing {
            assert(against[i] is Missing);
        } else {
            assert(each[i] is True);
            assert(each.contains(each[i]));
        }
    }
    if test(e, own, p, c, seq![v]) is True {
        if one(c) is Missing && exists|i: int|
            0 <= i < against.len() && (#[trigger] against[i]) is Missing {
            let i = choose|i: int| 0 <= i < against.len() && (#[trigger] against[i]) is Missing;
            assert(key(all[i]) == key(c));
        } else {
            assert(each.contains(Truth::True)) by {
                assert(against.len() > 0);
            }
            let i = choose|i: int| 0 <= i < each.len() && each[i] == Truth::True;
            assert(key(all[i]) == key(c));
        }
    }
}

/// A value is null where its key is.
proof fn lemma_missing_key(v: Value)
    ensures
        one(v) is Missing <==> key(one(v)) is Missing,
{
    lemma_one_again(v);
}

// What each aggregate finds ----------------------------------------------------------
/// What the elements of a value give, but for the nulls, whichever way they are taken.
proof fn lemma_elements(v: Value)
    requires
        flat(v),
    ensures
        present(elements_of(true, v)) == present(
            if one(v) is Missing {
                Seq::empty()
            } else {
                listed(one(v))
            },
        ),
{
    reveal_with_fuel(Seq::filter, 2);
    let read = elements_of(true, v);
    match v {
        Value::List(items) => {
            assert(read =~= items) by {
                assert forall|i: int| 0 <= i < items.len() implies read[i] == items[i] by {
                    assert(!(items[i] is List));
                }
            }
            if items.len() == 1 {
                assert(!(items[0] is List));
                assert(one(v) == items[0]);
                assert(items =~= seq![items[0]]);
                if items[0] is Missing {
                    assert(items.drop_last() =~= Seq::<Value>::empty());
                    assert(present(items) =~= Seq::<Value>::empty());
                }
            }
        },
        _ => {
            assert(read =~= seq![v]);
            assert(seq![v].drop_last() =~= Seq::<Value>::empty());
            if v is Missing {
                assert(present(seq![v]) =~= Seq::<Value>::empty());
            }
        },
    }
}

/// The values that are there of two runs of values.
proof fn lemma_present_two(a: Seq<Value>, b: Seq<Value>)
    ensures
        present(a + b) == present(a) + present(b),
    decreases b.len(),
{
    reveal(Seq::filter);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(present(a) + present(b) =~= present(a));
    } else {
        lemma_present_two(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(present(a + b) =~= present(a) + present(b));
    }
}

/// What is read of some rows, but for the nulls, is what the query reads of their values.
proof fn lemma_read_there(
    rows: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    values: Seq<Value>,
)
    requires
        values.len() == members.len(),
        forall|k: int|
            0 <= k < members.len() ==> one(#[trigger] values[k]) == one(
                value(rows[members[k]].row),
            ),
        forall|k: int| 0 <= k < members.len() ==> flat(value(rows[#[trigger] members[k]].row)),
    ensures
        present(read_of(true, rows, members, value)) == present(read_values(values)),
        forall|i: int|
            0 <= i < read_of(true, rows, members, value).len() ==> is_single(
                #[trigger] read_of(true, rows, members, value)[i],
            ),
    decreases members.len(),
{
    if members.len() == 0 {
        assert(values =~= Seq::<Value>::empty());
    } else {
        let less = members.drop_last();
        let last = members.len() - 1;
        let before = values.drop_last();
        assert forall|k: int| 0 <= k < less.len() implies one(#[trigger] before[k]) == one(
            value(rows[less[k]].row),
        ) by {
            assert(before[k] == values[k] && less[k] == members[k]);
        }
        assert forall|k: int| 0 <= k < less.len() implies flat(
            value(rows[#[trigger] less[k]].row),
        ) by {
            assert(less[k] == members[k]);
        }
        lemma_read_there(rows, less, value, before);
        let v = value(rows[members.last()].row);
        assert(members.last() == members[last] && values.last() == values[last]);
        assert(flat(value(rows[members[last]].row)));
        lemma_elements(v);
        let more = if one(v) is Missing {
            Seq::empty()
        } else {
            listed(one(v))
        };
        lemma_present_two(read_of(true, rows, less, value), elements_of(true, v));
        lemma_present_two(read_values(before), more);
        assert(one(values.last()) == one(v));
        let (front, back) = (read_of(true, rows, less, value), elements_of(true, v));
        let all = read_of(true, rows, members, value);
        assert(all == front + back);
        assert forall|i: int| 0 <= i < all.len() implies is_single(#[trigger] all[i]) by {
            if i < front.len() {
                assert(all[i] == front[i]);
            } else {
                assert(all[i] == back[i - front.len()]);
            }
        }
    }
}

/// Whether a value is no list and no map.
pub(super) open spec fn is_single(v: Value) -> bool {
    !(v is List || v is Map)
}

/// What is there of some values is among them.
proof fn lemma_present_within(s: Seq<Value>)
    ensures
        forall|i: int| 0 <= i < present(s).len() ==> s.contains(#[trigger] present(s)[i]),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        lemma_present_within(less);
        let (out, fewer) = (present(s), present(less));
        assert forall|i: int| 0 <= i < out.len() implies s.contains(#[trigger] out[i]) by {
            if i < fewer.len() {
                assert(out[i] == fewer[i]);
                let k = choose|k: int| 0 <= k < less.len() && less[k] == fewer[i];
                assert(s[k] == out[i]);
            } else {
                assert(out[i] == s[s.len() - 1]);
            }
        }
    }
}

/// Whether an aggregate gathers the values of a column, each of a list, under its name.
pub(super) open spec fn is_gathering(a: means::Aggregate, name: Text) -> bool {
    &&& a.name == name
    &&& a.agg is List
    &&& a.of == Some(means::Term::Field(name, None))
    &&& a.condition is None
    &&& a.each
    &&& a.order is None && a.max is None && a.estimate is None
    &&& a.empty == Some(Value::Missing)
}

/// What is there of a column of a row.
pub(in crate::esql) open spec fn at_name(name: Text) -> spec_fn(Record) -> Value {
    |r: Record| one(column(Value::Map(r), name))
}

/// What such an aggregate says of some rows holds their values, in some order.
proof fn lemma_gathers(
    e: Env,
    a: means::Aggregate,
    name: Text,
    rows: Table,
    members: Seq<int>,
    value: spec_fn(Record) -> Value,
    values: Seq<Value>,
    v: Value,
)
    requires
        is_gathering(a, name),
        is_told(e, a, rows, members, Some(value), v),
        values.len() == members.len(),
        forall|k: int|
            0 <= k < members.len() ==> one(#[trigger] values[k]) == one(
                value(rows[members[k]].row),
            ),
        forall|k: int| 0 <= k < members.len() ==> flat(value(rows[#[trigger] members[k]].row)),
    ensures
        has_these(values, v),
        flat(v),
{
    assert(is_exactly(e, a, rows, members, Some(value), v));
    let all = read_of(true, rows, members, value);
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, read_of(a.each, rows, members, value).len()) && {
            let every = order.map_values(|i: int| read_of(a.each, rows, members, value)[i]);
            v == aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| all[i]);
    assert(every =~= order.map_values(|i: int| read_of(a.each, rows, members, value)[i]));
    let read = present(every);
    lemma_read_there(rows, members, value, values);
    lemma_present_taken(all, order);
    let want = present(read_values(values));
    assert(read.to_multiset() == want.to_multiset());
    let places = crate::told::groups::each::beside::lemma_order_between(read, want);
    assert(reordered(want, read));
    assert(in_any_order(want, shaped(read)));
    assert(when_empty(a) is Missing);
    if read.len() == 1 {
        assert(one(Value::List(read)) == one(read[0])) by {
            reveal_with_fuel(one, 2);
        }
    }
    assert(one(v) == one(shaped(read)));
    assert(flat(v)) by {
        lemma_present_within(every);
        assert forall|i: int| 0 <= i < read.len() implies is_single(#[trigger] read[i]) by {
            assert(every.contains(read[i]));
            let k = choose|k: int| 0 <= k < every.len() && every[k] == read[i];
            assert(0 <= order[k] < all.len());
            assert(is_single(all[order[k]]));
        }
    }
}

// The plan of a row ------------------------------------------------------------------
/// What a parameter is worth where it is passed in.
pub(super) proof fn lemma_passed(w: World, name: Text, at: Scope, v: Value)
    requires
        at.params.contains_key(name) && at.params[name] == v,
    ensures
        gives(w, means::Term::Param(name), at, v),
{
    reveal(gives);
    broadcast use opentide_semantics::spelled::lemma_param;

}

/// The test of one key tells whether the key of a group is among the row's.
proof fn lemma_key_tells(w: World, p: means::Predicate, name: Text, at: Scope, v: Value)
    requires
        is_key_test(p, name),
        at.params.contains_key(name) && at.params[name] == v,
        !(one(column(Value::Map(at.row), name)) is List),
        one(v) != Value::List(Seq::empty()),
    ensures
        tells(w, p, at, is_among(at_name(name)(at.row), v)),
{
    reveal(tells);
    reveal(gives);
    let t = p->Test_0;
    let c = at_name(name)(at.row);
    lemma_one_again(column(Value::Map(at.row), name));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(w, p, here) matches Ok(said)
        && (said is True <==> is_among(c, v))) by {
        lemma_pred(w, p, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1).part(0), at));
        lemma_plain_gives(w, t.test, at, c);
        lemma_passed(w, name, at, v);
        let f = nth_term(w, t.values, here.part(1));
        assert(t.values[0] == means::Term::Param(name));
        assert(f(0) == Ok::<Value, Stop>(v));
        assert(t.values.len() == 1);
        lemma_each(1, f);
        let of = each(1, f)->Ok_0;
        assert(of =~= seq![v]);
        lemma_key_test(w.env, w.module.tokenizers, t, name, c, v);
    }
}

/// Whether each of the keys of a group is among the row's.
pub(in crate::esql) open spec fn meets_all(row: Record, names: Seq<Text>, of: Seq<Value>) -> bool {
    forall|k: int| 0 <= k < names.len() ==> is_among(#[trigger] at_name(names[k])(row), of[k])
}

/// The places of the groups that a row is in.
pub(in crate::esql) open spec fn places_of(groups: Table, names: Seq<Text>, of: Seq<Value>) -> Seq<
    int,
> {
    Seq::new(groups.len(), |g: int| g).filter(|g: int| meets_all(groups[g].row, names, of))
}

/// The places of the rows that hold.
pub(super) open spec fn held(rows: Table, holds: spec_fn(Record) -> bool) -> Seq<int> {
    Seq::new(rows.len(), |g: int| g).filter(|g: int| holds(rows[g].row))
}

/// The rows that hold are those at the places that do.
proof fn lemma_held_places(rows: Table, holds: spec_fn(Record) -> bool)
    ensures
        rows.filter(|one: Tuple| holds(one.row)) == held(rows, holds).map_values(|g: int| rows[g]),
        forall|i: int|
            0 <= i < held(rows, holds).len() ==> 0 <= #[trigger] held(rows, holds)[i] < rows.len(),
    decreases rows.len(),
{
    reveal(Seq::filter);
    let all = Seq::new(rows.len(), |g: int| g);
    let by_row = |one: Tuple| holds(one.row);
    let by_place = |g: int| holds(rows[g].row);
    if rows.len() > 0 {
        let less = rows.drop_last();
        let few = Seq::new(less.len(), |g: int| g);
        let below = |g: int| holds(less[g].row);
        lemma_held_places(less, holds);
        assert(all.drop_last() =~= few);
        lemma_places_agree(few, by_place, below);
        let kept = few.filter(below);
        assert(all.filter(by_place) =~= if holds(rows.last().row) {
            kept.push(all.last())
        } else {
            kept
        });
        assert(kept == held(less, holds));
        assert(kept.map_values(|g: int| rows[g]) =~= kept.map_values(|g: int| less[g]));
        assert(rows.filter(by_row) =~= all.filter(by_place).map_values(|g: int| rows[g]));
    } else {
        assert(rows.filter(by_row) =~= all.filter(by_place).map_values(|g: int| rows[g]));
    }
}

/// Two ways to choose that agree on some numbers choose the same of them.
pub(super) proof fn lemma_places_agree(
    of: Seq<int>,
    a: spec_fn(int) -> bool,
    b: spec_fn(int) -> bool,
)
    requires
        forall|i: int| 0 <= i < of.len() ==> a(#[trigger] of[i]) == b(of[i]),
    ensures
        of.filter(a) == of.filter(b),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies a(#[trigger] less[i]) == b(less[i]) by {
            assert(less[i] == of[i]);
        }
        lemma_places_agree(less, a, b);
        assert(of.last() == of[of.len() - 1]);
    }
}

/// Whether a plan gathers, of a table that it is given, the rows whose keys are among those
/// passed in.
pub(super) open spec fn is_finding(
    p: means::Plan,
    input: means::Plan,
    keys: Seq<Text>,
    names: Seq<Text>,
) -> bool {
    &&& p matches means::Plan::Group {
        input: below,
        names: none,
        keys: by,
        aggs,
        max_groups,
        on_empty,
        ..
    } && {
        &&& none.len() == 0 && by.terms.len() == 0 && by.missing is None
        &&& by.list matches means::Choice::Set(list) && !(list is Every)
        &&& max_groups is None
        &&& on_empty == Some(means::Choice::Set(OnEmpty::Row))
        &&& aggs.len() == names.len()
        &&& forall|k: int| 0 <= k < names.len() ==> is_gathering(#[trigger] aggs[k], names[k])
        &&& *below matches means::Plan::Filter { input: of, condition } && {
            &&& *of == input
            &&& condition matches means::Predicate::All(ps) && ps.len() == keys.len() && forall|
                k: int,
            |
                0 <= k < keys.len() ==> is_key_test(#[trigger] ps[k], keys[k])
        }
    }
}

/// What some rows have under a name.
pub(in crate::esql) open spec fn values_at(groups: Table, places: Seq<int>, name: Text) -> Seq<
    Value,
> {
    places.map_values(|g: int| at_name(name)(groups[g].row))
}

/// Whether a value holds some values, each of a list and no null, in some order.
pub(in crate::esql) open spec fn has_these(values: Seq<Value>, v: Value) -> bool {
    exists|x: Value| #[trigger] in_any_order(present(read_values(values)), x) && one(v) == one(x)
}

/// What a row of an `INLINE STATS` finds under each name: the values that its groups have.
pub(in crate::esql) open spec fn is_found(
    groups: Table,
    places: Seq<int>,
    names: Seq<Text>,
    said: Seq<Value>,
) -> bool {
    &&& said.len() == names.len()
    &&& forall|k: int|
        0 <= k < names.len() ==> has_these(values_at(groups, places, names[k]), #[trigger] said[k])
            && flat(said[k])
}

/// The one row that the plan gives for a row whose keys are passed in.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_finding(
    w: World,
    p: means::Plan,
    input: means::Plan,
    keys: Seq<Text>,
    names: Seq<Text>,
    at: Scope,
    groups: Table,
    of: Seq<Value>,
) -> (t: Tuple)
    requires
        is_finding(p, input, keys, names),
        forall|there: Scope| #[trigger] table(w, input, there) == Ok::<Table, Stop>(groups),
        of.len() == keys.len(),
        forall|k: int|
            0 <= k < keys.len() ==> at.params.contains_key(#[trigger] keys[k]) && at.params[keys[k]]
                == of[k] && one(of[k]) != Value::List(Seq::empty()),
        forall|g: int, k: int|
            0 <= g < groups.len() && 0 <= k < keys.len() ==> !(#[trigger] at_name(keys[k])(
                groups[g].row,
            ) is List),
        forall|g: int, k: int|
            0 <= g < groups.len() && 0 <= k < names.len() ==> flat(
                #[trigger] at_name(names[k])(groups[g].row),
            ),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(seq![t]),
        t.behind == opentide_semantics::env::behind(
            places_of(groups, keys, of).map_values(|g: int| groups[g]),
        ),
        exists|said: Seq<Value>| #[trigger]
            is_found(groups, places_of(groups, keys, of), names, said) && t.row == over(
                over(Seq::empty(), Seq::empty()),
                Seq::new(names.len(), |k: int| (names[k], said[k])),
            ),
{
    hide(is_told);
    let (below, aggs) = (p->Group_input, p->Group_aggs);
    let condition = below->Filter_condition;
    let ps = condition->All_0;
    let holds = |r: Record| meets_all(r, keys, of);
    let under = at.part(0);
    assert forall|g: int| 0 <= g < groups.len() implies #[trigger] tells(
        w,
        condition,
        under.part(9).on(g as nat, groups[g].row),
        holds(groups[g].row),
    ) by {
        let here = under.part(9).on(g as nat, groups[g].row);
        let hold = Seq::new(keys.len(), |k: int| is_among(at_name(keys[k])(here.row), of[k]));
        assert forall|k: int| 0 <= k < ps.len() implies tells(
            w,
            #[trigger] ps[k],
            here,
            hold[k],
        ) by {
            assert(here.params == at.params);
            assert(!(at_name(keys[k])(groups[g].row) is List));
            lemma_key_tells(w, ps[k], keys[k], here, of[k]);
        }
        lemma_all_tells(w, ps, here, hold);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == holds(here.row)) by {
            if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
                assert forall|k: int| 0 <= k < keys.len() implies is_among(
                    #[trigger] at_name(keys[k])(here.row),
                    of[k],
                ) by {
                    assert(hold[k]);
                }
            }
            if holds(here.row) {
                assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
                    assert(is_among(at_name(keys[i])(here.row), of[i]));
                }
            }
        }
    }
    lemma_filter_rows(w, *below, under, holds);
    let places = places_of(groups, keys, of);
    lemma_held_places(groups, holds);
    lemma_places_agree(
        Seq::new(groups.len(), |g: int| g),
        |g: int| holds(groups[g].row),
        |g: int| meets_all(groups[g].row, keys, of),
    );
    let rows = places.map_values(|g: int| groups[g]);
    assert(table(w, *below, under) == Ok::<Table, Stop>(rows));
    let none = |r: Record| Seq::<Value>::empty();
    let good = |r: Record| true;
    let read = Seq::new(names.len(), |k: int| Some(at_name(names[k])));
    let only = Seq::new(names.len(), |k: int| None::<spec_fn(Record) -> bool>);
    assert(read_each(w, aggs, at, read, only, good)) by {
        assert forall|k: int| 0 <= k < aggs.len() implies reads_as(
            w,
            #[trigger] aggs[k],
            at,
            read[k],
            only[k],
            good,
        ) by {
            assert(is_gathering(aggs[k], names[k]));
            let x = means::Term::Field(names[k], None);
            assert forall|here: Scope| #[trigger] within(here, at) implies gives(
                w,
                x,
                here,
                at_name(names[k])(here.row),
            ) by {
                lemma_plain_gives(w, x, here, at_name(names[k])(here.row));
            }
        }
    }
    lemma_group_each(w, p, at, none, read, only, good);
    let out = table(w, p, at)->Ok_0;
    let by = keys_by(w.env, p->Group_keys, none);
    let made = choose|made: Seq<Group>|
        #![trigger made.len()]
        out.len() == made.len() && are_groups(rows, 0, true, by, made) && forall|g: int|
            0 <= g < made.len() ==> is_row_each(
                w.env,
                rows,
                p->Group_names,
                aggs,
                read,
                only,
                made[g],
                #[trigger] out[g],
            );
    assert forall|r: Record| #[trigger] by(r) == seq![Seq::<Value>::empty()] by {
        lemma_no_key(p->Group_keys.list->Set_0);
    }
    lemma_one_group(rows, by, made);
    let t = out[0];
    assert(out =~= seq![t]);
    let all = Seq::new(rows.len(), |i: int| i);
    assert(made[0].rows == all);
    assert(those(rows, all) =~= rows);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(
                w.env,
                aggs[k],
                rows,
                counted(rows, made[0].rows, only[k]),
                read[k],
                #[trigger] said[k],
            )) && t.row == over(
            over(
                Seq::empty(),
                Seq::new(
                    p->Group_names.len(),
                    |c: int|
                        (p->Group_names[c], opentide_semantics::keys::with_ints(made[0].values[c])),
                ),
            ),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|k: int| 0 <= k < names.len() implies has_these(
        values_at(groups, places, names[k]),
        #[trigger] said[k],
    ) && flat(said[k]) by {
        let values = values_at(groups, places, names[k]);
        assert(is_told(w.env, aggs[k], rows, all, Some(at_name(names[k])), said[k]));
        assert forall|m: int| 0 <= m < all.len() implies flat(
            at_name(names[k])(rows[#[trigger] all[m]].row),
        ) by {
            assert(places == held(groups, holds));
            assert(rows[m] == groups[places[m]]);
        }
        lemma_gathers(w.env, aggs[k], names[k], rows, all, at_name(names[k]), values, said[k]);
    }
    assert(is_found(groups, places, names, said));
    assert(Seq::new(
        p->Group_names.len(),
        |c: int| (p->Group_names[c], opentide_semantics::keys::with_ints(made[0].values[c])),
    ) =~= Seq::<(Text, Value)>::empty());
    assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= Seq::new(
        names.len(),
        |k: int| (names[k], said[k]),
    )) by {
        assert forall|k: int| 0 <= k < names.len() implies aggs[k].name == #[trigger] names[k] by {
            assert(is_gathering(aggs[k], names[k]));
        }
    }
    t
}

/// A row has one key of no values.
proof fn lemma_no_key(list: ListKey)
    requires
        !(list is Every),
    ensures
        keys_in(MissingKey::Same, list, Seq::empty()) == seq![Seq::<Value>::empty()],
{
    let none = Seq::<Value>::empty();
    let columns = none.map_values(|v: Value| choices(v, list));
    assert(columns =~= Seq::<Seq<Value>>::empty());
    let ways = product(columns);
    assert(ways =~= seq![none]);
    reveal_with_fuel(different_keys, 2);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(different_keys(ways) =~= seq![none]);
}

/// With no keys there is one group, of every row, also of none.
proof fn lemma_one_group(rows: Table, by: spec_fn(Record) -> Seq<Seq<Value>>, made: Seq<Group>)
    requires
        are_groups(rows, 0, true, by, made),
        forall|r: Record| #[trigger] by(r) == seq![Seq::<Value>::empty()],
    ensures
        made.len() == 1,
        made[0].rows == Seq::new(rows.len(), |i: int| i),
{
    let all = Seq::new(rows.len(), |i: int| i);
    if rows.len() == 0 {
        assert(all =~= Seq::<int>::empty());
    } else {
        assert(by(rows[0].row)[0] == Seq::<Value>::empty());
        assert(crate::told::groups::in_a_group(made, by(rows[0].row)[0]));
        assert forall|g: int| 0 <= g < made.len() implies (#[trigger] made[g]).values =~= Seq::<
            Value,
        >::empty() by {
            let first = made[g].rows[0];
            assert(by(rows[first].row).contains(made[g].values));
        }
        if made.len() > 1 {
            assert(as_keys(made[0].values) != as_keys(made[1].values));
        }
        let of = made[0].rows;
        assert forall|i: int| #[trigger] of.contains(i) <==> 0 <= i < rows.len() by {
            assert(crate::told::groups::has_key(by(rows[i].row), made[0].values)) by {
                assert(as_keys(by(rows[i].row)[0]) == as_keys(made[0].values));
            }
        }
        super::super::super::stats_proof::lemma_all_rises(of, rows.len());
    }
}

} // verus!
