//! What the parts that an `INLINE STATS` writes for the groups of a row are read as.
//!
//! Verus: proved in #5242
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::json as formal;
use opentide_semantics::module as means;
use opentide_semantics::truth::Truth as Means;
use opentide_semantics::value::{Text, Value};
use opentide_semantics::words::OnEmpty as Row;
use vstd::prelude::*;

use super::found::{is_finding, is_gathering, is_key_test};
use crate::form::{Aggregate, Op, Plan, Predicate, Term, Value as _};
use crate::made::nodes::{
    aggregate_says, is_node, lemma_aggregate_says, lemma_filter_says, lemma_group_says, lemma_set,
    says_aggregate,
};
use crate::made::{lemma_plain_options, lemma_test, says, says_plan, says_term};
use crate::words::{OnEmpty, Truth};

verus! {

/// A column of a row, and what is passed in under its name, compared so that two nulls are one.
pub(super) proof fn lemma_key_test(
    of: Term,
    with: Term,
    values: Seq<Term>,
    first: Predicate,
    test: Predicate,
    name: Text,
    p: means::Predicate,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        forall|x: means::Term| #[trigger]
            says_term(with.formal(), x) ==> x == means::Term::Param(name),
        values == seq![with],
        crate::made::compares(
            first.formal(),
            of.formal(),
            Op::Eq(None),
            crate::made::each(values),
            Truth::False.formal(),
        ),
        crate::made::put_in(first.formal(), "both_missing"@, Truth::True.formal(), test.formal()),
        says(test.formal(), p),
    ensures
        is_key_test(p, name),
{
    let (a, b) = (first.formal(), test.formal());
    assert(a is Object);
    assert forall|k: Seq<char>| !crate::made::put_later(k) implies #[trigger] get(b, k) == get(
        a,
        k,
    ) by {
        reveal_strlit("both_missing");
    }
    lemma_test(
        a,
        b,
        of.formal(),
        Op::Eq(None),
        crate::made::each(values),
        Truth::False.formal(),
        p,
    );
    lemma_plain_options(
        a,
        of.formal(),
        Op::Eq(None),
        crate::made::each(values),
        Truth::False.formal(),
    );
    reveal_strlit("both_missing");
    reveal_strlit("match");
    reveal_strlit("as");
    reveal_strlit("elements");
    reveal_strlit("negated");
    assert("match"@.len() == 5 && "as"@.len() == 2 && "elements"@.len() == 8 && "negated"@.len()
        == 7 && "both_missing"@.len() == 12);
    let t = p->Test_0;
    lemma_set::<Truth>(Truth::False, t.missing);
    lemma_set::<Truth>(Truth::True, t.both_missing);
    let all = crate::made::each(values)->List_0;
    assert(all.len() == 1 && all[0] == with.formal());
    assert(says_term(all[0], t.values[0]));
    assert(t.values =~= seq![means::Term::Param(name)]);
}

/// The aggregate that gathers the values of a column, each of a list, null for none.
pub(super) proof fn lemma_gathering(
    of: Term,
    one: Aggregate,
    two: Aggregate,
    three: Aggregate,
    name: Text,
    a: means::Aggregate,
)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        one.formal() == crate::made::nodes::aggregate_json(name, crate::form::Agg::List(of)),
        crate::made::put_in(one.formal(), "elements"@, formal::Json::Str("each"@), two.formal()),
        crate::made::put_in(two.formal(), "empty"@, formal::Json::Str("missing"@), three.formal()),
        says_aggregate(three.formal(), a),
    ensures
        is_gathering(a, name),
{
    lemma_aggregate_says(three.formal(), a);
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("skip_missing");
    reveal_strlit("empty");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("list");
    assert("name"@.len() == 4 && "agg"@.len() == 3 && "of"@.len() == 2 && "where"@.len() == 5
        && "elements"@.len() == 8 && "skip_missing"@.len() == 12 && "empty"@.len() == 5
        && "order"@.len() == 5 && "max"@.len() == 3 && "estimate"@.len() == 8);
    assert("where"@[0] == 'w' && "empty"@[0] == 'e' && "order"@[0] == 'o');
    reveal_with_fuel(member, 5);
    let j = one.formal();
    let n = ("name"@, formal::Json::Str(name));
    let g = ("agg"@, formal::Json::Str("list"@));
    let o = ("of"@, of.formal());
    let s = seq![n, g, o];
    assert(j->Object_0 =~= s);
    assert(s.drop_last() =~= seq![n, g]);
    assert(seq![n, g].drop_last() =~= seq![n]);
    assert(seq![n].drop_last() =~= Seq::<(Seq<char>, formal::Json)>::empty());
    let r = three.formal();
    assert(get(r, "name"@) == Some(formal::Json::Str(name)));
    assert(get(r, "agg"@) == Some(formal::Json::Str("list"@)));
    assert(get(r, "of"@) == Some(of.formal()));
    assert(get(r, "where"@) is None);
    assert(get(r, "elements"@) is Some);
    assert(get(r, "skip_missing"@) is None);
    assert(get(r, "empty"@) == Some(formal::Json::Str("missing"@)));
    assert(get(r, "order"@) is None);
    assert(get(r, "max"@) is None);
    assert(get(r, "estimate"@) is None);
    assert(a.name == name);
    reveal_strlit("count");
    reveal_strlit("distinct");
    reveal_strlit("sum");
    reveal_strlit("avg");
    reveal_strlit("min");
    reveal_strlit("stdev");
    reveal_strlit("variance");
    reveal_strlit("percentile");
    reveal_strlit("first");
    reveal_strlit("last");
    reveal_strlit("any");
    assert("count"@.len() == 5 && "distinct"@.len() == 8 && "sum"@.len() == 3 && "avg"@.len() == 3
        && "min"@.len() == 3 && "stdev"@.len() == 5 && "variance"@.len() == 8 && "percentile"@.len()
        == 10 && "first"@.len() == 5 && "last"@.len() == 4 && "any"@.len() == 3 && "list"@.len()
        == 4);
    assert("last"@[1] == 'a' && "list"@[1] == 'i');
    reveal(opentide_semantics::form::agg);
    assert(crate::made::nodes::aggregate_says(r, a));
    assert(opentide_semantics::form::agg(r) == Some(means::Agg::List));
    assert(a.agg is List);
    assert(a.of is Some);
    assert(a.of == Some(means::Term::Field(name, None)));
    assert(a.condition is None);
    assert(a.each);
    assert(a.order is None);
    assert(a.max is None);
    assert(a.estimate is None);
    assert(a.empty == Some(Value::Missing));
}

/// A group of no key, of the rows that hold every test, that gathers columns, is the plan
/// that finds the groups of a row.
pub(super) proof fn lemma_finding_read(
    input: Plan,
    tests: Seq<Predicate>,
    all: Predicate,
    filtered: Plan,
    aggs: Seq<Aggregate>,
    found: Plan,
    keys: Seq<Text>,
    names: Seq<Text>,
    p: means::Plan,
)
    requires
        tests.len() == keys.len() && aggs.len() == names.len(),
        forall|k: int, x: means::Predicate|
            0 <= k < tests.len() && #[trigger] says(tests[k].formal(), x) ==> is_key_test(
                x,
                keys[k],
            ),
        forall|k: int, x: means::Aggregate|
            0 <= k < aggs.len() && #[trigger] says_aggregate(aggs[k].formal(), x) ==> is_gathering(
                x,
                names[k],
            ),
        forall|x: means::Predicate| #[trigger]
            says(all.formal(), x) ==> (x matches means::Predicate::All(ps)
                && crate::made::each_says(tests, ps)),
        is_node(
            filtered.formal(),
            "filter"@,
            seq![("input"@, input.formal()), ("where"@, all.formal())],
        ),
        is_node(
            found.formal(),
            "group"@,
            seq![
                ("input"@, filtered.formal()),
                ("keys"@, crate::made::each_pair(Seq::empty())),
                ("aggs"@, crate::made::each(aggs)),
                ("on_empty"@, OnEmpty::Row.formal()),
            ],
        ),
        says_plan(found.formal(), p),
    ensures
        exists|q: means::Plan| #[trigger]
            is_finding(p, q, keys, names) && says_plan(input.formal(), q),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("where");
    reveal_strlit("max_groups");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    assert("node"@.len() == 4 && "input"@.len() == 5 && "keys"@.len() == 4 && "aggs"@.len() == 4
        && "on_empty"@.len() == 8 && "where"@.len() == 5 && "max_groups"@.len() == 10
        && "missing_key"@.len() == 11 && "list_key"@.len() == 8);
    assert("node"@[0] == 'n' && "keys"@[0] == 'k' && "aggs"@[0] == 'a' && "input"@[0] == 'i'
        && "where"@[0] == 'w' && "on_empty"@[0] == 'o' && "list_key"@[0] == 'l');
    reveal_with_fuel(member, 7);
    let j = found.formal();
    let n = ("node"@, formal::Json::Str("group"@));
    let i = ("input"@, filtered.formal());
    let k = ("keys"@, crate::made::each_pair(Seq::empty()));
    let a = ("aggs"@, crate::made::each(aggs));
    let o = ("on_empty"@, OnEmpty::Row.formal());
    let s = seq![n, i, k, a, o];
    assert(seq![n] + seq![i, k, a, o] =~= s);
    assert(s.drop_last() =~= seq![n, i, k, a]);
    assert(seq![n, i, k, a].drop_last() =~= seq![n, i, k]);
    assert(seq![n, i, k].drop_last() =~= seq![n, i]);
    assert(seq![n, i].drop_last() =~= seq![n]);
    assert(seq![n].drop_last() =~= Seq::<(Seq<char>, formal::Json)>::empty());
    assert(get(j, "node"@) == Some(formal::Json::Str("group"@)));
    lemma_group_says(j, p);
    let below = *p->Group_input;
    let f = filtered.formal();
    assert(says_plan(f, below));
    let fn_ = ("node"@, formal::Json::Str("filter"@));
    let fi = ("input"@, input.formal());
    let fw = ("where"@, all.formal());
    let fs = seq![fn_, fi, fw];
    assert(seq![fn_] + seq![fi, fw] =~= fs);
    assert(fs.drop_last() =~= seq![fn_, fi]);
    assert(seq![fn_, fi].drop_last() =~= seq![fn_]);
    assert(seq![fn_].drop_last() =~= Seq::<(Seq<char>, formal::Json)>::empty());
    assert(get(f, "node"@) == Some(formal::Json::Str("filter"@)));
    lemma_filter_says(f, below);
    let q = *below->Filter_input;
    let keys_read = p->Group_keys;
    let made = p->Group_aggs;
    assert(says_plan(input.formal(), q));
    assert(crate::made::each_pair(Seq::empty())->List_0.len() == 0);
    assert(p->Group_names.len() == 0 && keys_read.terms.len() == 0);
    assert(keys_read.missing is None);
    assert(keys_read.list == means::Choice::Set(opentide_semantics::words::ListKey::Whole));
    assert(crate::made::each(aggs)->List_0.len() == aggs.len());
    assert(made.len() == aggs.len());
    assert forall|c: int| 0 <= c < names.len() implies is_gathering(
        #[trigger] made[c],
        names[c],
    ) by {
        assert(crate::made::each(aggs)->List_0[c] == aggs[c].formal());
        assert(says_aggregate(aggs[c].formal(), made[c]));
    }
    let condition = below->Filter_condition;
    assert(says(all.formal(), condition));
    let ps = condition->All_0;
    assert forall|c: int| 0 <= c < keys.len() implies is_key_test(#[trigger] ps[c], keys[c]) by {
        assert(says(tests[c].formal(), ps[c]));
    }
    assert(p->Group_max_groups is None);
    lemma_set::<OnEmpty>(OnEmpty::Row, p->Group_on_empty->0);
    assert(is_finding(p, q, keys, names));
}

} // verus!
