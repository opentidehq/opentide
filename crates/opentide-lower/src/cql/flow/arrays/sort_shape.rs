//! How the plan of the subquery of `array:sort()` is read, node by node, from what is
//! written: the row that holds the list, the `expand` of its elements, and the ordered
//! list of the `group` above them, which
//! [`lemma_group_node`](super::super::folds::lemma_group_node) reads.
//! [`lemma_sorted_term`](super::sort_elements::lemma_sorted_term) asks for these shapes.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::folds::lemma_group_node;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    is_node, lemma_aggregate_says, lemma_expand_says, lemma_map_says, lemma_values_says,
    says_aggregate, says_order,
};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
#[cfg(verus_keep_ghost)]
use crate::words::{DropKeep, OnEmpty};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

/// The row of one constant with a parameter put into it.
pub(in crate::cql) open spec fn holds_param(p: means::Plan, each: Text, list: Text) -> bool {
    p matches means::Plan::Map { input: one_row, set, keep, drop } && {
        &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0 && set.len() == 1
        &&& set[0].0 == each && set[0].1 == means::Term::Param(list)
        &&& (*one_row matches means::Plan::Values { columns: named, rows } && named.len() == 1
            && rows.len() == 1 && rows[0].len() == 1 && rows[0][0] is Const)
    }
}

/// The `map` over the row of one constant.
pub(in crate::cql) proof fn lemma_sort_row_node(
    m: formal::Json,
    placed: formal::Json,
    v: formal::Json,
    column: formal::Json,
    one: formal::Json,
    each: Text,
    param: formal::Json,
    list: Text,
    p: means::Plan,
)
    requires
        is_node(
            m,
            "map"@,
            seq![
                ("input"@, placed),
                (
                    "set"@,
                    formal::Json::List(
                        seq![formal::Json::List(seq![formal::Json::Str(each), param])],
                    ),
                ),
            ],
        ),
        is_node(
            v,
            "values"@,
            seq![
                ("columns"@, formal::Json::List(seq![column])),
                ("rows"@, formal::Json::List(seq![formal::Json::List(seq![one])])),
            ],
        ),
        says_plan(m, p),
        forall|q: means::Plan| #[trigger] says_plan(placed, q) ==> says_plan(v, q),
        forall|x: means::Term| #[trigger] says_term(param, x) ==> x == means::Term::Param(list),
        forall|x: means::Term| #[trigger] says_term(one, x) ==> x is Const,
    ensures
        holds_param(p, each, list),
{
    reveal_strlit("node");
    reveal_strlit("map");
    reveal_strlit("values");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    reveal_strlit("columns");
    reveal_strlit("rows");
    let of_map = seq![
        ("input"@, placed),
        (
            "set"@,
            formal::Json::List(seq![formal::Json::List(seq![formal::Json::Str(each), param])]),
        ),
    ];
    let of_values = seq![
        ("columns"@, formal::Json::List(seq![column])),
        ("rows"@, formal::Json::List(seq![formal::Json::List(seq![one])])),
    ];
    assert(of_map[0].0 == "input"@ && of_map[1].0 == "set"@);
    assert(of_values[0].0 == "columns"@ && of_values[1].0 == "rows"@);
    lemma_node(m, "map"@, of_map);
    lemma_node(v, "values"@, of_values);
    lemma_map_says(m, p);
    assert(get(m, "keep"@) is None && get(m, "keep_like"@) is None);
    assert(get(m, "drop"@) is None && get(m, "drop_like"@) is None);
    if let means::Plan::Map { input, set, .. } = p {
        assert(get(m, "set"@) == Some(of_map[1].1));
        assert(get(m, "input"@) == Some(placed));
        let all = of_map[1].1->List_0;
        assert(all.len() == 1 && set.len() == 1);
        assert(all[0]->List_0.len() == 2);
        assert(says_term(param, set[0].1));
        assert(says_plan(placed, *input));
        lemma_values_says(v, *input);
        if let means::Plan::Values { columns, rows } = *input {
            reveal(form::names);
            assert(get(v, "columns"@) == Some(of_values[0].1));
            assert(get(v, "rows"@) == Some(of_values[1].1));
            let all = of_values[1].1->List_0;
            assert(all.len() == 1 && rows.len() == 1);
            assert(all[0]->List_0.len() == 1 && rows[0].len() == 1);
            assert(terms_say(all[0], rows[0]));
            assert(all[0]->List_0[0] == one);
            assert(says_term(all[0]->List_0[0], rows[0][0]));
        }
    }
}

/// The `expand` of the elements, which drops a row without them.
pub(in crate::cql) proof fn lemma_sort_expand_node(
    e: formal::Json,
    m: formal::Json,
    each: Text,
    drops: formal::Json,
    maps: formal::Json,
    p: means::Plan,
)
    requires
        is_node(
            e,
            "expand"@,
            seq![
                ("input"@, m),
                (
                    "columns"@,
                    formal::Json::List(
                        seq![
                            formal::Json::List(
                                seq![formal::Json::Str(each), formal::Json::Str(each)],
                            ),
                        ],
                    ),
                ),
                ("missing"@, drops),
                ("empty"@, drops),
                ("maps"@, maps),
            ],
        ),
        form::option::<DropKeep>(drops) == Some(means::Choice::Set(DropKeep::Drop)),
        says_plan(e, p),
    ensures
        p matches means::Plan::Expand { input, columns, index, missing, empty, .. } && {
            &&& says_plan(m, *input)
            &&& columns == seq![(each, each)] && index is None
            &&& forall|env: opentide_semantics::env::Env|
                #![trigger taken(env, missing)]
                taken(env, missing) is Drop && taken(env, empty) is Drop
        },
{
    reveal_strlit("node");
    reveal_strlit("expand");
    reveal_strlit("input");
    reveal_strlit("columns");
    reveal_strlit("index");
    reveal_strlit("missing");
    reveal_strlit("empty");
    reveal_strlit("maps");
    let pair = formal::Json::List(seq![formal::Json::Str(each), formal::Json::Str(each)]);
    let of = seq![
        ("input"@, m),
        ("columns"@, formal::Json::List(seq![pair])),
        ("missing"@, drops),
        ("empty"@, drops),
        ("maps"@, maps),
    ];
    assert(of[0].0 == "input"@ && of[1].0 == "columns"@ && of[2].0 == "missing"@ && of[3].0
        == "empty"@ && of[4].0 == "maps"@);
    lemma_node(e, "expand"@, of);
    lemma_expand_says(e, p);
    assert(get(e, "index"@) is None);
    assert(get(e, "input"@) == Some(m));
    assert(get(e, "columns"@) == Some(of[1].1));
    assert(get(e, "missing"@) == Some(drops));
    assert(get(e, "empty"@) == Some(drops));
    if let means::Plan::Expand { columns, .. } = p {
        reveal(form::two_names);
        assert(columns =~= seq![(each, each)]);
    }
}

/// The aggregate of that `group`: every element as a list, in the order that it says.
pub(in crate::cql) proof fn lemma_sort_list_aggregate(
    j: formal::Json,
    of: formal::Json,
    order: formal::Json,
    a: means::Aggregate,
)
    requires
        says_aggregate(j, a),
        get(j, "agg"@) == Some(formal::Json::Str("list"@)),
        get(j, "of"@) == Some(of),
        get(j, "order"@) == Some(order),
        get(j, "where"@) is None,
        get(j, "elements"@) is None,
        get(j, "max"@) is None,
        get(j, "estimate"@) is None,
        get(j, "empty"@) is None,
        get(j, "name"@) == Some(formal::Json::Str("$sorted"@)),
    ensures
        a.name == "$sorted"@ && a.empty is None,
        a.agg is List && !a.each && a.condition is None && a.max is None && a.estimate is None,
        a.of matches Some(x) && says_term(of, x),
        a.order matches Some(keys) && says_order(order, keys),
{
    reveal_strlit("list");
    reveal_strlit("empty");
    lemma_aggregate_says(j, a);
    reveal(form::agg);
}

/// The `group` of that subquery as [`lemma_sorted_term`](super::sort_elements::lemma_sorted_term)
/// asks for it: one ordered list of every element of the list that is passed in.
pub(in crate::cql) open spec fn sorted_plan(
    p: means::Plan,
    each: Text,
    list: Text,
    order: formal::Json,
) -> bool {
    p matches means::Plan::Group { input, names, keys, aggs, max_groups, on_empty, .. } && {
        &&& names.len() == 0 && keys.terms.len() == 0 && max_groups is None
        &&& on_empty == Some(means::Choice::Set(OnEmpty::Row))
        &&& aggs.len() == 1
        &&& aggs[0].name == "$sorted"@ && aggs[0].empty is None
        &&& aggs[0].agg is List && !aggs[0].each && aggs[0].condition is None
        &&& aggs[0].max is None && aggs[0].estimate is None
        &&& aggs[0].of == Some(means::Term::Field(each, None))
        &&& (aggs[0].order matches Some(by) && says_order(order, by))
        &&& (*input matches means::Plan::Expand {
            input: mapped,
            columns,
            index,
            missing,
            empty,
            ..
        } && {
            &&& columns == seq![(each, each)] && index is None
            &&& forall|env: opentide_semantics::env::Env|
                #![trigger taken(env, missing)]
                taken(env, missing) is Drop && taken(env, empty) is Drop
            &&& holds_param(*mapped, each, list)
        })
    }
}

} // verus!
