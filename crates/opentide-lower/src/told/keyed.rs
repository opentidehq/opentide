//! A `group` by keys (#5243): what its node is read as, and which rows it gives where each row
//! has one key: one for each different key, whose values are those of the first row that has it.
//!
//! What a stage of a language says of a table by key (`distinct`, `summarize`, `dedup`) begins
//! here: [`lemma_by_node`] reads the node, [`lemma_by_keys`] says which rows are together, and
//! [`lemma_one_of_each`] says the whole of a `group` with no aggregate.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Scope, Stop, Table, taken};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group, as_keys, with_ints};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, over};
use opentide_semantics::words::{ListKey, MissingKey, OnEmpty};
use vstd::prelude::*;

use super::gives;
use super::groups::{
    is_grouped, is_row_of, keys_by, keys_in, lemma_group_tells, lemma_one_key_in, read_by,
};
use super::plans::lemma_node;
use super::rows::within;
use super::windowed::ones;
use crate::cql::flow::folds::lemma_group_node;
use crate::form::{Term, Value as _};
use crate::made::nodes::{is_node, lemma_group_says, lemma_set, pairs_say, says_aggregate};
use crate::made::{each_pair, pair, says_plan, says_term};

verus! {

// ------------------------------------------------------------------ the node
/// Names with terms are read as their names and what reads each term.
proof fn lemma_pairs(by: Seq<(String, Term)>, names: Seq<Text>, terms: Seq<means::Term>)
    requires
        names.len() == terms.len(),
        pairs_say(each_pair(by), names.zip_with(terms)),
    ensures
        terms.len() == by.len(),
        forall|k: int| 0 <= k < by.len() ==> #[trigger] names[k] == by[k].0@,
        forall|k: int| 0 <= k < by.len() ==> says_term(by[k].1.formal(), #[trigger] terms[k]),
{
    let all = each_pair(by)->List_0;
    let both = names.zip_with(terms);
    assert forall|k: int| 0 <= k < by.len() implies #[trigger] names[k] == by[k].0@ && says_term(
        by[k].1.formal(),
        terms[k],
    ) by {
        assert(all[k] == pair(by[k]));
        assert(both[k] == (names[k], terms[k]));
        let two = all[k]->List_0;
        assert(two[0] == formal::Json::Str(by[k].0@));
        assert(two[1] == by[k].1.formal());
    }
    assert forall|k: int| 0 <= k < by.len() implies says_term(
        by[k].1.formal(),
        #[trigger] terms[k],
    ) by {
        assert(names[k] == by[k].0@);
    }
}

/// What a `group` by keys is read as, a row with a part that is missing being like any other
/// and a list one value.
pub proof fn lemma_by_node(
    j: formal::Json,
    input: formal::Json,
    by: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "group"@,
            seq![
                ("input"@, input),
                ("keys"@, each_pair(by)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("aggs"@, formal::Json::List(aggs)),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Group { input: q, names, keys, aggs: of, max_groups, .. } && {
            &&& says_plan(input, *q)
            &&& names.len() == by.len()
            &&& keys.terms.len() == by.len()
            &&& forall|k: int| 0 <= k < by.len() ==> #[trigger] names[k] == by[k].0@
            &&& forall|k: int|
                0 <= k < by.len() ==> says_term(by[k].1.formal(), #[trigger] keys.terms[k])
            &&& keys.missing == Some(means::Choice::Set(MissingKey::Same))
            &&& keys.list == means::Choice::Set(ListKey::Whole)
            &&& of.len() == aggs.len()
            &&& forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k])
            &&& max_groups is None
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("aggs");
    reveal_strlit("max_groups");
    let members = seq![
        ("input"@, input),
        ("keys"@, each_pair(by)),
        ("missing_key"@, MissingKey::Same.formal()),
        ("aggs"@, formal::Json::List(aggs)),
    ];
    lemma_node(j, "group"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "keys"@ && members[2].0 == "missing_key"@
        && members[3].0 == "aggs"@);
    assert(get(j, "max_groups"@) is None);
    assert(get(j, "list_key"@) is None);
    lemma_group_says(j, p);
    if let means::Plan::Group { names, keys, aggs: of, .. } = p {
        lemma_pairs(by, names, keys.terms);
        lemma_set::<MissingKey>(MissingKey::Same, keys.missing->0);
        assert forall|k: int| 0 <= k < aggs.len() implies says_aggregate(
            aggs[k],
            #[trigger] of[k],
        ) by {}
    }
}

/// What a `group` without a key is read as: all rows are one group.
pub proof fn lemma_no_key_node(
    j: formal::Json,
    input: formal::Json,
    aggs: Seq<formal::Json>,
    on: OnEmpty,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "group"@,
            seq![
                ("input"@, input),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(aggs)),
                ("on_empty"@, on.formal()),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Group { input: q, names, keys, aggs: of, max_groups, on_empty, .. }
            && {
            &&& says_plan(input, *q)
            &&& names.len() == 0
            &&& keys.terms.len() == 0
            &&& keys.missing is None
            &&& keys.list == means::Choice::Set(ListKey::Whole)
            &&& of.len() == aggs.len()
            &&& forall|k: int| 0 <= k < aggs.len() ==> says_aggregate(aggs[k], #[trigger] of[k])
            &&& max_groups is None
            &&& on_empty == Some(means::Choice::Set(on))
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("max_groups");
    let members = seq![
        ("input"@, input),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(aggs)),
        ("on_empty"@, on.formal()),
    ];
    lemma_node(j, "group"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "keys"@ && members[2].0 == "aggs"@
        && members[3].0 == "on_empty"@);
    assert(get(j, "max_groups"@) is None);
    assert(get(j, "list_key"@) is None);
    assert(get(j, "missing_key"@) is None);
    lemma_group_node(j, input, aggs, on.formal(), p);
    lemma_group_says(j, p);
    if let means::Plan::Group { on_empty, .. } = p {
        lemma_set::<OnEmpty>(on, on_empty->0);
    }
}

// ------------------------------------------------------------------ the rows
/// Whether these are the numbers of the first row of each group: each different key once, and
/// each row's key among them.
pub open spec fn firsts(rows: Table, values: spec_fn(Record) -> Seq<Value>, of: Seq<int>) -> bool {
    &&& forall|g: int| 0 <= g < of.len() ==> 0 <= #[trigger] of[g] < rows.len()
    &&& forall|g: int, h: int|
        0 <= g < h < of.len() ==> as_keys(ones(values(rows[#[trigger] of[g]].row))) != as_keys(
            ones(values(rows[#[trigger] of[h]].row)),
        )
    &&& forall|i: int|
        0 <= i < rows.len() ==> has_first(
            rows,
            values,
            of,
            as_keys(ones(values((#[trigger] rows[i]).row))),
        )
}

/// Whether one of those rows has this key.
pub open spec fn has_first(
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
    key: Seq<opentide_semantics::value::Key>,
) -> bool {
    exists|g: int| 0 <= g < of.len() && as_keys(ones(values(rows[#[trigger] of[g]].row))) == key
}

/// The row of a key: a column of each name with the key's value.
pub open spec fn key_row(names: Seq<Text>, values: Seq<Value>) -> Record {
    over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(one_of(values, c)))))
}

/// The value with this number, a list of one read as its element.
pub open spec fn one_of(values: Seq<Value>, c: int) -> Value {
    ones(values)[c]
}

/// Rows by their one key: the first row of each group says the group's key.
pub proof fn lemma_by_keys(
    e: Env,
    keys: means::Keyed,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    groups: Seq<Group>,
) -> (of: Seq<int>)
    requires
        keys.missing == Some(means::Choice::Set(MissingKey::Same)),
        keys.list == means::Choice::Set(ListKey::Whole),
        is_grouped(rows, keys_by(e, keys, values), groups),
    ensures
        of.len() == groups.len(),
        firsts(rows, values, of),
        forall|g: int|
            0 <= g < groups.len() ==> (#[trigger] groups[g]).rows.contains(of[g])
                && groups[g].values == ones(values(rows[of[g]].row)),
{
    let by = keys_by(e, keys, values);
    let of = Seq::new(groups.len(), |g: int| groups[g].rows[0]);
    assert forall|row: Record| #[trigger] by(row) == seq![ones(values(row))] by {
        lemma_one_key_in(values(row));
        assert(by(row) == keys_in(MissingKey::Same, ListKey::Whole, values(row)));
    }
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] groups[g]).rows.contains(of[g])
        && groups[g].values == ones(values(rows[of[g]].row)) && 0 <= of[g] < rows.len() by {
        assert(groups[g].rows.contains(groups[g].rows[0]));
        assert(by(rows[groups[g].rows[0]].row).contains(groups[g].values));
    }
    assert forall|g: int| 0 <= g < of.len() implies 0 <= #[trigger] of[g] < rows.len() by {
        assert(groups[g].rows.contains(of[g]));
    }
    assert forall|g: int, h: int| 0 <= g < h < of.len() implies as_keys(
        ones(values(rows[#[trigger] of[g]].row)),
    ) != as_keys(ones(values(rows[#[trigger] of[h]].row))) by {
        assert(groups[g].values == ones(values(rows[of[g]].row)));
        assert(groups[h].values == ones(values(rows[of[h]].row)));
    }
    assert forall|i: int| 0 <= i < rows.len() implies has_first(
        rows,
        values,
        of,
        as_keys(ones(values((#[trigger] rows[i]).row))),
    ) by {
        let mine = by(rows[i].row);
        assert(mine[0] == ones(values(rows[i].row)));
        assert(super::groups::in_a_group(groups, mine[0]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(mine[0]);
        assert(groups[g].values == ones(values(rows[of[g]].row)));
        assert(0 <= of[g]);
    }
    of
}

/// Whether a table has one row for each different key of some rows, of the key alone.
pub open spec fn is_one_of_each(
    rows: Table,
    names: Seq<Text>,
    values: spec_fn(Record) -> Seq<Value>,
    of: Seq<int>,
    out: Table,
) -> bool {
    &&& firsts(rows, values, of)
    &&& out.len() == of.len()
    &&& forall|g: int|
        0 <= g < of.len() ==> (#[trigger] out[g]).row == key_row(names, values(rows[of[g]].row))
}

/// A `group` by keys with no aggregate gives one row for each different key.
pub proof fn lemma_one_of_each(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        p matches means::Plan::Group { names, keys, aggs, max_groups, .. } && {
            &&& names.len() == keys.terms.len()
            &&& names.len() > 0
            &&& keys.missing == Some(means::Choice::Set(MissingKey::Same))
            &&& keys.list == means::Choice::Set(ListKey::Whole)
            &&& max_groups is None
            &&& aggs.len() == 0
            &&& forall|here: Scope, k: int|
                within(here, at) && 0 <= k < keys.terms.len() ==> #[trigger] gives(
                    w,
                    keys.terms[k],
                    here,
                    values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len()
        },
    ensures
        p matches means::Plan::Group { input, names, .. } && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(out) && exists|of: Seq<int>| #[trigger]
                is_one_of_each(rows, names, values, of, out),
        },
{
    let read = Seq::<Option<spec_fn(Record) -> Value>>::empty();
    if let means::Plan::Group { input, names, keys, aggs, on_empty, .. } = p {
        assert(!(taken(w.env, keys.list) is Every));
        assert(read_by(w, aggs, at, read));
        lemma_group_tells(w, p, at, values, read);
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let groups = choose|groups: Seq<Group>|
                #![trigger groups.len()]
                {
                    &&& out.len() == groups.len()
                    &&& is_grouped(rows, keys_by(w.env, keys, values), groups)
                    &&& forall|g: int|
                        0 <= g < groups.len() ==> is_row_of(
                            w.env,
                            rows,
                            names,
                            aggs,
                            read,
                            groups[g],
                            #[trigger] out[g],
                        )
                };
            let of = lemma_by_keys(w.env, keys, rows, values, groups);
            assert forall|g: int| 0 <= g < of.len() implies (#[trigger] out[g]).row == key_row(
                names,
                values(rows[of[g]].row),
            ) by {
                assert(is_row_of(w.env, rows, names, aggs, read, groups[g], out[g]));
                let mine = values(rows[of[g]].row);
                assert(groups[g].values == ones(mine));
                let said = choose|said: Seq<Value>|
                    #![trigger said.len()]
                    said.len() == aggs.len() && out[g].row == over(
                        over(
                            Seq::empty(),
                            Seq::new(
                                names.len(),
                                |c: int| (names[c], with_ints(groups[g].values[c])),
                            ),
                        ),
                        Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
                    );
                assert(Seq::new(names.len(), |c: int| (names[c], with_ints(groups[g].values[c])))
                    =~= Seq::new(names.len(), |c: int| (names[c], with_ints(one_of(mine, c)))));
                assert(Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])) =~= Seq::empty());
            }
            assert(is_one_of_each(rows, names, values, of, out));
        }
    }
}

} // verus!
