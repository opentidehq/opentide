//! A table of the tenant as a hunt's source, and the values that subqueries find.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::aggregated;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{
    Crumb, Env, RunId, Scope, Site, Stop, Table as Tuples, is_order, shuffled, taken,
};
use opentide_semantics::equation::{ref_is, reference_is};
use opentide_semantics::function::present;
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group, choices, different_keys, product, with_ints};
use opentide_semantics::meaning::{World, table as gives_table, table, term};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, lemma_one_is_settled, one, over};
use opentide_semantics::words::{ListKey, MissingKey, OnEmpty, Word as _};
use vstd::prelude::*;

use super::super::kind::Kind;
use super::super::meaning::{computed, counted};
use super::flows::{
    Hunting, Knows, carries, flow_of, flows, found_at, has_all, hunted, lemma_flows_at,
    lemma_has_less, new_table, once_table, one_run, plain,
};
use super::groups_told::lemma_list;
use super::meaning::combine::{dataset, found_in, holds_rows, lists, those_found, values_found};
use super::meaning::groups::in_this_turn;
use super::meaning::groups::list_in_turn;
use super::meaning::{Flow, Hunted, a_table, all_found, cell, one_found, pipeline, place_of};
use super::order_told::lemma_cell_set;
use super::whole::{finds, from_query, from_start};
use crate::form::{Agg, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, is_node, lemma_agg_plain, lemma_aggregate_says, lemma_group_says,
    lemma_reference_says, says_aggregate,
};
use crate::made::{
    Reads as _, dressed, lemma_absent, lemma_dressed_plan, lemma_there, says_plan, says_term,
};
use crate::session::refers;
use crate::told::groups::{
    counted as members_read, is_grouped, is_row_where, is_said, keys_by, keys_in, lemma_group_on,
    read_on,
};
use crate::told::lookup::lemma_group_of_all;
use crate::told::lookup::lemma_nothing_set;
use crate::told::pending::order::lemma_shuffled_multiset;
use crate::told::plans::{Names, ground, lemma_a_ref, lemma_node};
use crate::told::rows::within;
use crate::told::{alike, gives, lemma_is_order, worth};
use opentide_s1ql::hunt::{Start, Within};

verus! {

// ---- `dataset`
/// A `reference` to a table that has a name is the meaning's `dataset`.
pub proof fn lemma_dataset(
    j: formal::Json,
    name: Text,
    columns: formal::Json,
    names: Names,
    of: Hunting,
    start: Start,
)
    requires
        is_node(j, "reference"@, seq![("name"@, formal::Json::Str(name)), ("columns"@, columns)]),
        start matches Start::Table(table, _, _) && table@ == name,
        name.len() > 0,
    ensures
        flows(j, names, of, new_table(true), from_start(start)),
{
    reveal(flows);
    let known = new_table(true);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && super::flows::plain(at) && #[trigger] says_plan(j, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && from_start(start)(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), known, rows),
    )) by {
        let parts = seq![("name"@, formal::Json::Str(name)), ("columns"@, columns)];
        assert("name"@ != "node"@ && "columns"@ != "node"@ && "name"@ != "columns"@) by {
            reveal_strlit("node");
            reveal_strlit("name");
            reveal_strlit("columns");
        }
        lemma_node(j, "reference"@, parts);
        assert(parts[0].0 == "name"@ && parts[1].0 == "columns"@);
        lemma_reference_says(j, p);
        reference_is(w, p, at);
        let s = hunted(ground(w), of);
        let rows = gives_table(w, p, at)->Ok_0;
        let f = flow_of(s, known, rows);
        let all = (s.env.references)(name);
        let which = Seq::new(all.len(), |i: int| i);
        assert(f.ways =~= Seq::empty());
        assert forall|i: int| 0 <= i < f.rows.len() implies (#[trigger] f.rows[i]).rank.len()
            == 0 by {}
        assert(is_order(which, all.len()));
        assert(holds_rows(f, all, which));
        if let Start::Table(_, place, read) = start {
            assert(dataset(s, name, place, read@, f));
        }
        assert(from_start(start)(s, f));
    }
}

// ---- What a subquery found
/// Whether a term is worth this wherever it is read.
pub open spec fn worth_everywhere(w: World, term: Term, v: Value) -> bool {
    forall|there: Scope| #[trigger] worth(w, term, there, v)
}

/// Whether a term has in every run one value, wherever it is read, which the subquery may have
/// found.
pub open spec fn found_one(term: Term, names: Names, of: Hunting, within: Within) -> bool {
    forall|w: World| #[trigger]
        carries(w, names) ==> exists|v: Value| #[trigger]
            worth_everywhere(w, term, v) && one_found(hunted(ground(w), of), within, v)
}

/// A session with more plans has the value still.
pub proof fn lemma_found_more(term: Term, less: Names, more: Names, of: Hunting, within: Within)
    requires
        found_one(term, less, of, within),
        has_all(more, less),
    ensures
        found_one(term, more, of, within),
{
    assert forall|w: World| #[trigger] carries(w, more) implies exists|v: Value| #[trigger]
        worth_everywhere(w, term, v) && one_found(hunted(ground(w), of), within, v) by {
        lemma_has_less(w, more, less);
    }
}

/// The values of all the terms of a command.
pub proof fn lemma_finds(terms: Seq<Term>, names: Names, of: Hunting, within: Seq<Within>)
    requires
        terms.len() == within.len(),
        forall|i: int|
            0 <= i < terms.len() ==> found_one(#[trigger] terms[i], names, of, within[i]),
    ensures
        finds(terms, names, of, within),
{
    assert forall|w: World| #[trigger] carries(w, names) implies exists|values: Seq<Value>|
     #[trigger]
        found_at(w, terms, values) && all_found(hunted(ground(w), of), within, values) by {
        let s = hunted(ground(w), of);
        let values = Seq::new(
            terms.len(),
            |i: int|
                choose|v: Value| #[trigger]
                    worth_everywhere(w, terms[i], v) && one_found(s, within[i], v),
        );
        assert forall|i: int| 0 <= i < terms.len() implies worth_everywhere(
            w,
            terms[i],
            #[trigger] values[i],
        ) && one_found(s, within[i], values[i]) by {
            assert(found_one(terms[i], names, of, within[i]));
        }
        assert forall|i: int, there: Scope| 0 <= i < values.len() implies #[trigger] worth(
            w,
            terms[i],
            there,
            values[i],
        ) by {
            assert(worth_everywhere(w, terms[i], values[i]));
        }
        assert(found_at(w, terms, values));
        assert(all_found(s, within, values));
    }
}

/// A plan that has a name of its own may be followed from a run of the module.
proof fn lemma_deeper(w: World, more: Names, less: Names)
    requires
        carries(w, more),
        has_all(more, less),
        more.plans.len() == less.plans.len() + 1,
    ensures
        w.left > 0,
        carries(w.deeper(), less),
        ground(w.deeper()) == ground(w),
{
    let deeper = w.deeper();
    lemma_has_less(w, more, less);
    assert forall|i: int| 0 <= i < less.once.len() implies deeper.module.once.contains(
        #[trigger] less.once[i],
    ) by {
        assert(w.module.once.contains(less.once[i]));
    }
    assert forall|i: int| 0 <= i < less.plans.len() implies {
        let one = #[trigger] less.plans[i];
        deeper.module.plans.contains_key(one.0) && says_plan(one.1, deeper.module.plans[one.0])
    } by {
        assert(less.plans[i] == more.plans[i]);
    }
    assert forall|left: nat, name: Text, a: RunId, b: RunId|
        w.module.once.contains(name) && w.module.plans.contains_key(
            name,
        ) implies #[trigger] once_table(deeper, left, name, a) == #[trigger] once_table(
        deeper,
        left,
        name,
        b,
    ) by {
        assert(World { left, ..deeper } == World { left, ..w });
        assert(once_table(w, left, name, a) == once_table(w, left, name, b));
    }
}

/// A time that is counted is the same of a list of one as of its value.
proof fn lemma_counted_one(e: Env, v: Value)
    ensures
        counted(e, one(v)) == counted(e, v),
{
    reveal(opentide_semantics::function::call);
    lemma_one_is_settled(v);
    assert(seq![one(v)].map_values(|x: Value| one(x)) =~= seq![v].map_values(|x: Value| one(x)));
}

/// The values of some rows that are there, and which rows have them.
proof fn lemma_those(read: Seq<Value>, turn: Seq<int>) -> (which: Seq<int>)
    requires
        turn.no_duplicates(),
        forall|k: int| 0 <= k < turn.len() ==> 0 <= #[trigger] turn[k] < read.len(),
    ensures
        which.no_duplicates(),
        forall|k: int|
            0 <= k < which.len() ==> turn.contains(#[trigger] which[k]) && !(
            read[which[k]] is Missing),
        forall|k: int|
            0 <= k < turn.len() && !(read[turn[k]] is Missing) ==> which.contains(
                #[trigger] turn[k],
            ),
        present(in_this_turn(read, turn)) == which.map_values(|i: int| read[i]),
    decreases turn.len(),
{
    let all = in_this_turn(read, turn);
    reveal(Seq::filter);
    if turn.len() == 0 {
        assert(present(all) =~= Seq::<Value>::empty());
        assert(Seq::<int>::empty().map_values(|i: int| read[i]) =~= Seq::<Value>::empty());
        Seq::empty()
    } else {
        let rest = turn.drop_last();
        let last = turn.last();
        assert(rest.no_duplicates());
        let before = lemma_those(read, rest);
        assert(all.drop_last() =~= in_this_turn(read, rest));
        assert(all.last() == read[last]);
        let which = if read[last] is Missing {
            before
        } else {
            before.push(last)
        };
        assert(present(all) =~= which.map_values(|i: int| read[i]));
        assert forall|k: int| 0 <= k < before.len() implies turn.contains(#[trigger] before[k])
            && before[k] != last by {
            assert(rest.contains(before[k]));
            let j = choose|j: int| 0 <= j < rest.len() && rest[j] == before[k];
            assert(turn[j] == before[k]);
        }
        assert(turn[turn.len() - 1] == last);
        assert forall|k: int| 0 <= k < which.len() implies turn.contains(#[trigger] which[k]) && !(
        read[which[k]] is Missing) by {
            if k < before.len() {
                assert(which[k] == before[k]);
            }
        }
        assert forall|k: int|
            0 <= k < turn.len() && !(read[turn[k]] is Missing) implies which.contains(
            #[trigger] turn[k],
        ) by {
            if k < rest.len() {
                assert(rest[k] == turn[k]);
                assert(before.contains(rest[k]));
                let j = choose|j: int| 0 <= j < before.len() && before[j] == turn[k];
                assert(which[j] == turn[k]);
            } else {
                assert(which[which.len() - 1] == last);
            }
        }
        which
    }
}

/// With no key every row is in one group.
proof fn lemma_one_of_all(
    rows: Tuples,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
)
    requires
        rows.len() > 0,
        forall|row: Record| #[trigger] keys(row) == seq![Seq::<Value>::empty()],
        is_grouped(rows, keys, groups),
    ensures
        groups.len() == 1,
        forall|i: int| #[trigger] groups[0].rows.contains(i) <==> 0 <= i < rows.len(),
        groups[0].rows.no_duplicates(),
{
    let none = Seq::<Value>::empty();
    assert(keys(rows[0].row)[0] == none);
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] groups[g]).values == none by {
        let first = groups[g].rows[0];
        assert(keys(rows[first].row).contains(groups[g].values));
    }
    if groups.len() > 1 {
        assert(groups[0].values == none && groups[1].values == none);
    }
    assert(crate::told::groups::in_a_group(groups, keys(rows[0].row)[0]));
    assert(keys(rows[0].row).contains(none));
    assert forall|i: int| #[trigger] groups[0].rows.contains(i) <==> 0 <= i < rows.len() by {
        assert(groups[0].values == none);
        if 0 <= i < rows.len() {
            assert(keys(rows[i].row)[0] == none);
            assert(keys(rows[i].row).contains(none));
        }
    }
    let of = groups[0].rows;
    assert forall|i: int, j: int| 0 <= i < of.len() && 0 <= j < of.len() && i != j implies of[i]
        != of[j] by {
        assert(crate::told::groups::rises(of));
        if i < j {
            assert(of[i] < of[j]);
        } else {
            assert(of[j] < of[i]);
        }
    }
}

/// What the `list` of a column of all rows of a table is, as `group` gives it.
proof fn lemma_list_of_all(
    w: World,
    p: means::Plan,
    at: Scope,
    value: spec_fn(Record) -> Value,
) -> (turn_of: (Seq<int>, Value))
    requires
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } && {
            &&& names.len() == 0
            &&& keys.terms.len() == 0
            &&& keys.missing is None
            &&& keys.list == means::Choice::Set(ListKey::Whole)
            &&& max_groups is None
            &&& on_empty == Some(means::Choice::Set(OnEmpty::Row))
            &&& aggs.len() == 1
            &&& aggs[0].name == "values"@
            &&& aggs[0].agg is List
            &&& aggs[0].condition is None
            &&& !aggs[0].each
            &&& aggs[0].order is None
            &&& aggs[0].estimate is None
            &&& aggs[0].empty is None
            &&& aggs[0].max is None
            &&& aggs[0].of matches Some(x) && forall|here: Scope|
                plain(here) ==> #[trigger] gives(w, x, here, value(here.row))
            &&& gives_table(w, *input, at.part(0)) is Ok
        },
        plain(at),
    ensures
        p matches means::Plan::Group { input, .. } && {
            let rows = gives_table(w, *input, at.part(0))->Ok_0;
            let (turn, v) = turn_of;
            &&& turn.no_duplicates()
            &&& forall|k: int| 0 <= k < turn.len() ==> 0 <= #[trigger] turn[k] < rows.len()
            &&& forall|r: int| 0 <= r < rows.len() ==> #[trigger] turn.contains(r)
            &&& v == Value::List(
                present(in_this_turn(Seq::new(rows.len(), |i: int| one(value(rows[i].row))), turn)),
            )
            &&& gives_table(w, p, at) matches Ok(out) && out.len() == 1 && cell(
                out[0].row,
                "values"@,
            ) == v
        },
{
    let none = Seq::<Value>::empty();
    let values = |row: Record| Seq::<Value>::empty();
    let read = seq![Some(value)];
    let only = seq![None::<spec_fn(Record) -> bool>];
    let good = |row: Record| true;
    let e = w.env;
    if let means::Plan::Group { input, names, keys, aggs, on_empty, .. } = p {
        let rows = gives_table(w, *input, at.part(0))->Ok_0;
        assert(read_on(w, aggs, at, read, only, good)) by {
            assert forall|here: Scope, k: int|
                #![trigger within(here, at), aggs[k]]
                within(here, at) && good(here.row) && 0 <= k < aggs.len() implies (
            aggs[k].of matches Some(x) ==> gives(w, x, here, (read[k]->Some_0)(here.row))) by {
                assert(plain(here));
            }
        }
        lemma_group_on(w, p, at, values, read, only, good);
        let out = gives_table(w, p, at)->Ok_0;
        let all = Seq::new(rows.len(), |i: int| one(value(rows[i].row)));
        let groups = choose|groups: Seq<Group>|
            #![trigger groups.len()]
            {
                &&& out.len() == groups.len()
                &&& if rows.len() == 0 && names.len() == 0 && on_empty is Some && taken(
                    w.env,
                    on_empty->Some_0,
                ) is Row {
                    groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                } else {
                    is_grouped(rows, keys_by(w.env, keys, values), groups)
                }
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_row_where(
                        w.env,
                        rows,
                        names,
                        aggs,
                        read,
                        only,
                        groups[g],
                        #[trigger] out[g],
                    )
            };
        assert(groups.len() == 1 && groups[0].rows.no_duplicates() && (forall|i: int| #[trigger]
            groups[0].rows.contains(i) <==> 0 <= i < rows.len())) by {
            if rows.len() > 0 {
                let by = keys_by(e, keys, values);
                assert forall|row: Record| #[trigger] by(row) == seq![none] by {
                    lemma_no_key(row, values);
                }
                lemma_one_of_all(rows, by, groups);
            }
        }
        let members = groups[0].rows;
        assert(is_row_where(e, rows, names, aggs, read, only, groups[0], out[0]));
        let said = choose|said: Seq<Value>|
            #![trigger said.len()]
            said.len() == aggs.len() && (forall|k: int|
                0 <= k < aggs.len() ==> is_said(
                    e,
                    aggs[k],
                    rows,
                    members_read(rows, members, only[k]),
                    read[k],
                    #[trigger] said[k],
                )) && out[0].row == over(
                over(
                    Seq::empty(),
                    Seq::new(names.len(), |c: int| (names[c], with_ints(groups[0].values[c]))),
                ),
                Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
            );
        assert(is_said(e, aggs[0], rows, members, Some(value), said[0]));
        let order = choose|order: Seq<int>| #[trigger]
            is_order(order, members.len()) && {
                let every = order.map_values(|i: int| one(value(rows[members[i]].row)));
                said[0] == aggregated(e, aggs[0], every, present(every))
            };
        let these = Seq::new(members.len(), |i: int| one(value(rows[members[i]].row)));
        let every = order.map_values(|i: int| one(value(rows[members[i]].row)));
        assert(every =~= in_this_turn(these, order));
        lemma_list(e, aggs[0], these, order, None);
        let turned = choose|turned: Seq<int>| #[trigger]
            is_order(turned, these.len()) && said[0] == list_in_turn(these, turned, false, None);
        lemma_is_order(turned, members.len());
        let turn = turned.map_values(|i: int| members[i]);
        assert forall|k: int| 0 <= k < turn.len() implies 0 <= #[trigger] turn[k] < rows.len() by {
            assert(members.contains(members[turned[k]]));
        }
        assert forall|i: int, j: int|
            0 <= i < turn.len() && 0 <= j < turn.len() && i != j implies turn[i] != turn[j] by {
            assert(turned[i] != turned[j]);
        }
        assert forall|r: int| 0 <= r < rows.len() implies #[trigger] turn.contains(r) by {
            assert(members.contains(r));
            let m = choose|m: int| 0 <= m < members.len() && members[m] == r;
            assert(turned.contains(m));
            let k = choose|k: int| 0 <= k < turned.len() && turned[k] == m;
            assert(turn[k] == r);
        }
        assert(in_this_turn(these, turned) =~= in_this_turn(all, turn));
        assert(said[0] == Value::List(present(in_this_turn(all, turn))));
        let set = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
        let keyed = Seq::new(names.len(), |c: int| (names[c], with_ints(groups[0].values[c])));
        assert(over(Seq::<(Text, Value)>::empty(), keyed) == Seq::<(Text, Value)>::empty());
        lemma_cell_set(Seq::empty(), set, 0);
        (turn, said[0])
    } else {
        (Seq::empty(), Value::Missing)
    }
}

/// With no key a row has the one key of no values.
proof fn lemma_no_key(row: Record, values: spec_fn(Record) -> Seq<Value>)
    requires
        values(row) == Seq::<Value>::empty(),
    ensures
        keys_in(MissingKey::Same, ListKey::Whole, values(row)) == seq![Seq::<Value>::empty()],
{
    let none = Seq::<Value>::empty();
    let columns = none.map_values(|v: Value| choices(v, ListKey::Whole));
    assert(columns =~= Seq::<Seq<Value>>::empty());
    let ways = product(columns);
    assert(ways =~= seq![none]);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    reveal_with_fuel(different_keys, 2);
    assert(different_keys(ways) =~= seq![none]);
}

/// The term that reads the one row of a plan that lists what a subquery found.
pub proof fn lemma_one_found(
    j: formal::Json,
    count: formal::Json,
    bare: formal::Json,
    all: formal::Json,
    r: formal::Json,
    term: Term,
    read: Term,
    name: Text,
    less: Names,
    more: Names,
    of: Hunting,
    known: Knows,
    within: Within,
    col: Text,
    on: formal::Json,
)
    requires
        flows(j, less, of, known, from_query(within.hunt, true)),
        col == if within.column@ == "timestamp"@ && !known.fresh && !known.defined.contains(
            "timestamp"@,
        ) {
            "$time"@
        } else {
            within.column@
        },
        forall|w: World, here: Scope| #[trigger]
            worth(w, read, here, taken_read(hunted(ground(w), of), within.counted, here.row, col)),
        dressed(count, aggregate_json("values"@, Agg::List(read))),
        is_node(
            bare,
            "group"@,
            seq![
                ("input"@, j),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(seq![count])),
                ("on_empty"@, on),
            ],
        ),
        on == OnEmpty::Row.formal(),
        dressed(all, bare),
        refers(r, name),
        has_all(more, less),
        more.plans == less.plans.push((name, all)),
        more.once == less.once.push(name),
        forall|x: means::Term| #[trigger]
            says_term(term.formal(), x) ==> (x matches means::Term::Scalar(p, c, params)
                && says_plan(r, *p) && c == "values"@ && params.len() == 0),
    ensures
        found_one(term, more, of, within),
{
    assert forall|w: World| #[trigger] carries(w, more) implies exists|v: Value| #[trigger]
        worth_everywhere(w, term, v) && one_found(hunted(ground(w), of), within, v) by {
        let s = hunted(ground(w), of);
        let deeper = w.deeper();
        lemma_deeper(w, more, less);
        let last = more.plans.len() - 1;
        assert(more.plans[last] == (name, all));
        assert(more.once[more.once.len() - 1] == name);
        assert(w.module.once.contains(name));
        assert(w.module.plans.contains_key(name) && says_plan(all, w.module.plans[name]));
        let p = w.module.plans[name];
        lemma_dressed_plan(all, bare, p);
        OnEmpty::Row.lemma_reads();
        lemma_group_of_all(bare, j, count, on, p);
        if let means::Plan::Group { input, names, keys, aggs, .. } = p {
            lemma_group_keys(bare, j, count, on, p);
            let a = aggs[0];
            lemma_list_word(count, read, a);
            let first = RunId::Nth(0);
            let at = Scope::empty(Site { run: first, way: seq![Crumb::Plan(name)] });
            assert(at.elements =~= Map::<Text, Value>::empty());
            assert(at.part(0).elements == at.elements);
            lemma_flows_at(
                deeper,
                *input,
                at.part(0),
                j,
                less,
                of,
                known,
                from_query(within.hunt, true),
            );
            let value = |row: Record| taken_read(s, within.counted, row, col);
            let x = a.of->Some_0;
            assert forall|here: Scope| plain(here) implies #[trigger] gives(
                deeper,
                x,
                here,
                value(here.row),
            ) by {
                assert(worth(deeper, read, here, taken_read(s, within.counted, here.row, col)));
            }
            let (turn, said) = lemma_list_of_all(deeper, p, at, value);
            let rows = gives_table(deeper, *input, at.part(0))->Ok_0;
            let v = one(said);
            let sub = flow_of(s, known, rows);
            assert(a_table(sub) && pipeline(s, within.hunt, true, sub));
            let there_is = Seq::new(rows.len(), |i: int| one(value(rows[i].row)));
            assert(there_is =~= Seq::new(
                rows.len(),
                |i: int| one(taken_read(s, within.counted, rows[i].row, col)),
            ));
            lemma_listed(s, within, col, known, rows, turn, there_is);
            assert(values_found(s, within.column@, within.counted, sub, v));
            assert(one_found(s, within, v));
            let out = gives_table(deeper, p, at)->Ok_0;
            assert forall|there: Scope| #[trigger] worth(w, term, there, v) by {
                assert forall|y: means::Term| #[trigger] says_term(term.formal(), y) implies gives(
                    w,
                    y,
                    there,
                    v,
                ) by {
                    lemma_scalar_of_once(w, y, there, name, r, out);
                }
            }
            assert(worth_everywhere(w, term, v));
        }
    }
}

/// What a read of a column of a row is, which a command takes to another table.
pub open spec fn taken_read(s: Hunted, counted: bool, row: Record, col: Text) -> Value {
    if counted {
        computed(s.env, Some(Kind::Time), one(cell(row, col)))
    } else {
        one(cell(row, col))
    }
}

/// The list of what the rows of a subquery's table have is what the meaning asks of it.
proof fn lemma_listed(
    s: Hunted,
    within: Within,
    col: Text,
    known: Knows,
    rows: Tuples,
    turn: Seq<int>,
    read: Seq<Value>,
)
    requires
        col == if within.column@ == "timestamp"@ && !known.fresh && !known.defined.contains(
            "timestamp"@,
        ) {
            "$time"@
        } else {
            within.column@
        },
        turn.no_duplicates(),
        forall|k: int| 0 <= k < turn.len() ==> 0 <= #[trigger] turn[k] < rows.len(),
        forall|r: int| 0 <= r < rows.len() ==> #[trigger] turn.contains(r),
        read == Seq::new(rows.len(), |i: int| one(taken_read(s, within.counted, rows[i].row, col))),
    ensures
        values_found(
            s,
            within.column@,
            within.counted,
            flow_of(s, known, rows),
            one(Value::List(present(in_this_turn(read, turn)))),
        ),
{
    let sub = flow_of(s, known, rows);
    let which = lemma_those(read, turn);
    let list = present(in_this_turn(read, turn));
    let (name, counted) = (within.column@, within.counted);
    assert(place_of(sub, name) == col);
    assert forall|r: int| 0 <= r < rows.len() implies one(
        #[trigger] found_in(s, name, counted, sub, r),
    ) == read[r] by {
        let v = cell(rows[r].row, col);
        assert(sub.rows[r].cols == rows[r].row);
        lemma_one_is_settled(v);
        if counted {
            lemma_counted_one(s.env, v);
        } else {
            lemma_one_is_settled(one(v));
        }
    }
    assert forall|k: int| 0 <= k < which.len() implies 0 <= #[trigger] which[k] < sub.rows.len()
        && !(one(found_in(s, name, counted, sub, which[k])) is Missing) by {
        assert(turn.contains(which[k]));
    }
    assert forall|k: int, l: int| 0 <= k < l < which.len() implies #[trigger] which[k]
        != #[trigger] which[l] by {}
    assert forall|r: int|
        0 <= r < sub.rows.len() && !(one(
            #[trigger] found_in(s, name, counted, sub, r),
        ) is Missing) implies which.contains(r) by {
        assert(turn.contains(r));
        let k = choose|k: int| 0 <= k < turn.len() && turn[k] == r;
        assert(which.contains(turn[k]));
    }
    assert(those_found(s, name, counted, sub, which));
    assert forall|k: int| 0 <= k < list.len() implies one(#[trigger] list[k]) == one(
        found_in(s, name, counted, sub, which[k]),
    ) by {
        let r = which[k];
        assert(turn.contains(r));
        assert(list[k] == read[r]);
        lemma_one_is_settled(taken_read(s, counted, rows[r].row, col));
    }
    assert(lists(s, name, counted, sub, which, list));
    lemma_one_is_settled(Value::List(list));
    if list.len() == 0 {
        assert(list =~= Seq::<Value>::empty());
    }
}

/// The aggregate that lists what a subquery found is read as one.
proof fn lemma_list_word(j: formal::Json, read: Term, a: means::Aggregate)
    requires
        says_aggregate(j, a),
        dressed(j, aggregate_json("values"@, Agg::List(read))),
    ensures
        a.name == "values"@,
        a.agg is List,
        a.condition is None,
        !a.each,
        a.order is None,
        a.estimate is None,
        a.empty is None,
        a.max is None,
        a.of matches Some(x) && says_term(read.formal(), x),
{
    let made = aggregate_json("values"@, Agg::List(read));
    let of = seq![
        ("name"@, formal::Json::Str("values"@)),
        ("agg"@, formal::Json::Str("list"@)),
        ("of"@, read.formal()),
    ];
    assert(made->Object_0 =~= of);
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("empty");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("skip_missing");
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    assert(get(j, "name"@) == get(made, "name"@));
    assert(get(j, "agg"@) == get(made, "agg"@));
    assert(get(j, "of"@) == get(made, "of"@));
    assert(get(j, "where"@) == get(made, "where"@));
    assert(get(j, "elements"@) == get(made, "elements"@));
    assert(get(j, "empty"@) == get(made, "empty"@));
    assert(get(j, "order"@) == get(made, "order"@));
    assert(get(j, "max"@) == get(made, "max"@));
    assert(get(j, "estimate"@) == get(made, "estimate"@));
    lemma_aggregate_says(j, a);
    lemma_agg_plain(j, a.agg, "list"@);
}

/// A `group` with no keys says nothing of missing ones, and takes a list as one.
proof fn lemma_group_keys(
    j: formal::Json,
    input: formal::Json,
    count: formal::Json,
    on: formal::Json,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "group"@,
            seq![
                ("input"@, input),
                ("keys"@, formal::Json::List(Seq::empty())),
                ("aggs"@, formal::Json::List(seq![count])),
                ("on_empty"@, on),
            ],
        ),
        says_plan(j, p),
        p is Group,
    ensures
        p->Group_keys.missing is None,
        p->Group_keys.list == means::Choice::Set(ListKey::Whole),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    let parts = seq![
        ("input"@, input),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(seq![count])),
        ("on_empty"@, on),
    ];
    let of = seq![("node"@, formal::Json::Str("group"@))] + parts;
    lemma_absent(of);
    lemma_there(of, 0);
    assert(get(j, "node"@) == member(of, "node"@));
    assert(get(j, "missing_key"@) == member(of, "missing_key"@));
    assert(get(j, "list_key"@) == member(of, "list_key"@));
    assert(get(j, "missing_key"@) is None);
    assert(get(j, "list_key"@) is None);
    lemma_group_says(j, p);
}

/// A scalar of a plan that is evaluated once and has one row, wherever it stands.
proof fn lemma_scalar_of_once(
    w: World,
    x: means::Term,
    at: Scope,
    name: Text,
    r: formal::Json,
    out: Tuples,
)
    requires
        x matches means::Term::Scalar(p, c, params) && says_plan(r, *p) && c == "values"@
            && params.len() == 0,
        refers(r, name),
        one_run(w),
        w.left > 0,
        w.module.once.contains(name),
        w.module.plans.contains_key(name),
        once_table(w, (w.left - 1) as nat, name, RunId::Nth(0)) == Ok::<Tuples, Stop>(out),
        out.len() == 1,
    ensures
        gives(w, x, at, one(cell(out[0].row, "values"@))),
{
    reveal(gives);
    let v = one(cell(out[0].row, "values"@));
    if let means::Term::Scalar(p, c, params) = x {
        lemma_a_ref(r, name, *p);
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == v) by {
            let left = (w.left - 1) as nat;
            let run = here.site.run;
            assert(once_table(w, left, name, run) == once_table(w, left, name, RunId::Nth(0)));
            lemma_nothing_set(w, params, here.part(0));
            let below = Scope { row: Seq::empty(), ..here.part(1).given(Seq::empty()) };
            ref_is(w, *p, below);
            assert(below.site.run == run);
            assert(World { left, ..w } == w.deeper());
            assert(table(w, *p, below) == Ok::<Tuples, Stop>(out));
            let site = here.site.at(Crumb::Part(2));
            lemma_shuffled_multiset(w.env, site, out);
            let mixed = shuffled(w.env, site, out);
            assert(mixed.len() == 1) by {
                mixed.to_multiset_ensures();
                out.to_multiset_ensures();
            }
            assert(mixed[0] == out[0]) by {
                vstd::seq_lib::to_multiset_contains(mixed, mixed[0]);
                vstd::seq_lib::to_multiset_contains(out, mixed[0]);
                assert(mixed.contains(mixed[0]));
            }
            reveal(term);
        }
    }
}

} // verus!
