//! What the second plan of `x IN (FROM …)` holds: one row, with how many rows the query gives,
//! how many of them have no value or several, and the values of the others.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::aggregate::aggregated;
use opentide_semantics::env::{Env, Scope, Stop, Table, as_map};
use opentide_semantics::function::{different, present};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{Group, with_ints};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, column, key, one, over};
use opentide_semantics::words::ListKey;
use vstd::prelude::*;

use super::compared_proof::lemma_one_twice;
use super::condition_proof::{lemma_stays_not, lemma_stays_present};
use super::queried_proof::{alone, are_those, cell, has_null, has_some, is_found, picked};
use super::stats_made::lemma_written;
use super::stats_values::lemma_different_of;
use super::stats_whole::{lemma_node_reads, stats_node};
use super::texts_proof::is_one;
use crate::form::{Agg, Aggregate, Predicate, Term, Value as _};
use crate::made::nodes::{aggregate_json, lemma_agg_plain, lemma_aggregate_says, says_aggregate};
use crate::made::{put_in, says, says_plan, says_term};
use crate::session::refers;
use crate::told::applied::{lemma_column_there, lemma_over_in_order, lemma_over_map};
use crate::told::exact::{as_known, lemma_settled, settled};
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
use crate::told::groups::{
    counted, is_grouped, is_row_where, is_said, keys_by, lemma_group_on, lemma_no_key,
    lemma_one_of_all, read_on,
};
use crate::told::rows::within;
use crate::told::{gives, tells, there, worth};

verus! {

/// The column of a row that is looked in.
pub(super) open spec fn value_cell(row: Record) -> Value {
    cell(row, "value"@)
}

/// The values of the rows of a query, one for each.
pub(super) open spec fn column_values(rows: Table) -> Seq<Value> {
    Seq::new(rows.len(), |i: int| value_cell(rows[i].row))
}

/// Whether no value is a list in a list, which no column of Elasticsearch holds.
pub(super) open spec fn not_nested(v: Value) -> bool {
    is_one(false, v) ==> !(one(v) is List)
}

/// Whether a term reads the one value of the column, and nothing of several.
pub(super) open spec fn reads_single(of: Term) -> bool {
    forall|w: World, at: Scope, v: Value|
        v == picked(false, value_cell(at.row)) ==> #[trigger] stays_worth(w, of, at, v)
}

/// Whether a predicate says that a row has no one value there.
pub(super) open spec fn says_none(of: Predicate) -> bool {
    forall|w: World, at: Scope| #[trigger] says_none_at(w, of, at)
}

/// The same of one row.
pub(super) open spec fn says_none_at(w: World, of: Predicate, at: Scope) -> bool {
    stays_truth(w, of, at, as_known(has_none(at.row)))
}

/// Whether a node has the three aggregates of `x IN (FROM …)` over the plan of this name.
pub(super) open spec fn is_findings(node: formal::Json, under: Text) -> bool {
    exists|input: formal::Json, aggs: Seq<Aggregate>, read: Term, none: Predicate|
        #![trigger stats_node(node, input, Seq::empty(), false, aggs), reads_single(read), says_none(none)]
        {
            &&& refers(input, under)
            &&& stats_node(node, input, Seq::empty(), false, aggs)
            &&& are_findings(aggs, read, none)
            &&& reads_single(read)
            &&& says_none(none)
        }
}

/// The three aggregates.
pub(super) open spec fn are_findings(aggs: Seq<Aggregate>, read: Term, none: Predicate) -> bool {
    &&& aggs.len() == 3
    &&& aggs[0].formal() == aggregate_json("rows"@, Agg::Rows)
    &&& put_in(aggregate_json("nulls"@, Agg::Rows), "where"@, none.formal(), aggs[1].formal())
    &&& aggs[2].formal() == aggregate_json("values"@, Agg::Set(read))
}

/// What an aggregate of these is read as: of every row or of those that a predicate holds of.
spec fn read_as(
    a: means::Aggregate,
    name: Text,
    is_set: bool,
    of: Option<formal::Json>,
    only: Option<formal::Json>,
) -> bool {
    &&& a.name == name
    &&& if is_set {
        a.agg is Distincts
    } else {
        a.agg is Count
    }
    &&& match of {
        Some(j) => a.of matches Some(x) && says_term(j, x),
        None => a.of is None,
    }
    &&& match only {
        Some(j) => a.condition matches Some(p) && says(j, p),
        None => a.condition is None,
    }
    &&& crate::told::groups::is_plain(a)
    &&& is_set ==> a.empty is None && a.max is None
}

/// Each is read as what it is written as.
#[verifier::spinoff_prover]
proof fn lemma_read_as(
    aggs: Seq<Aggregate>,
    read: Term,
    none: Predicate,
    made: Seq<means::Aggregate>,
)
    requires
        are_findings(aggs, read, none),
        made.len() == 3,
        forall|i: int| 0 <= i < 3 ==> says_aggregate(aggs[i].formal(), #[trigger] made[i]),
    ensures
        read_as(made[0], "rows"@, false, None, None),
        read_as(made[1], "nulls"@, false, None, Some(none.formal())),
        read_as(made[2], "values"@, true, Some(read.formal()), None),
{
    letters!["name" "agg" "of" "elements" "where" "skip_missing" "empty" "order" "max" "estimate" "count" "set"];
    lemma_written("rows"@, Agg::Rows);
    lemma_written("nulls"@, Agg::Rows);
    lemma_written("values"@, Agg::Set(read));
    assert(says_aggregate(aggs[0].formal(), made[0]));
    assert(says_aggregate(aggs[1].formal(), made[1]));
    assert(says_aggregate(aggs[2].formal(), made[2]));
    lemma_aggregate_says(aggs[0].formal(), made[0]);
    lemma_aggregate_says(aggs[1].formal(), made[1]);
    lemma_aggregate_says(aggs[2].formal(), made[2]);
    lemma_agg_plain(aggs[0].formal(), made[0].agg, "count"@);
    lemma_agg_plain(aggs[1].formal(), made[1].agg, "count"@);
    lemma_agg_plain(aggs[2].formal(), made[2].agg, "set"@);
}

/// Whether the one value of a row is none.
pub(super) open spec fn has_none(row: Record) -> bool {
    !there(picked(false, value_cell(row)))
}

/// The one value of a field of the column reads it.
pub(super) proof fn lemma_reads_single(field: Term, of: Term)
    requires
        forall|x: means::Term| #[trigger]
            says_term(field.formal(), x) ==> x == means::Term::Field("value"@, None),
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, field, at, v) ==> worth(w, of, at, picked(false, v)),
    ensures
        reads_single(of),
{
    assert forall|w: World, at: Scope, v: Value|
        v == picked(false, value_cell(at.row)) implies #[trigger] stays_worth(w, of, at, v) by {
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, of, here, v) by {
            assert forall|x: means::Term| #[trigger] says_term(field.formal(), x) implies gives(
                w,
                x,
                here,
                value_cell(at.row),
            ) by {
                crate::told::lemma_plain_gives(w, x, here, value_cell(at.row));
            }
            assert(worth(w, field, here, value_cell(at.row)));
        }
    }
}

/// `not` of `present` of it says that a row has no one value.
pub(super) proof fn lemma_says_none(none: Predicate, had: Predicate, of: Term)
    requires
        reads_single(of),
        forall|p: means::Predicate| #[trigger]
            says(none.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                had.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(had.formal(), p) ==> (p matches means::Predicate::Present(x, empty) && says_term(
                of.formal(),
                x,
            ) && empty == means::Choice::Set(false)),
    ensures
        says_none(none),
{
    assert forall|w: World, at: Scope| #[trigger] says_none_at(w, none, at) by {
        let v = picked(false, value_cell(at.row));
        assert(stays_worth(w, of, at, v));
        lemma_stays_present(w, had, of, at, v);
        lemma_stays_not(w, none, had, at, as_known(there(v)));
    }
}

/// What the aggregates read of a row.
spec fn read_of() -> Seq<Option<spec_fn(Record) -> Value>> {
    seq![None, None, Some(|row: Record| picked(false, value_cell(row)))]
}

/// Which rows they read.
spec fn only_of() -> Seq<Option<spec_fn(Record) -> bool>> {
    seq![None, Some(|row: Record| has_none(row)), None]
}

/// The terms of the aggregates say it.
#[verifier::spinoff_prover]
proof fn lemma_read_on(
    w: World,
    at: Scope,
    made: Seq<means::Aggregate>,
    read: Term,
    none: Predicate,
)
    requires
        made.len() == 3,
        read_as(made[0], "rows"@, false, None, None),
        read_as(made[1], "nulls"@, false, None, Some(none.formal())),
        read_as(made[2], "values"@, true, Some(read.formal()), None),
        reads_single(read),
        says_none(none),
    ensures
        read_on(w, made, at, read_of(), only_of(), |row: Record| true),
{
    assert forall|here: Scope, k: int|
        #![trigger within(here, at), made[k]]
        within(here, at) && 0 <= k < made.len() implies (made[k].of matches Some(x) ==> gives(
        w,
        x,
        here,
        (read_of()[k]->Some_0)(here.row),
    )) by {
        if k == 2 {
            let v = picked(false, value_cell(here.row));
            assert(stays_worth(w, read, here, v));
            assert(crate::told::filled::elsewhere(here, here));
            assert(crate::told::worth(w, read, here, v));
        }
    }
    assert forall|here: Scope, k: int|
        #![trigger within(here, at), made[k]]
        within(here, at) && 0 <= k < made.len() implies (made[k].condition matches Some(c)
        ==> tells(w, c, here, (only_of()[k]->Some_0)(here.row))) by {
        if k == 1 {
            let t = has_none(here.row);
            assert(says_none_at(w, none, here));
            assert(crate::told::filled::elsewhere(here, here));
            let c = made[k].condition->Some_0;
            assert(crate::told::exact::comes_to(w, c, here, crate::told::exact::only(as_known(t))));
            lemma_settles(w, c, here, t);
        }
    }
}

/// A predicate that comes to one truth value tells it.
proof fn lemma_settles(w: World, c: means::Predicate, here: Scope, t: bool)
    requires
        crate::told::exact::comes_to(w, c, here, crate::told::exact::only(as_known(t))),
    ensures
        tells(w, c, here, t),
{
    reveal(crate::told::exact::comes_to);
    assert(crate::told::exact::comes_to(w, c, here, settled(t)));
    lemma_settled(w, c, here, t);
}

/// With no key every row is in the one group.
#[verifier::spinoff_prover]
proof fn lemma_one_group(e: Env, rows: Table, keys: means::Keyed, groups: Seq<Group>)
    requires
        rows.len() > 0,
        is_grouped(rows, keys_by(e, keys, |row: Record| Seq::<Value>::empty()), groups),
        keys.list == means::Choice::Set(ListKey::Whole),
        keys.missing is None,
        keys.terms.len() == 0,
    ensures
        groups.len() == 1,
        forall|i: int| #[trigger] groups[0].rows.contains(i) <==> 0 <= i < rows.len(),
        groups[0].rows.no_duplicates(),
{
    let values = |row: Record| Seq::<Value>::empty();
    let none = Seq::<Value>::empty();
    let by = keys_by(e, keys, values);
    assert forall|row: Record| #[trigger] by(row) == seq![none] by {
        lemma_no_key(row, values);
    }
    lemma_one_of_all(rows, by, groups);
}

/// What the group gives of the rows of a query is what is found in its column.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_finds(
    w: World,
    node: formal::Json,
    under: Text,
    p: means::Plan,
    at: Scope,
    rows: Table,
)
    requires
        is_findings(node, under),
        says_plan(node, p),
        forall|q: means::Plan|
            q == (means::Plan::Ref { plan: under }) ==> #[trigger] table(w, q, at.part(0)) == Ok::<
                Table,
                Stop,
            >(rows),
        forall|i: int| 0 <= i < rows.len() ==> not_nested(#[trigger] column_values(rows)[i]),
    ensures
        table(w, p, at) matches Ok(out) && is_found(out, column_values(rows)),
{
    let (input, aggs, read, none) = choose|
        input: formal::Json,
        aggs: Seq<Aggregate>,
        read: Term,
        none: Predicate,
    |
        #![trigger stats_node(node, input, Seq::empty(), false, aggs), reads_single(read), says_none(none)]
        {
            &&& refers(input, under)
            &&& stats_node(node, input, Seq::empty(), false, aggs)
            &&& are_findings(aggs, read, none)
            &&& reads_single(read)
            &&& says_none(none)
        };
    lemma_node_reads(node, input, Seq::empty(), false, aggs, p);
    if let means::Plan::Group { input: q, names, keys, aggs: made, on_empty, .. } = p {
        crate::told::plans::lemma_a_ref(input, under, *q);
        lemma_read_as(aggs, read, none, made);
        lemma_read_on(w, at, made, read, none);
        let values = |row: Record| Seq::<Value>::empty();
        lemma_group_on(w, p, at, values, read_of(), only_of(), |row: Record| true);
        let out = table(w, p, at)->Ok_0;
        let groups = choose|groups: Seq<Group>|
            #![trigger groups.len()]
            {
                &&& out.len() == groups.len()
                &&& if rows.len() == 0 && names.len() == 0 && on_empty is Some
                    && opentide_semantics::env::taken(w.env, on_empty->Some_0) is Row {
                    groups == seq![Group { values: Seq::empty(), rows: Seq::empty() }]
                } else {
                    is_grouped(rows, keys_by(w.env, keys, values), groups)
                }
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_row_where(
                        w.env,
                        rows,
                        names,
                        made,
                        read_of(),
                        only_of(),
                        groups[g],
                        #[trigger] out[g],
                    )
            };
        if rows.len() > 0 {
            lemma_one_group(w.env, rows, keys, groups);
        }
        assert(is_row_where(w.env, rows, names, made, read_of(), only_of(), groups[0], out[0]));
        lemma_row_found(w.env, rows, names, made, groups[0], out[0].row);
        assert(out =~= seq![out[0]]);
    }
}

/// The one row.
#[verifier::spinoff_prover]
proof fn lemma_row_found(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    made: Seq<means::Aggregate>,
    of: Group,
    row: Record,
)
    requires
        names.len() == 0,
        made.len() == 3,
        made[0].name == "rows"@ && made[0].agg is Count,
        made[1].name == "nulls"@ && made[1].agg is Count,
        made[2].name == "values"@ && made[2].agg is Distincts && made[2].max is None
            && made[2].empty is None,
        of.rows.no_duplicates(),
        forall|i: int| #[trigger] of.rows.contains(i) <==> 0 <= i < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> not_nested(#[trigger] column_values(rows)[i]),
        exists|said: Seq<Value>|
            #![trigger said.len()]
            said.len() == made.len() && (forall|k: int|
                0 <= k < made.len() ==> is_said(
                    e,
                    made[k],
                    rows,
                    counted(rows, of.rows, only_of()[k]),
                    read_of()[k],
                    #[trigger] said[k],
                )) && row == over(
                over(
                    Seq::empty(),
                    Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c]))),
                ),
                Seq::new(made.len(), |k: int| (made[k].name, said[k])),
            ),
    ensures
        forall|t: opentide_semantics::env::Tuple|
            t.row == row ==> #[trigger] is_found(seq![t], column_values(rows)),
{
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == made.len() && (forall|k: int|
            0 <= k < made.len() ==> is_said(
                e,
                made[k],
                rows,
                counted(rows, of.rows, only_of()[k]),
                read_of()[k],
                #[trigger] said[k],
            )) && row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(made.len(), |k: int| (made[k].name, said[k])),
        );
    let set = Seq::new(made.len(), |k: int| (made[k].name, said[k]));
    let none = Seq::<(Text, Value)>::empty();
    assert(over(none, Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))) == none);
    letters!["rows" "nulls" "values"];
    assert("rows"@.len() == 4 && "nulls"@.len() == 5 && "values"@.len() == 6);
    lemma_three(set);
    assert(is_said(e, made[0], rows, counted(rows, of.rows, only_of()[0]), read_of()[0], said[0]));
    assert(is_said(e, made[1], rows, counted(rows, of.rows, only_of()[1]), read_of()[1], said[1]));
    assert(is_said(e, made[2], rows, counted(rows, of.rows, only_of()[2]), read_of()[2], said[2]));
    lemma_all_counted(rows.len(), of.rows);
    lemma_nulls_counted(rows, of.rows);
    lemma_values_found(e, made[2], rows, of.rows, said[2]);
    assert(one(Value::Int(rows.len() as int)) == Value::Int(rows.len() as int));
    assert forall|t: opentide_semantics::env::Tuple| t.row == row implies #[trigger] is_found(
        seq![t],
        column_values(rows),
    ) by {}
}

/// A row of three columns has what each was set to.
proof fn lemma_three(set: Record)
    requires
        set.len() == 3,
        set[0].0 != set[1].0 && set[0].0 != set[2].0 && set[1].0 != set[2].0,
    ensures
        forall|i: int|
            0 <= i < 3 ==> cell(over(Seq::empty(), set), (#[trigger] set[i]).0) == one(set[i].1),
{
    let none = Seq::<(Text, Value)>::empty();
    let row = over(none, set);
    lemma_over_in_order(none, set);
    lemma_over_map(none, set);
    reveal_with_fuel(as_map, 4);
    assert forall|i: int| 0 <= i < 3 implies cell(row, (#[trigger] set[i]).0) == one(set[i].1) by {
        assert(as_map(set).contains_key(set[i].0) && as_map(set)[set[i].0] == set[i].1);
        lemma_column_there(row, set[i].0);
    }
}

/// Every row once is as many as there are.
proof fn lemma_all_counted(n: nat, of: Seq<int>)
    requires
        of.no_duplicates(),
        forall|i: int| #[trigger] of.contains(i) <==> 0 <= i < n,
    ensures
        of.len() == n,
{
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    of.unique_seq_to_set();
    assert(of.to_set() =~= all);
}

/// A filter keeps all where each is kept, and fewer where one is not.
proof fn lemma_all_kept(of: Seq<int>, f: spec_fn(int) -> bool)
    ensures
        of.filter(f).len() <= of.len(),
        (of.filter(f).len() < of.len()) == exists|at: int|
            0 <= at < of.len() && !f(#[trigger] of[at]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_all_kept(rest, f);
        if f(of.last()) {
            if exists|at: int| 0 <= at < of.len() && !f(#[trigger] of[at]) {
                let at = choose|at: int| 0 <= at < of.len() && !f(#[trigger] of[at]);
                assert(rest[at] == of[at]);
            }
            if exists|at: int| 0 <= at < rest.len() && !f(#[trigger] rest[at]) {
                let at = choose|at: int| 0 <= at < rest.len() && !f(#[trigger] rest[at]);
                assert(of[at] == rest[at]);
            }
        } else {
            assert(!f(of[of.len() - 1]));
        }
    }
}

/// Some row is counted as a null where one is, and some is not where a value is there.
proof fn lemma_nulls_counted(rows: Table, of: Seq<int>)
    requires
        forall|i: int| #[trigger] of.contains(i) <==> 0 <= i < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> not_nested(#[trigger] column_values(rows)[i]),
    ensures
        (counted(rows, of, only_of()[1]).len() > 0) == has_null(column_values(rows)),
        (counted(rows, of, only_of()[1]).len() < of.len()) == has_some(column_values(rows)),
{
    reveal(has_null);
    reveal(has_some);
    let values = column_values(rows);
    let says = only_of()[1]->Some_0;
    let f = |i: int| says(rows[i].row);
    let those = of.filter(f);
    assert(counted(rows, of, only_of()[1]) == those);
    assert forall|i: int| 0 <= i < rows.len() implies has_none(rows[i].row) == (alone(
        #[trigger] values[i],
    ) is Missing) by {
        lemma_one_twice(column(Value::Map(rows[i].row), "value"@));
        lemma_none_alone(values[i]);
    }
    broadcast use vstd::seq_lib::group_filter_ensures;

    lemma_all_kept(of, f);
    if those.len() < of.len() {
        let at = choose|at: int| 0 <= at < of.len() && !f(#[trigger] of[at]);
        assert(of.contains(of[at]));
        assert(!(alone(values[of[at]]) is Missing));
    }
    if has_some(values) {
        let i = choose|i: int| 0 <= i < values.len() && !(alone(#[trigger] values[i]) is Missing);
        assert(of.contains(i) && !f(i));
        let at = choose|at: int| 0 <= at < of.len() && of[at] == i;
        assert(!f(of[at]));
    }
    if those.len() > 0 {
        let i = those[0];
        of.lemma_filter_contains_rev(f, those[0]);
        assert(f(those[0]) && of.contains(those[0]));
        assert(alone(values[i]) is Missing);
    }
    if has_null(values) {
        let i = choose|i: int| 0 <= i < values.len() && alone(#[trigger] values[i]) is Missing;
        assert(of.contains(i) && f(i));
        let at = choose|at: int| 0 <= at < of.len() && of[at] == i;
        of.lemma_filter_contains(f, at);
    }
}

/// A value that is not one is none to an `==`.
proof fn lemma_none_alone(v: Value)
    requires
        not_nested(v),
        one(v) == v,
    ensures
        !there(picked(false, v)) == (alone(v) is Missing),
        !(alone(v) is Missing) ==> one(picked(false, v)) == alone(v),
        alone(v) is Missing ==> one(picked(false, v)) is Missing,
        !(alone(v) is List),
{
    lemma_one_twice(v);
}

/// The set of the values is that of the column.
#[verifier::spinoff_prover]
proof fn lemma_values_found(e: Env, a: means::Aggregate, rows: Table, of: Seq<int>, said: Value)
    requires
        a.agg is Distincts && a.max is None && a.empty is None,
        forall|i: int| #[trigger] of.contains(i) <==> 0 <= i < rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> not_nested(#[trigger] column_values(rows)[i]),
        is_said(e, a, rows, of, read_of()[2], said),
    ensures
        said matches Value::List(items) && are_those(items, column_values(rows)),
{
    reveal(are_those);
    let values = column_values(rows);
    let read = read_of()[2]->Some_0;
    let order = choose|order: Seq<int>| #[trigger]
        opentide_semantics::env::is_order(order, of.len()) && {
            let every = order.map_values(|i: int| one(read(rows[of[i]].row)));
            said == aggregated(e, a, every, present(every))
        };
    let every = order.map_values(|i: int| one(read(rows[of[i]].row)));
    let had = present(every);
    lemma_set_said(e, a, every, had);
    assert forall|i: int| 0 <= i < every.len() implies {
        let v = values[of[order[i]]];
        &&& 0 <= of[order[i]] < values.len()
        &&& #[trigger] every[i] == alone(v)
        &&& !(alone(v) is List)
    } by {
        assert(of.contains(of[order[i]]));
        let v = values[of[order[i]]];
        lemma_one_twice(column(Value::Map(rows[of[order[i]]].row), "value"@));
        lemma_none_alone(v);
    }
    assert forall|i: int| 0 <= i < values.len() implies every.contains(
        alone(#[trigger] values[i]),
    ) by {
        assert(of.contains(i));
        let m = choose|m: int| 0 <= m < of.len() && of[m] == i;
        crate::told::lemma_is_order(order, of.len());
        assert(order.contains(m));
        let k = choose|k: int| 0 <= k < order.len() && order[k] == m;
        assert(every[k] == alone(values[i]));
    }
    lemma_those(every, values);
}

/// The different ones of what the rows have alone are those of the column.
#[verifier::spinoff_prover]
proof fn lemma_those(every: Seq<Value>, values: Seq<Value>)
    requires
        forall|i: int|
            0 <= i < every.len() ==> !((#[trigger] every[i]) is List) && exists|k: int|
                0 <= k < values.len() && alone(#[trigger] values[k]) == every[i],
        forall|i: int| 0 <= i < values.len() ==> every.contains(alone(#[trigger] values[i])),
    ensures
        are_those(different(present(every)), values),
{
    reveal(are_those);
    let had = present(every);
    let items = different(had);
    lemma_different_of(had);
    super::stats_values::lemma_different_keys(had);
    lemma_present_of(every);
    assert forall|j: int| 0 <= j < items.len() implies !((#[trigger] items[j]) is Missing) && !(
    items[j] is List) && exists|i: int|
        0 <= i < values.len() && alone(#[trigger] values[i]) == items[j] by {
        assert(had.contains(items[j]));
        assert(every.contains(items[j]));
        let i = choose|i: int| 0 <= i < every.len() && every[i] == items[j];
        assert(!(every[i] is List));
    }
    assert forall|i: int|
        0 <= i < values.len() && !(alone(#[trigger] values[i]) is Missing) implies exists|j: int|
        0 <= j < items.len() && key(#[trigger] items[j]) == key(alone(values[i])) by {
        let v = alone(values[i]);
        assert(had.contains(v));
        let g = choose|g: int| 0 <= g < had.len() && had[g] == v;
        let keys = had.map_values(|v: Value| key(v));
        assert(keys[g] == key(v));
        assert(keys.contains(key(v)));
        let found = items.map_values(|v: Value| key(v));
        assert(found.contains(key(v)));
        let j = choose|j: int| 0 <= j < found.len() && found[j] == key(v);
        assert(key(items[j]) == key(v));
    }
}

/// A set is the different ones of what it reads.
proof fn lemma_set_said(e: Env, a: means::Aggregate, every: Seq<Value>, read: Seq<Value>)
    requires
        a.agg is Distincts && a.max is None && a.empty is None,
    ensures
        aggregated(e, a, every, read) == Value::List(different(read)),
{
    assert(different(read).len() == 0 ==> different(read) =~= Seq::empty());
}

/// What is there of some values is each of them that is not missing.
proof fn lemma_present_of(of: Seq<Value>)
    ensures
        forall|v: Value| #[trigger] present(of).contains(v) <==> !(v is Missing) && of.contains(v),
{
    let f = |v: Value| !(v is Missing);
    broadcast use vstd::seq_lib::group_filter_ensures;

    assert forall|v: Value| !(v is Missing) && of.contains(v) implies #[trigger] present(
        of,
    ).contains(v) by {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == v;
        of.lemma_filter_contains(f, i);
    }
    assert forall|v: Value| #[trigger] present(of).contains(v) implies !(v is Missing)
        && of.contains(v) by {
        let i = choose|i: int| 0 <= i < of.filter(f).len() && of.filter(f)[i] == v;
        assert(f(of.filter(f)[i]));
        of.lemma_filter_contains_rev(f, v);
        assert(of.contains(of.filter(f)[i]));
    }
}

} // verus!
