//! What a scalar that counts the rows of a reference tells: of all of them, or
//! of those that a predicate passes, however many the table has.
//!
//! What is proved: a group with no keys and one count gives one row, with the
//! number of the rows of its input; a filter of a reference has as many rows as
//! its predicate passes; a scalar of that column is that number.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{each, each_row, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{filter_is, group_is, reference_is, saying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{self, KeyedBy, all_rows, grouped_by, passing, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_open_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::OnEmpty;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::made::{self, lemma_absent, lemma_read_term, lemma_there, nodes::is_node};

verus! {

// ---- The count
/// Whether a plan counts the rows of its input into the column `n`, and gives a
/// row for that even when there are none.
pub open spec fn counts(p: means::Plan) -> bool {
    p matches means::Plan::Group { names, keys, aggs, max_groups, past, on_empty, .. }
        && names.len() == 0 && keys.terms.len() == 0 && aggs.len() == 1 && counts_rows(aggs[0])
        && max_groups is None && past is None && on_empty == Some(means::Choice::Set(OnEmpty::Row))
}

/// Whether an aggregate counts rows into the column `n`.
pub open spec fn counts_rows(a: means::Aggregate) -> bool {
    a.name == "n"@ && a.agg is Count && a.of is None && a.condition is None && a.estimate is None
}

/// Whether a plan has so many rows where it is read.
pub open spec fn rows_are(w: World, p: means::Plan, at: Scope, n: nat) -> bool {
    table(w, p, at) matches Ok(rows) && rows.len() == n
}

/// The rows of a reference as a plan reads them.
pub open spec fn rows_of(w: World, name: Text) -> Seq<Record> {
    (w.env.references)(name).map_values(|row: Record| nodes::stored(row))
}

/// A reference has the rows its table has.
pub proof fn lemma_reference_rows(w: World, p: means::Plan, at: Scope)
    requires
        p is Reference,
    ensures
        rows_are(w, p, at, rows_of(w, p->Reference_name).len()),
{
    reference_is(w, p, at);
}

/// How many of the first `n` rows pass.
pub open spec fn passed(rows: Seq<Record>, passes: spec_fn(Record) -> bool, n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        passed(rows, passes, (n - 1) as nat) + if passes(rows[n - 1]) {
            1nat
        } else {
            0nat
        }
    }
}

/// Some pass exactly when their number is above 0.
pub proof fn lemma_some_passed(rows: Seq<Record>, passes: spec_fn(Record) -> bool, n: nat)
    ensures
        passed(rows, passes, n) > 0 <==> exists|i: int| 0 <= i < n && #[trigger] passes(rows[i]),
    decreases n,
{
    if n > 0 {
        lemma_some_passed(rows, passes, (n - 1) as nat);
        if passes(rows[n - 1]) {
            assert(0 <= n - 1 < n);
        }
    }
}

/// The numbers of the rows that pass are as many as those rows.
proof fn lemma_count_passed(
    f: spec_fn(int) -> Fate<Seq<int>>,
    rows: Seq<Record>,
    passes: spec_fn(Record) -> bool,
    n: nat,
)
    requires
        n <= rows.len(),
        forall|k: int|
            0 <= k < rows.len() ==> #[trigger] f(k) == Ok::<Seq<int>, Stop>(
                if passes(rows[k]) {
                    seq![k]
                } else {
                    Seq::empty()
                },
            ),
    ensures
        each_row(n, f) matches Ok(of) && of.len() == passed(rows, passes, n),
    decreases n,
{
    if n > 0 {
        lemma_count_passed(f, rows, passes, (n - 1) as nat);
        assert(f(n - 1) == Ok::<Seq<int>, Stop>(
            if passes(rows[n - 1]) {
                seq![n - 1]
            } else {
                Seq::empty()
            },
        ));
    }
}

/// A filter of a reference has as many rows as its predicate passes, where the
/// predicate reads a parameter.
pub proof fn lemma_passing_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    name: Text,
    own: Value,
    passes: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Filter { input, condition } && (
        *input matches means::Plan::Reference { name: of, .. } && of == name) && forall|here: Scope|

            here.params.contains_pair("v"@, own) ==> #[trigger] tells(
                w,
                condition,
                here,
                passes(here.row),
            ),
        at.params.contains_pair("v"@, own),
    ensures
        rows_are(w, p, at, passed(rows_of(w, name), passes, rows_of(w, name).len())),
{
    filter_is(w, p, at);
    if let means::Plan::Filter { input, condition } = p {
        reference_is(w, *input, at.part(0));
        let rows = rows_of(w, name);
        let of = nodes::unbacked(rows);
        assert(table(w, *input, at.part(0)) == Ok::<Table, Stop>(of));
        let (all, says) = (all_rows(of), saying(w, condition));
        let f = |k: int|
            match says(at.part(9).on(all[k] as nat, of[all[k]].row)) {
                Ok(Truth::True) => Ok(seq![all[k]]),
                Ok(_) => Ok(Seq::empty()),
                Err(stop) => Err(stop),
            };
        assert forall|k: int| 0 <= k < rows.len() implies #[trigger] f(k) == Ok::<Seq<int>, Stop>(
            if passes(rows[k]) {
                seq![k]
            } else {
                Seq::empty()
            },
        ) by {
            let here = at.part(9).on(k as nat, rows[k]);
            assert(tells(w, condition, here, passes(here.row)));
            reveal(tells);
            assert(alike(here, here));
        }
        lemma_count_passed(f, rows, passes, rows.len());
        assert(passing(says, of, all, at.part(9)) == each_row(rows.len(), f));
        reveal(opentide_semantics::nodes::filter);
    }
}

/// With no keys, the first `n` rows are one group.
pub(super) proof fn lemma_one_group(by: KeyedBy, rows: Table, at: Scope, n: nat)
    requires
        by.terms.len() == 0,
        n <= rows.len(),
    ensures
        grouped_by(by, rows, at, n) == Ok::<keys::Groups, Stop>(
            keys::Groups {
                groups: if n == 0 {
                    Seq::empty()
                } else {
                    seq![keys::Group { values: Seq::empty(), rows: Seq::new(n, |i: int| i) }]
                },
                alone: Seq::empty(),
            },
        ),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        lemma_one_group(by, rows, at, i);
        let here = at.on(i, rows[i as int].row);
        let none = Seq::<Value>::empty();
        assert(keys::read_all(by.terms, here) == Ok::<Seq<Value>, Stop>(none));
        let ways = seq![none];
        assert(none.map_values(|v: Value| keys::choices(v, by.list)) =~= Seq::<
            Seq<Value>,
        >::empty());
        assert(keys::product(Seq::<Seq<Value>>::empty()) =~= ways);
        assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
        reveal_with_fuel(keys::different_keys, 2);
        assert(keys::different_keys(ways) =~= ways);
        assert(!keys::lacks(none));
        reveal_with_fuel(Seq::filter, 2);
        assert(ways.filter(|k: Seq<Value>| !keys::lacks(k)) =~= ways);
        let made = keys::keys_of(by, none);
        assert(made =~= seq![Some(none)]);
        assert(made.drop_last() =~= Seq::<keys::RowKey>::empty());
        reveal_with_fuel(keys::with_row, 2);
        reveal_with_fuel(keys::joined_by, 2);
        let before = grouped_by(by, rows, at, i)->Ok_0;
        let after = keys::with_row(before, made, i as int);
        assert(Seq::new(i, |i: int| i).push(i as int) =~= Seq::new(n, |i: int| i));
        if i == 0 {
            assert(seq![i as int] =~= Seq::new(n, |i: int| i));
        } else {
            assert(before.groups.drop_last() =~= Seq::<keys::Group>::empty());
        }
        assert(after.groups =~= seq![keys::Group { values: none, rows: Seq::new(n, |i: int| i) }]);
    }
}

/// A counting group gives one row, with the number of its input's rows.
pub proof fn lemma_group_count(w: World, p: means::Plan, at: Scope, n: nat)
    requires
        counts(p),
        rows_are(w, *p->Group_input, at.part(0), n),
    ensures
        table(w, p, at) matches Ok(got) && got.len() == 1 && got[0].row == seq![
            ("n"@, Value::Int(n as int)),
        ],
{
    group_is(w, p, at);
    if let means::Plan::Group { input, names, keys: by, aggs, max_groups, past, on_empty } = p {
        let rows = table(w, *input, at.part(0))->Ok_0;
        let keyed_by = opentide_semantics::meaning::keyed(w, by);
        reveal(opentide_semantics::meaning::keyed);
        reveal(opentide_semantics::meaning::reads);
        reveal(opentide_semantics::meaning::aggs);
        reveal(opentide_semantics::meaning::agg);
        reveal(opentide_semantics::meaning::says);
        let made = opentide_semantics::meaning::aggs(w, aggs);
        assert(made.len() == 1 && made[0].agg == aggs[0] && made[0].of is None
            && made[0].condition is None);
        lemma_one_group(keyed_by, rows, at.part(9).part(0), n);
        let sc = at.part(9);
        let all = Seq::new(n, |i: int| i);
        let group = keys::Group {
            values: Seq::empty(),
            rows: if n == 0 {
                Seq::empty()
            } else {
                all
            },
        };
        assert(group.rows.len() == n);
        let value = Value::Int(n as int);
        let column = seq![("n"@, value)];
        let turn = sc.part(3).site;
        let here = sc.part(3).part(0);
        let f = |i: int|
            opentide_semantics::aggregate::aggregate(w.env, made[i], rows, group.rows, turn, here);
        assert(f(0) == Ok::<Value, Stop>(value));
        reveal_with_fuel(each, 2);
        assert(each(1, f) matches Ok(of) && of =~= seq![value]);
        assert(nodes::aggregates(w.env, made, rows, group.rows, turn, here) matches Ok(of) && of
            =~= column);
        reveal_with_fuel(over, 2);
        let none = over(Seq::empty(), Seq::new(0, |c: int| (names[c], Value::Missing)));
        assert(none =~= Record::empty());
        assert(column.drop_last() =~= Record::empty());
        assert(over(Record::empty(), column) =~= column);
        reveal_with_fuel(each_row, 2);
        reveal(opentide_semantics::nodes::group);
        assert(taken_if(w.env, max_groups) is None);
    }
}

/// A scalar of the column a counting group gives is the number it counts, when
/// what it passes in is read the same everywhere.
pub proof fn lemma_scalar_count(w: World, x: means::Term, at: Scope, given: Record, n: nat)
    requires
        given.len() <= 1,
        x matches means::Term::Scalar(p, c, params) && c == "n"@ && counts(*p) && (forall|
            here: Scope,
        | #[trigger]
            alike(here, at) ==> keys::set(
                Seq::empty(),
                opentide_semantics::meaning::sets(w, params),
                here.part(0),
            ) == Ok::<Record, Stop>(given)) && (forall|sc: Scope|
            (given.len() == 1 ==> sc.params.contains_pair(given[0].0, given[0].1))
                ==> #[trigger] rows_are(w, *p->Group_input, sc, n)),
    ensures
        gives(w, x, at, Value::Int(n as int)),
{
    reveal(gives);
    reveal(term);
    reveal(table);
    reveal(opentide_semantics::meaning::sets);
    if let means::Term::Scalar(p, c, params) = x {
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == Value::Int(n as int)) by {
            let sc = Scope { row: Seq::empty(), ..here.part(1).given(given) };
            if given.len() == 1 {
                reveal_with_fuel(opentide_semantics::env::as_map, 2);
                assert(given.drop_last() =~= Record::empty());
                assert(sc.params.contains_pair(given[0].0, given[0].1));
            }
            assert(sc.part(0).params == sc.params);
            assert(keys::set(
                Seq::empty(),
                opentide_semantics::meaning::sets(w, params),
                here.part(0),
            ) == Ok::<Record, Stop>(given));
            assert(rows_are(w, *p->Group_input, sc.part(0), n));
            lemma_group_count(w, *p, sc, n);
            let got = table(w, *p, sc)->Ok_0;
            let site = here.site.at(opentide_semantics::env::Crumb::Part(2));
            let order = opentide_semantics::env::picked(w.env, site, 1);
            assert(order.len() == 1 && order[0] == 0);
            let row = got[0].row;
            assert(opentide_semantics::env::shuffled(w.env, site, got)[0] == got[0]);
            lemma_only_column(row, Value::Int(n as int));
        }
    }
}

/// The one column of a row is read from it.
pub(super) proof fn lemma_only_column(row: Record, v: Value)
    requires
        row == seq![("n"@, v)],
    ensures
        opentide_semantics::value::column(Value::Map(row), "n"@) == v,
{
    reveal(opentide_semantics::value::column);
    reveal_with_fuel(opentide_semantics::value::place, 2);
}

/// Nothing passed in is nothing given.
pub proof fn lemma_nothing_set(w: World, params: Seq<(Text, means::Term)>, at: Scope)
    requires
        params.len() == 0,
    ensures
        keys::set(Seq::empty(), opentide_semantics::meaning::sets(w, params), at) == Ok::<
            Record,
            Stop,
        >(Seq::empty()),
{
    reveal(opentide_semantics::meaning::sets);
    reveal_with_fuel(over, 1);
    let sets = opentide_semantics::meaning::sets(w, params);
    assert(sets.len() == 0);
    assert(Seq::new(sets.len(), |i: int| (sets[i].0, Value::Missing)) =~= Record::empty());
    assert(sets.map_values(|s: (Text, keys::Reads)| s.1).len() == 0);
}

/// One term passed in is given under its name.
pub proof fn lemma_one_set(w: World, params: Seq<(Text, means::Term)>, at: Scope, v: Value)
    requires
        params.len() == 1,
        gives(w, params[0].1, at.part(0), v) || gives(w, params[0].1, at, v),
    ensures
        keys::set(Seq::empty(), opentide_semantics::meaning::sets(w, params), at) == Ok::<
            Record,
            Stop,
        >(seq![(params[0].0, v)]),
{
    reveal(gives);
    reveal(term);
    reveal(opentide_semantics::meaning::sets);
    let sets = opentide_semantics::meaning::sets(w, params);
    let reads = sets.map_values(|s: (Text, keys::Reads)| s.1);
    let here = at.part(0);
    assert(alike(here, at));
    assert(alike(here, at.part(0)));
    let f = |i: int| (reads[i])(at.part(i as nat));
    assert((sets[0].1)(here) == term(w, params[0].1, here));
    assert(reads[0] == sets[0].1);
    assert(f(0) == Ok::<Value, Stop>(v));
    reveal_with_fuel(each, 2);
    assert(each(1, f) matches Ok(of) && of =~= seq![v]);
    assert(keys::read_all(reads, at) == each(1, f));
    let named = Seq::new(sets.len(), |i: int| (sets[i].0, seq![v][i]));
    assert(named =~= seq![(params[0].0, v)]);
    assert(named.drop_last() =~= Record::empty());
    reveal_with_fuel(over, 2);
    assert(over(Record::empty(), named) =~= named);
}

// ---- What is made
/// A scalar with one term passed in is read as that.
pub proof fn lemma_scalar_with(
    plan: formal::Json,
    column: Text,
    name: Text,
    value: formal::Json,
    x: means::Term,
)
    requires
        says_term(
            formal::Json::Object(
                seq![
                    ("scalar"@, plan),
                    ("column"@, formal::Json::Str(column)),
                    (
                        "params"@,
                        formal::Json::List(
                            seq![formal::Json::List(seq![formal::Json::Str(name), value])],
                        ),
                    ),
                ],
            ),
            x,
        ),
    ensures
        x matches means::Term::Scalar(p, c, params) && made::says_plan(plan, *p) && c == column
            && params.len() == 1 && params[0].0 == name && says_term(value, params[0].1),
{
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("call");
    reveal_strlit("choose");
    reveal_strlit("bool");
    reveal_strlit("scalar");
    reveal_strlit("column");
    reveal_strlit("params");
    let two = formal::Json::List(seq![formal::Json::Str(name), value]);
    let of = seq![
        ("scalar"@, plan),
        ("column"@, formal::Json::Str(column)),
        ("params"@, formal::Json::List(seq![two])),
    ];
    let j = formal::Json::Object(of);
    let deep = lemma_read_term(j, x);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    assert(get(j, "field"@) is None);
    assert(get(j, "const"@) is None);
    assert(get(j, "call"@) is None);
    assert(get(j, "choose"@) is None);
    assert(get(j, "bool"@) is None);
    assert(get(j, "scalar"@) == Some(plan));
    reveal(form::term_form);
    let r = opentide_semantics::form::readers(deep);
    let params = x->Scalar_2;
    assert(params.len() == 1 && params[0].0 == name && (r.term)(value) == Some(params[0].1));
    reveal(made::says_term);
    reveal(made::says_plan);
    assert((r.plan)(plan) == Some(*x->Scalar_0));
}

/// A counting aggregate is read as one.
pub proof fn lemma_count_aggregate(j: formal::Json, a: means::Aggregate)
    requires
        made::nodes::says_aggregate(j, a),
        get(j, "name"@) == Some(formal::Json::Str("n"@)),
        get(j, "agg"@) == Some(formal::Json::Str("count"@)),
        get(j, "of"@) is None,
        get(j, "where"@) is None,
        get(j, "estimate"@) is None,
    ensures
        counts_rows(a),
{
    made::nodes::lemma_aggregate_says(j, a);
    reveal(opentide_semantics::form::agg);
}

/// A group with no keys and one aggregate is read as it was made.
pub proof fn lemma_group_of_all(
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
        made::says_plan(j, p),
        form::option::<OnEmpty>(on) == Some(means::Choice::Set(OnEmpty::Row)),
    ensures
        p matches means::Plan::Group {
            input: of,
            names,
            keys: by,
            aggs,
            max_groups,
            past,
            on_empty,
        } && made::says_plan(input, *of) && names.len() == 0 && by.terms.len() == 0 && aggs.len()
            == 1 && made::nodes::says_aggregate(count, aggs[0]) && max_groups is None
            && past is None && on_empty == Some(means::Choice::Set(OnEmpty::Row)),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    let of = seq![
        ("node"@, formal::Json::Str("group"@)),
        ("input"@, input),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(seq![count])),
        ("on_empty"@, on),
    ];
    assert(seq![("node"@, formal::Json::Str("group"@))] + seq![
        ("input"@, input),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, formal::Json::List(seq![count])),
        ("on_empty"@, on),
    ] =~= of);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    lemma_there(of, 2);
    lemma_there(of, 3);
    lemma_there(of, 4);
    assert(get(j, "node"@) == member(of, "node"@));
    assert(get(j, "input"@) == member(of, "input"@));
    assert(get(j, "keys"@) == member(of, "keys"@));
    assert(get(j, "aggs"@) == member(of, "aggs"@));
    assert(get(j, "on_empty"@) == member(of, "on_empty"@));
    assert(get(j, "max_groups"@) == member(of, "max_groups"@));
    assert(get(j, "past"@) == member(of, "past"@));
    made::nodes::lemma_group_says(j, p);
    if let means::Plan::Group { names, keys: by, aggs, .. } = p {
        assert(names.zip_with(by.terms).len() == 0);
        assert(seq![count][0] == count);
    }
}

// ---- A box of the row
/// A box that reads the event and nothing else has the vendor's answer for it.
pub proof fn lemma_row_box_gives(w: World, call: means::Opaque, at: Scope)
    requires
        admits(w.module, w.env),
        call.reads is Args,
        call.repeats is Always,
        call.on_failure == Some(OnFailure::Missing),
        call.holds is None,
        call.args.len() == 1,
        call.args[0] is Row,
    ensures
        gives(
            w,
            means::Term::Opaque(call),
            at,
            answer(w.env, call.name, seq![Value::Map(visible(at.row))]),
        ),
{
    reveal(gives);
    let x = means::Term::Opaque(call);
    let args = seq![Value::Map(visible(at.row))];
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == answer(w.env, call.name, args)) by {
        let f = nth_argument(w, call.args, here);
        lemma_box(w, call, here);
        lemma_each(1, f);
        reveal(term);
        reveal(reply);
        lemma_arguments(w, call.args, here);
        assert(f(0) is Ok);
        if let Ok(of) = each(1, f) {
            assert(f(0) == Ok::<Value, Stop>(of[0]));
            assert(of =~= args);
            let plain = means::Opaque { args: Seq::empty(), ..call };
            let site = Site { run: RunId::Nth(0), way: Seq::empty() };
            let a = Ask { call, args, inputs: Seq::empty(), site: here.site };
            let b = Ask { call: plain, args, inputs: Seq::empty(), site };
            assert(must_agree(a, b));
            assert((w.env.boxes)(a) == (w.env.boxes)(b));
        }
    }
}

} // verus!
