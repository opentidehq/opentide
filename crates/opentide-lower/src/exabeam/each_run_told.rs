//! What the plan inside a `FOREACH` gives for each value: the `map` that marks its
//! rows with the value, and the `apply` that runs it.
//!
//! Only ghost code: a normal build has none of it.
use super::each_told::{
    alone, each_at, each_name, lemma_alone, lemma_flat_in, lemma_flat_map, lemma_hidden, member_of,
    param_name,
};
use super::given::{How, May, all_in_order, given, gives_so, is_read, rows_of, setting, then};
use super::results::{self, Row, Setting};
use crate::form::{From, Value as _};
use crate::made::nodes::{
    by_whom, is_node, lemma_apply_says, lemma_count, lemma_map_says, lemma_set,
};
use crate::made::{lemma_absent, lemma_there, says_plan, says_term};
use crate::told::applied::{
    beside, is_run_for, is_run_of, lemma_apply_among_tells, lemma_column_there, lemma_keys,
    lemma_less_map, lemma_over_in_order, lemma_over_map, lemma_with_in_order, lemma_with_map, less,
    passed_in,
};
use crate::told::fields::lemma_param_gives;
use crate::told::rows::{lemma_map_tells, set_on, within};
use crate::told::{gives, lemma_plain_gives};
use crate::words::{JoinKind, PastApply};
use opentide_semantics::env::{Env, Scope, Table, Tuple, as_map};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::nodes::{merged, staying};
use opentide_semantics::value::{
    Record, Text, Value, column, holds, in_order, lemma_one_is_settled, one, over, value_at, with,
};
use opentide_semantics::{json as formal, module as means};
use vstd::prelude::*;

verus! {

// ---- The plan inside, for each value
/// Whether some rows all have this value in its column.
pub open spec fn holds_value(rows: Seq<Row>, v: Value) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> as_map((#[trigger] rows[i]).row).contains_pair(each_name(), v)
}

/// Rows that may come of a plan, and that are the value's own in its column.
pub open spec fn marking(own: May) -> May {
    |s: Setting, out: Seq<Row>|
        exists|t: Seq<Row>| #[trigger]
            own(s, t) && results::same_rows(out, t) && (s.each matches Some((_, v)) && holds_value(
                out,
                v,
            ))
}

/// The name of the column of the value, set anew.
proof fn lemma_set_each(row: Record, set: Seq<(Text, means::Term)>, drop: means::Naming, v: Value)
    requires
        in_order(row),
        set.len() == 1,
        set[0].0 == each_name(),
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        in_order(set_on(row, set, None, drop, seq![v])),
        as_map(set_on(row, set, None, drop, seq![v])) == as_map(row).insert(each_name(), v),
{
    lemma_stays_whole(row, drop);
    let columns = Seq::new(set.len(), |k: int| (set[k].0, seq![v][k]));
    assert(columns =~= alone(v));
    reveal_with_fuel(over, 2);
    assert(alone(v).drop_last() =~= Seq::empty());
    assert(over(row, alone(v)) == with(row, each_name(), v));
    lemma_with_in_order(row, each_name(), v);
    lemma_with_map(row, each_name(), v);
}

/// A `map` that keeps every column and drops none leaves a row as it is.
proof fn lemma_stays_whole(row: Record, drop: means::Naming)
    requires
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        staying(row, None, drop) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_stays_whole(row.drop_last(), drop);
        assert(!drop.names.contains(row.last().0));
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

/// A `map` that sets the column of the value to the parameter gives the rows of its
/// input, each with that value there.
pub proof fn lemma_marked_plan(
    input: formal::Json,
    node: formal::Json,
    term: formal::Json,
    how: How,
    own: May,
)
    requires
        how.each is Some,
        given(input, how, Seq::empty(), own),
        is_node(
            node,
            "map"@,
            seq![
                ("input"@, input),
                (
                    "set"@,
                    formal::Json::List(
                        seq![formal::Json::List(seq![formal::Json::Str(each_name()), term])],
                    ),
                ),
            ],
        ),
        forall|x: means::Term| #[trigger] says_term(term, x) ==> x == means::Term::Param(param_name()),
    ensures
        given(node, how, Seq::empty(), marking(own)),
{
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        Seq::empty(),
        marking(own),
    ) by {
        let set_json = formal::Json::List(
            seq![formal::Json::List(seq![formal::Json::Str(each_name()), term])],
        );
        lemma_map_names(input, set_json, node, p);
        let q = *p->Map_input;
        let set = p->Map_set;
        let drop = p->Map_drop;
        assert(set_json->List_0[0] == formal::Json::List(
            seq![formal::Json::Str(each_name()), term],
        ));
        assert(set[0].0 == each_name() && says_term(term, set[0].1));
        assert(is_read(how, w, at.part(0)));
        assert(gives_so(q, how, w, at.part(0), Seq::empty(), own));
        let rows = table(w, q, at.part(0))->Ok_0;
        let s = setting(how, w, at);
        assert(setting(how, w, at.part(0)) == s);
        let before = rows_of(w.env, Seq::empty(), rows);
        assert(own(s, before));
        let v = at.params[param_name()];
        let values = |row: Record| seq![v];
        assert forall|here: Scope, i: int|
            within(here, at) && 0 <= i < set.len() implies #[trigger] gives(
            w,
            set[i].1,
            here,
            values(here.row)[i],
        ) by {
            assert(here.params.contains_pair(param_name(), v));
            lemma_param_gives(w, param_name(), here, v);
        }
        lemma_map_tells(w, p, at, values);
        let out = table(w, p, at)->Ok_0;
        let made = rows_of(w.env, Seq::empty(), out);
        assert forall|i: int| 0 <= i < out.len() implies in_order((#[trigger] out[i]).row) && as_map(
            out[i].row,
        ) == as_map(rows[i].row).insert(each_name(), v) by {
            assert(in_order(rows[i].row));
            lemma_set_each(rows[i].row, set, drop, v);
            assert(out[i].row == set_on(rows[i].row, set, None, drop, values(rows[i].row)));
        }
        assert forall|i: int| 0 <= i < made.len() implies results::same_row(
            #[trigger] made[i],
            before[i],
        ) by {
            assert(made[i].row == out[i].row && before[i].row == rows[i].row);
            assert(made[i].place =~= before[i].place);
            lemma_hidden();
        }
        assert forall|i: int| 0 <= i < made.len() implies as_map(
            (#[trigger] made[i]).row,
        ).contains_pair(each_name(), v) by {
            assert(made[i].row == out[i].row);
        }
        assert(results::same_rows(made, before));
        assert(holds_value(made, v));
        assert(marking(own)(s, made));
        assert(all_in_order(out));
    }
}

/// What a `map` that only sets one column is read as.
proof fn lemma_map_names(input: formal::Json, set: formal::Json, j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(j, "map"@, seq![("input"@, input), ("set"@, set)]),
    ensures
        p matches means::Plan::Map { input: q, set: made, keep, drop } && says_plan(input, *q) && (
        set matches formal::Json::List(all) && all.len() == made.len() && forall|i: int|
            0 <= i < all.len() ==> (#[trigger] all[i] matches formal::Json::List(two) && two.len()
                == 2 && two[0] == formal::Json::Str(made[i].0) && says_term(two[1], made[i].1)))
            && keep is None && drop.names.len() == 0 && drop.like.len() == 0,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    reveal_strlit("map");
    assert("node"@ != "keep"@ && "node"@ != "drop"@) by {
        assert("node"@[0] != "keep"@[0]);
        assert("node"@[0] != "drop"@[0]);
    }
    let all = seq![("node"@, formal::Json::Str("map"@)), ("input"@, input), ("set"@, set)];
    assert(seq![("node"@, formal::Json::Str("map"@))] + seq![("input"@, input), ("set"@, set)]
        =~= all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_absent(all);
    assert(member_of(j, "node"@, all));
    assert(member_of(j, "input"@, all));
    assert(member_of(j, "set"@, all));
    assert(member_of(j, "keep"@, all));
    assert(member_of(j, "keep_like"@, all));
    assert(member_of(j, "drop"@, all));
    assert(member_of(j, "drop_like"@, all));
    lemma_map_says(j, p);
}

// ---- One run after the other
/// Whether rows are those of a run of the plan inside, beside the value that it is
/// for.
pub open spec fn is_marked(v: Value, marked: Seq<Row>, found: Seq<Row>) -> bool {
    &&& results::same_rows(marked, found)
    &&& !(v is Missing) && one(v) == v ==> forall|i: int|
        0 <= i < found.len() && as_map((#[trigger] found[i]).row).contains_pair(each_name(), v)
            ==> each_at(marked[i].row) == v
}

/// Whether these are the runs of the plan inside for some of the rows listed, and what
/// each gives.
pub open spec fn is_run(
    s: Setting,
    field: Text,
    own: May,
    listed: Seq<Row>,
    runs: Seq<int>,
    found: Seq<Seq<Row>>,
    marked: Seq<Seq<Row>>,
) -> bool {
    &&& is_run_for(runs, listed.len(), Some(results::most_values()))
    &&& found.len() == runs.len()
    &&& marked.len() == runs.len()
    &&& forall|n: int|
        0 <= n < runs.len() ==> own(
            Setting { each: Some((field, each_at(listed[#[trigger] runs[n]].row))), ..s },
            found[n],
        ) && is_marked(each_at(listed[runs[n]].row), marked[n], found[n])
}

/// The step that runs the plan inside for each value listed.
pub open spec fn running(field: Text, own: May) -> spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool {
    |s: Setting, listed: Seq<Row>, out: Seq<Row>|
        exists|runs: Seq<int>, found: Seq<Seq<Row>>, marked: Seq<Seq<Row>>|
            #![trigger is_run(s, field, own, listed, runs, found, marked)]
            is_run(s, field, own, listed, runs, found, marked) && out == marked.flatten()
}

/// The numbers that it runs for are rows that there are.
pub proof fn lemma_in_range(runs: Seq<int>, many: nat, most: Option<nat>)
    requires
        is_run_for(runs, many, most),
    ensures
        forall|n: int| 0 <= n < runs.len() ==> 0 <= #[trigger] runs[n] < many,
        forall|n: int, m: int| 0 <= n < m < runs.len() ==> #[trigger] runs[n] != #[trigger] runs[m],
{
}

/// The rows of a run beside the value alone keep their columns, and have the value
/// where they have it.
proof fn lemma_beside(e: Env, v: Value, of: Tuple, found: Table)
    requires
        of.row == alone(v),
        all_in_order(found),
    ensures
        all_in_order(beside(of, found)),
        is_marked(
            v,
            rows_of(e, Seq::empty(), beside(of, found)),
            rows_of(e, Seq::empty(), found),
        ),
{
    let out = beside(of, found);
    let made = rows_of(e, Seq::empty(), out);
    let from = rows_of(e, Seq::empty(), found);
    assert forall|i: int| 0 <= i < found.len() implies in_order((#[trigger] out[i]).row) by {
        assert(in_order(found[i].row));
        lemma_merged_alone(v, found[i].row);
    }
    assert forall|i: int| 0 <= i < made.len() implies results::same_row(#[trigger] made[i], from[i]) by {
        assert(in_order(found[i].row));
        lemma_merged_alone(v, found[i].row);
        assert(made[i].row == merged(alone(v), found[i].row) && from[i].row == found[i].row);
        assert(made[i].place =~= from[i].place);
    }
    if !(v is Missing) && one(v) == v {
        assert forall|i: int|
            0 <= i < from.len() && as_map((#[trigger] from[i]).row).contains_pair(
                each_name(),
                v,
            ) implies each_at(made[i].row) == v by {
            assert(in_order(found[i].row));
            lemma_merged_alone(v, found[i].row);
            assert(made[i].row == merged(alone(v), found[i].row) && from[i].row == found[i].row);
        }
    }
}

/// The same of one row.
proof fn lemma_merged_alone(v: Value, r: Record)
    requires
        in_order(r),
    ensures
        in_order(merged(alone(v), r)),
        forall|name: Text|
            !results::hidden(name) ==> #[trigger] results::same_at(merged(alone(v), r), r, name),
        !(v is Missing) && as_map(r).contains_pair(each_name(), v) ==> each_at(merged(alone(v), r))
            == one(v),
{
    let a = alone(v);
    lemma_alone(v);
    lemma_hidden();
    let wins = |c: (Text, Value)| !(value_at(r, c.0) is Missing) || !holds(a, c.0);
    let gone = |n: Text| !(!(value_at(r, n) is Missing) || !holds(a, n));
    let kept = r.filter(wins);
    assert(wins =~= (|c: (Text, Value)| !gone(c.0)));
    assert(kept == less(r, gone));
    assert(merged(a, r) == over(a, kept));
    lemma_over_in_order(a, kept);
    lemma_over_map(a, kept);
    lemma_less_map(r, gone);
    let out = merged(a, r);
    assert forall|name: Text| name != each_name() implies !#[trigger] gone(name) by {
        lemma_keys(a, name);
    }
    assert forall|name: Text| !results::hidden(name) implies #[trigger] results::same_at(
        out,
        r,
        name,
    ) by {
        assert(name != each_name());
        assert(!gone(name));
        assert(as_map(kept).contains_key(name) == as_map(r).contains_key(name));
    }
    if !(v is Missing) && as_map(r).contains_pair(each_name(), v) {
        lemma_keys(r, each_name());
        assert(!gone(each_name()));
        assert(as_map(kept).contains_key(each_name()));
        assert(as_map(kept)[each_name()] == v);
        assert(as_map(out).contains_key(each_name()) && as_map(out)[each_name()] == v);
        lemma_column_there(out, each_name());
    }
}

/// Whether a row listed is a value alone, and that value no list.
pub open spec fn is_listed(row: Record) -> bool {
    row == alone(each_at(row)) && !(each_at(row) is List)
}

/// What an `apply` of the plan inside over the values is read as.
proof fn lemma_apply_names(
    input: formal::Json,
    param: formal::Json,
    inner: formal::Json,
    j: formal::Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        is_node(j, "apply"@, apply_members(input, param, inner)),
    ensures
        p matches means::Plan::Apply { input: q, params, plan, left, max, past } && says_plan(
            input,
            *q,
        ) && says_plan(inner, *plan) && params.len() == 1 && params[0].0 == param_name()
            && says_term(param, params[0].1) && !left && max == Some(
            means::Choice::Set(results::most_values()),
        ) && past == Some(means::Choice::Set(PastApply::Cut)),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("params");
    reveal_strlit("plan");
    reveal_strlit("kind");
    reveal_strlit("max");
    reveal_strlit("past");
    reveal_strlit("apply");
    reveal_strlit("inner");
    reveal_strlit("left");
    reveal_strlit("right");
    reveal_strlit("full");
    reveal_strlit("semi");
    reveal_strlit("anti");
    assert("node"@ != "plan"@ && "node"@ != "kind"@ && "node"@ != "past"@) by {
        assert("node"@[0] != "plan"@[0]);
        assert("node"@[0] != "kind"@[0]);
        assert("node"@[0] != "past"@[0]);
    }
    assert("plan"@ != "kind"@ && "plan"@ != "past"@ && "kind"@ != "past"@) by {
        assert("plan"@[0] != "kind"@[0]);
        assert("plan"@[1] != "past"@[1]);
        assert("kind"@[0] != "past"@[0]);
    }
    let all = seq![("node"@, formal::Json::Str("apply"@))] + apply_members(input, param, inner);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_there(all, 6);
    assert(member_of(j, "node"@, all));
    assert(member_of(j, "input"@, all));
    assert(member_of(j, "params"@, all));
    assert(member_of(j, "plan"@, all));
    assert(member_of(j, "kind"@, all));
    assert(member_of(j, "max"@, all));
    assert(member_of(j, "past"@, all));
    lemma_apply_says(j, p);
    if let means::Plan::Apply { params, left, max, past, .. } = p {
        let kind = JoinKind::Inner.formal();
        assert forall|u: JoinKind| #[trigger]
            opentide_semantics::words::Word::word(u) == opentide_semantics::words::Word::word(
                JoinKind::Inner,
            ) implies u == JoinKind::Inner by {
            assert("inner"@[0] != "left"@[0]);
            assert("inner"@[0] != "right"@[0]);
            assert("inner"@[0] != "full"@[0]);
            assert("inner"@[0] != "semi"@[0]);
            assert("inner"@[0] != "anti"@[0]);
        }
        opentide_semantics::alike::lemma_word(JoinKind::Inner, kind);
        lemma_count(100_000u32, max->0);
        assert(100_000u32.formal() == formal::Json::Int(100_000));
        lemma_set::<PastApply>(PastApply::Cut, past->0);
    }
    assert(apply_members(input, param, inner)[1].1->List_0[0] == formal::Json::List(
        seq![formal::Json::Str(param_name()), param],
    ));
}

/// The members of the `apply` of a `FOREACH`.
pub open spec fn apply_members(
    input: formal::Json,
    param: formal::Json,
    inner: formal::Json,
) -> Seq<(Text, formal::Json)> {
    seq![
        ("input"@, input),
        (
            "params"@,
            formal::Json::List(
                seq![formal::Json::List(seq![formal::Json::Str(param_name()), param])],
            ),
        ),
        ("plan"@, inner),
        ("kind"@, JoinKind::Inner.formal()),
        ("max"@, by_whom(formal::Json::Int(100_000), From::Engine)),
        ("past"@, PastApply::Cut.formal()),
    ]
}

/// The `apply` of a `FOREACH` puts what the plan inside gives for each value listed one
/// after the other.
pub proof fn lemma_run(
    input: formal::Json,
    inner: formal::Json,
    node: formal::Json,
    param: formal::Json,
    how: How,
    may: May,
    own: May,
    field: Text,
)
    requires
        how.each is None,
        given(input, how, Seq::empty(), may),
        given(inner, How { each: Some(field), ..how }, Seq::empty(), own),
        is_node(node, "apply"@, apply_members(input, param, inner)),
        forall|x: means::Term| #[trigger]
            says_term(param, x) ==> x == means::Term::Field(each_name(), None),
        forall|s: Setting, rows: Seq<Row>, i: int|
            #![trigger may(s, rows), rows[i]]
            may(s, rows) && 0 <= i < rows.len() ==> is_listed(rows[i].row),
    ensures
        given(node, how, Seq::empty(), then(may, running(field, own))),
{
    let after = then(may, running(field, own));
    let inner_how = How { each: Some(field), ..how };
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        Seq::empty(),
        after,
    ) by {
        lemma_apply_names(input, param, inner, node, p);
        let q = *p->Apply_input;
        let plan = *p->Apply_plan;
        let params = p->Apply_params;
        assert(is_read(how, w, at.part(0)));
        assert(gives_so(q, how, w, at.part(0), Seq::empty(), may));
        let rows = table(w, q, at.part(0))->Ok_0;
        let s = setting(how, w, at);
        assert(setting(how, w, at.part(0)) == s);
        let listed = rows_of(w.env, Seq::empty(), rows);
        assert(may(s, listed));
        let values = |row: Record| seq![each_at(row)];
        let among = |row: Record| !(each_at(row) is List);
        let so = |row: Record, found: Table|
            all_in_order(found) && own(
                Setting { each: Some((field, each_at(row))), ..s },
                rows_of(w.env, Seq::empty(), found),
            );
        assert forall|i: int| 0 <= i < rows.len() implies among((#[trigger] rows[i]).row) && rows[i].row
            == alone(each_at(rows[i].row)) by {
            assert(listed[i].row == rows[i].row);
            assert(is_listed(listed[i].row));
        }
        assert forall|here: Scope, i: int|
            within(here, at) && 0 <= i < params.len() implies #[trigger] gives(
            w,
            params[i].1,
            here,
            values(here.row)[i],
        ) by {
            assert(says_term(param, params[0].1));
            lemma_plain_gives(w, params[0].1, here, each_at(here.row));
        }
        assert forall|here: Scope, row: Record| #[trigger]
            is_run_of(here, at, passed_in(params, values(row))) && among(row) implies (table(
            w,
            plan,
            here,
        ) matches Ok(found) && so(row, found)) by {
            let v = each_at(row);
            let passed = passed_in(params, values(row));
            let columns = Seq::new(params.len(), |i: int| (params[i].0, values(row)[i]));
            let set = seq![(param_name(), v)];
            assert(columns =~= set);
            reveal_with_fuel(over, 2);
            assert(set.drop_last() =~= Seq::empty());
            assert(passed =~= set);
            assert(as_map(set) == as_map(set.drop_last()).insert(param_name(), v));
            assert(here.params.contains_key(param_name()) && here.params[param_name()] == v);
            lemma_one_is_settled(column(Value::Map(row), each_name()));
            assert(one(v) == v);
            assert(is_read(inner_how, w, here));
            assert(gives_so(plan, inner_how, w, here, Seq::empty(), own));
            assert(setting(inner_how, w, here) == Setting { each: Some((field, v)), ..s });
        }
        lemma_apply_among_tells(w, p, at, values, among, so);
        let out = table(w, p, at)->Ok_0;
        let max = Some(results::most_values());
        let (runs, tables) = choose|runs: Seq<int>, tables: Seq<Table>|
            #![trigger runs.len(), tables.len()]
            {
                &&& is_run_for(runs, rows.len(), max)
                &&& tables.len() == runs.len()
                &&& forall|n: int|
                    0 <= n < runs.len() ==> so(rows[runs[n]].row, #[trigger] tables[n])
                &&& out == Seq::new(runs.len(), |n: int| beside(rows[runs[n]], tables[n])).flatten()
            };
        lemma_in_range(runs, rows.len(), max);
        let row_of = |t: Tuple|
            Row { row: t.row, place: super::given::place_of(w.env, Seq::empty(), t.row) };
        let parts = Seq::new(runs.len(), |n: int| beside(rows[runs[n]], tables[n]));
        let marked = parts.map_values(|x: Table| x.map_values(row_of));
        let found = tables.map_values(|x: Table| rows_of(w.env, Seq::empty(), x));
        assert forall|n: int| 0 <= n < runs.len() implies own(
            Setting { each: Some((field, each_at(listed[#[trigger] runs[n]].row))), ..s },
            found[n],
        ) && is_marked(each_at(listed[runs[n]].row), marked[n], found[n]) && all_in_order(
            parts[n],
        ) by {
            let i = runs[n];
            assert(listed[i].row == rows[i].row);
            assert(so(rows[runs[n]].row, tables[n]));
            lemma_beside(w.env, each_at(rows[i].row), rows[i], tables[n]);
            assert(marked[n] =~= rows_of(w.env, Seq::empty(), parts[n]));
        }
        assert(is_run(s, field, own, listed, runs, found, marked));
        lemma_flat_map(parts, row_of);
        assert(rows_of(w.env, Seq::empty(), out) =~= out.map_values(row_of));
        assert(running(field, own)(s, listed, marked.flatten()));
        assert forall|i: int| 0 <= i < out.len() implies in_order((#[trigger] out[i]).row) by {
            let (n, j) = lemma_flat_in(parts, i);
            assert(own(
                Setting { each: Some((field, each_at(listed[runs[n]].row))), ..s },
                found[n],
            ));
            assert(all_in_order(parts[n]));
        }
        assert(all_in_order(out));
        assert(after(s, rows_of(w.env, Seq::empty(), out)));
    }
}

} // verus!
