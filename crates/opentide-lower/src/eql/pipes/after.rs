//! What the nodes that skip the first places give: the rows of their input but the first of one
//! order of them, each as it was.
//!
//! Three nodes do it: a `window` that numbers the rows, a `filter` on that number and a `map` that
//! drops it.
//!
//! Only ghost code: a normal build has none of it.
use super::kept::{toward_values, toward_ways};
use super::order::order_toward;
use super::rows::{is_after_toward, skipped};
use crate::eql::Context;
use crate::eql::meaning::pipes::unplaced;
use crate::form::{Agg, Constant, Frame, Op, Predicate, Term, Value as _};
use crate::made::nodes::{
    agg_says, aggregate_json, is_node, lemma_agg, lemma_aggregate_says, lemma_map_says,
    lemma_window_says, says_order,
};
use crate::made::{
    constant_says, each, each_pair, lemma_absent, lemma_there, says, says_plan, says_term,
};
use crate::told::rows::{directions, is_sorted, lemma_map_tells, set_on, within};
use crate::told::windows::{lemma_numbered_on, numbered};
use crate::told::{
    gives, kept, lemma_constant_worth, lemma_filter_tells, lemma_plain_gives, lemma_tests_tell,
    one_meets, plain, tells, tests, worth,
};
use opentide_semantics::algebra::values::lemma_two_to;
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Scope, Stop, Table, Tuple, is_order, taken};
use opentide_semantics::form;
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{names_it, staying};
use opentide_semantics::records::lemma_texts;
use opentide_semantics::test::compare;
use opentide_semantics::value::{
    Order, Record, Text, Value, column, listed, one, over, texts, with,
};
use opentide_semantics::words::Case;
use vstd::prelude::*;

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a plan skips the first `skip` rows of a plan, from an end.
pub(in crate::eql) open(in crate::eql) spec fn skips_toward(
    input: formal::Json,
    j: formal::Json,
    context: Context<'_>,
    latest: bool,
    skip: u32,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(j, p) ==> (p matches means::Plan::Map { input: f, .. }
            && *f matches means::Plan::Filter { input: n, .. } && *n matches means::Plan::Window {
            input: q,
            ..
        } && says_plan(input, *q) && forall|w: World, at: Scope|
            admits(w.module, w.env) ==> #[trigger] gives_after(w, *q, p, at, context, latest, skip))
}

/// What it gives in a world and a scope: its input's stop, or the rows after the first of an
/// order of them. No row before it has the column that numbers them.
pub(in crate::eql) open(in crate::eql) spec fn gives_after(
    w: World,
    input: means::Plan,
    p: means::Plan,
    at: Scope,
    context: Context<'_>,
    latest: bool,
    skip: u32,
) -> bool {
    match table(w, input, at.part(0).part(0).part(0)) {
        Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
        Ok(rows) => unplaced(rows) ==> (table(w, p, at) matches Ok(out) && is_after_toward(
            rows,
            out,
            context,
            latest,
            skip,
        )),
    }
}

/// The rows as an order has them, each with its place.
spec fn numbered_rows(rows: Table, found: Seq<int>, name: Text) -> Table {
    Seq::new(rows.len(), |i: int| numbered(rows[found[i]], name, i))
}

/// How the node that numbers the rows is read.
proof fn lemma_reads_window(
    j: formal::Json,
    input: formal::Json,
    order: formal::Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        is_node(
            j,
            "window"@,
            seq![
                ("input"@, input),
                ("partition"@, formal::Json::List(Seq::empty())),
                ("order"@, order),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![aggregate_json("$place"@, Agg::RowNumber)])),
            ],
        ),
    ensures
        p matches means::Plan::Window { input: q, partition, order: by, before, after, aggs, .. }
            && says_plan(input, *q) && partition.terms.len() == 0 && says_order(order, by)
            && before is None && after is None && aggs.len() == 1 && aggs[0].agg is RowNumber
            && aggs[0].name == "$place"@,
{
    letters!["node" "input" "partition" "order" "frame" "aggs" "reset" "window" "name" "agg"];
    let one = aggregate_json("$place"@, Agg::RowNumber);
    let of = seq![
        ("input"@, input),
        ("partition"@, formal::Json::List(Seq::empty())),
        ("order"@, order),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, formal::Json::List(seq![one])),
    ];
    let all = seq![("node"@, formal::Json::Str("window"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "partition"@) == member(all, "partition"@));
    assert(get(j, "order"@) == member(all, "order"@));
    assert(get(j, "aggs"@) == member(all, "aggs"@));
    assert(get(j, "reset"@) == member(all, "reset"@));
    lemma_window_says(j, p);
    let a = p->Window_aggs[0];
    assert(seq![one][0] == one);
    lemma_aggregate_says(one, a);
    lemma_agg("$place"@, Agg::RowNumber, one, a.agg);
    let own = one->Object_0;
    lemma_there(own, 0);
    assert(own[0] == ("name"@, formal::Json::Str("$place"@)));
}

/// How the node that drops the number is read.
proof fn lemma_reads_map(j: formal::Json, input: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        is_node(
            j,
            "map"@,
            seq![
                ("input"@, input),
                ("set"@, formal::Json::List(Seq::empty())),
                ("drop"@, formal::Json::List(seq![formal::Json::Str("$place"@)])),
            ],
        ),
    ensures
        p matches means::Plan::Map { input: q, set, keep, drop } && says_plan(input, *q)
            && set.len() == 0 && keep is None && drop.names == seq!["$place"@] && drop.like.len()
            == 0,
{
    letters!["node" "input" "set" "keep" "keep_like" "drop" "drop_like" "map"];
    let names = formal::Json::List(seq![formal::Json::Str("$place"@)]);
    let of = seq![("input"@, input), ("set"@, formal::Json::List(Seq::empty())), ("drop"@, names)];
    let all = seq![("node"@, formal::Json::Str("map"@))] + of;
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_absent(all);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "input"@) == member(all, "input"@));
    assert(get(j, "set"@) == member(all, "set"@));
    assert(get(j, "drop"@) == member(all, "drop"@));
    assert(get(j, "keep"@) == member(all, "keep"@));
    assert(get(j, "keep_like"@) == member(all, "keep_like"@));
    assert(get(j, "drop_like"@) == member(all, "drop_like"@));
    lemma_map_says(j, p);
    assert(form::names(names)->0 =~= seq!["$place"@]);
}

/// A row without the column that a node gave it is the row as it was.
proof fn lemma_taken_back(row: Record, name: Text, v: Value, drop: means::Naming)
    requires
        forall|k: int| 0 <= k < row.len() ==> (#[trigger] row[k]).0 != name,
        drop.names == seq![name],
        drop.like.len() == 0,
    ensures
        staying(with(row, name, v), None, drop) == row,
        staying(row, None, drop) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    assert(drop.names[0] == name);
    let all = with(row, name, v);
    if row.len() == 0 {
        assert(all.drop_last() =~= row);
        assert(staying(row, None, drop) =~= row);
        assert(names_it(drop, all.last().0));
        assert(staying(all, None, drop) =~= row);
    } else {
        let (rest, last) = (row.drop_last(), row.last());
        assert forall|k: int| 0 <= k < rest.len() implies (#[trigger] rest[k]).0 != name by {
            assert(rest[k] == row[k]);
        }
        lemma_taken_back(rest, name, v, drop);
        lemma_texts(last.0, name);
        assert(last == row[row.len() - 1]);
        assert(!names_it(drop, last.0));
        assert(rest.push(last) =~= row);
        assert(all.drop_last() =~= if texts(last.0, name) is Before {
            row
        } else {
            with(rest, name, v)
        });
        assert(staying(row, None, drop) == row);
    }
}

/// The number is past `skip`.
proof fn lemma_past(e: Env, own: Map<Text, Text>, case: Case, row: Record, i: int, skip: int)
    ensures
        one_meets(
            e,
            own,
            means::Op::Gt,
            case,
            one(column(Value::Map(with(row, "$place"@, Value::Int(i + 1))), "$place"@)),
            seq![Value::Int(skip)],
        ) == (i >= skip),
{
    let v = Value::Int(i + 1);
    let (name, values) = ("$place"@, seq![Value::Int(skip)]);
    lemma_with(row, name, v, name);
    assert(column(Value::Map(with(row, name, v)), name) == v) by {
        reveal(column);
    }
    lemma_two_to(1074, 0);
    let unit = opentide_semantics::value::two_to(1074);
    assert((i + 1) * unit > skip * unit <==> i + 1 > skip) by (nonlinear_arith)
        requires
            unit >= 1,
    ;
    assert(listed(v)[0] == v);
    let said = compare(e, own, plain(means::Op::Gt, case), v, Value::Int(skip));
    assert(said is True == (i >= skip));
    if i >= skip {
        assert(compare(e, own, plain(means::Op::Gt, case), listed(one(v))[0], values[0]) is True);
    }
}

/// Rows of which those from a place on are kept.
proof fn lemma_kept_from(rows: Table, holds: spec_fn(Record) -> bool, s: int)
    requires
        0 <= s <= rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> holds((#[trigger] rows[i]).row) == (i >= s),
    ensures
        kept(rows, holds) == rows.subrange(s, rows.len() as int),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies holds((#[trigger] rest[i]).row) == (i
            >= s) by {
            assert(rest[i] == rows[i]);
        }
        if s < rows.len() {
            lemma_kept_from(rest, holds, s);
            assert(rows.last() == rows[rows.len() - 1]);
            assert(rest.subrange(s, rest.len() as int).push(rows.last()) =~= rows.subrange(
                s,
                rows.len() as int,
            ));
        } else {
            lemma_kept_from(rest, holds, rest.len() as int);
            assert(rows.last() == rows[rows.len() - 1]);
            assert(rows.subrange(s, s) =~= rest.subrange(rest.len() as int, rest.len() as int));
        }
    } else {
        assert(kept(rows, holds) =~= rows.subrange(s, 0));
    }
}

/// The rows after the first of an order, once their number is dropped.
proof fn lemma_rest(
    rows: Table,
    found: Seq<int>,
    holds: spec_fn(Record) -> bool,
    drop: means::Naming,
    set: Seq<(Text, means::Term)>,
    values: spec_fn(Record) -> Seq<Value>,
    context: Context<'_>,
    latest: bool,
    skip: u32,
)
    requires
        unplaced(rows),
        is_order(found, rows.len()),
        is_sorted(rows, found, toward_ways(context, latest), toward_values(context)),
        set.len() == 0,
        drop.names == seq!["$place"@],
        drop.like.len() == 0,
        forall|row: Record, i: int|
            holds(#[trigger] with(row, "$place"@, Value::Int(i + 1))) == (i >= skip),
    ensures
        is_after_toward(
            rows,
            kept(numbered_rows(rows, found, "$place"@), holds).map_values(
                |t: Tuple| Tuple { row: set_on(t.row, set, None, drop, values(t.row)), ..t },
            ),
            context,
            latest,
            skip,
        ),
{
    let name = "$place"@;
    let all = numbered_rows(rows, found, name);
    let s = skipped(skip, rows.len());
    let len = (rows.len() - s) as nat;
    assert forall|i: int| 0 <= i < all.len() implies holds((#[trigger] all[i]).row) == (i >= s) by {
        assert(all[i].row == with(rows[found[i]].row, name, Value::Int(i + 1)));
    }
    lemma_kept_from(all, holds, s);
    let which = Seq::new(len, |i: int| i);
    assert(is_order(which, len));
    let f = |t: Tuple| Tuple { row: set_on(t.row, set, None, drop, values(t.row)), ..t };
    let out = kept(all, holds).map_values(f);
    let want = Seq::new(len, |i: int| rows[found[s + which[i]]]);
    assert forall|i: int| 0 <= i < len implies out[i] == want[i] by {
        let t = rows[found[s + i]];
        let n = all[s + i];
        assert(kept(all, holds)[i] == n);
        assert(0 <= found[s + i] < rows.len());
        lemma_taken_back(t.row, name, Value::Int(s + i + 1), drop);
        let given = Seq::new(set.len(), |k: int| (set[k].0, values(n.row)[k]));
        assert(given.len() == 0);
        assert(set_on(n.row, set, None, drop, values(n.row)) == t.row);
    }
    assert(out =~= want);
}

/// The node that numbers the rows gives them in an order that goes toward an end, numbered.
proof fn lemma_numbers(
    w: World,
    n: means::Plan,
    q: means::Plan,
    first: Scope,
    context: Context<'_>,
    latest: bool,
)
    requires
        n matches means::Plan::Window { input, partition, order, before, after, aggs, .. } && *input
            == q && partition.terms.len() == 0 && order == means::Choice::Set(
            order_toward(context, latest),
        ) && before is None && after is None && aggs.len() == 1 && aggs[0].agg is RowNumber
            && aggs[0].name == "$place"@,
    ensures
        match table(w, q, first.part(0)) {
            Err(stop) => table(w, n, first) == Err::<Table, Stop>(stop),
            Ok(rows) => table(w, n, first) matches Ok(placed) && exists|found: Seq<int>| #[trigger]
                is_order(found, rows.len()) && is_sorted(
                    rows,
                    found,
                    toward_ways(context, latest),
                    toward_values(context),
                ) && placed =~= numbered_rows(rows, found, "$place"@),
        },
{
    let keys = order_toward(context, latest);
    let values = toward_values(context);
    let any = |row: Record| true;
    assert forall|here: Scope, k: int|
        within(here, first) && any(here.row) && 0 <= k < keys.len() implies #[trigger] gives(
        w,
        keys[k].by,
        here,
        values(here.row)[k],
    ) by {
        lemma_plain_gives(w, keys[k].by, here, values(here.row)[k]);
    }
    lemma_numbered_on(w, n, first, values, any);
    assert(directions(w.env, keys) =~= toward_ways(context, latest));
}

/// Whether a row has a number past `skip`, as a test with this letter case finds.
spec fn is_past(w: World, case: Case, skip: u32) -> spec_fn(Record) -> bool {
    |row: Record|
        one_meets(
            w.env,
            w.module.tokenizers,
            means::Op::Gt,
            case,
            one(column(Value::Map(row), "$place"@)),
            seq![Value::Int(skip as int)],
        )
}

/// The test of the node that skips them says so.
proof fn lemma_passes(w: World, condition: means::Predicate, of: Term, count: Term, skip: u32)
    requires
        tests(condition, of, Op::Gt, seq![count]),
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field("$place"@, None),
        forall|x: means::Term| #[trigger]
            says_term(count.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Int(skip as i64).says(),
                v,
            )),
    ensures
        condition matches means::Predicate::Test(t) && forall|here: Scope| #[trigger]
            tells(w, condition, here, is_past(w, taken(w.env, t.case), skip)(here.row)),
{
    let name = "$place"@;
    let past = seq![Value::Int(skip as int)];
    let holds = is_past(w, taken(w.env, condition->Test_0.case), skip);
    assert forall|here: Scope| #[trigger] tells(w, condition, here, holds(here.row)) by {
        let v = one(column(Value::Map(here.row), name));
        assert(worth(w, of, here, v)) by {
            assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
                w,
                x,
                here,
                v,
            ) by {
                lemma_plain_gives(w, x, here, v);
            }
        }
        lemma_constant_worth(w, Constant::Int(skip as i64), count, here);
        lemma_tests_tell(w, condition, of, Op::Gt, seq![count], here, v, past);
    }
}

/// The three nodes that skip places, in a world and a scope.
proof fn lemma_gives_after(
    w: World,
    p: means::Plan,
    f: means::Plan,
    n: means::Plan,
    q: means::Plan,
    at: Scope,
    of: Term,
    count: Term,
    context: Context<'_>,
    latest: bool,
    skip: u32,
)
    requires
        p matches means::Plan::Map { input, set, keep, drop } && *input == f && set.len() == 0
            && keep is None && drop.names == seq!["$place"@] && drop.like.len() == 0,
        f matches means::Plan::Filter { input, condition } && *input == n && tests(
            condition,
            of,
            Op::Gt,
            seq![count],
        ),
        n matches means::Plan::Window { input, partition, order, before, after, aggs, .. } && *input
            == q && partition.terms.len() == 0 && order == means::Choice::Set(
            order_toward(context, latest),
        ) && before is None && after is None && aggs.len() == 1 && aggs[0].agg is RowNumber
            && aggs[0].name == "$place"@,
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field("$place"@, None),
        forall|x: means::Term| #[trigger]
            says_term(count.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Int(skip as i64).says(),
                v,
            )),
    ensures
        gives_after(w, q, p, at, context, latest, skip),
{
    let values = toward_values(context);
    let name = "$place"@;
    let first = at.part(0).part(0);
    lemma_numbers(w, n, q, first, context, latest);

    let condition = f->Filter_condition;
    let t = condition->Test_0;
    let (own, case) = (w.module.tokenizers, taken(w.env, t.case));
    let holds = is_past(w, case, skip);
    lemma_passes(w, condition, of, count, skip);
    lemma_filter_tells(w, f, at.part(0), holds);
    let none = |row: Record| Seq::<Value>::empty();
    lemma_map_tells(w, p, at, none);
    if let Ok(rows) = table(w, q, first.part(0)) {
        if unplaced(rows) {
            let placed = table(w, n, first)->Ok_0;
            let found = choose|found: Seq<int>| #[trigger]
                is_order(found, rows.len()) && is_sorted(
                    rows,
                    found,
                    toward_ways(context, latest),
                    values,
                ) && placed =~= numbered_rows(rows, found, name);
            assert forall|row: Record, i: int|
                holds(#[trigger] with(row, name, Value::Int(i + 1))) == (i >= skip) by {
                lemma_past(w.env, own, case, row, i, skip as int);
            }
            lemma_rest(rows, found, holds, p->Map_drop, p->Map_set, none, context, latest, skip);
        }
    }
}

/// A `window` that numbers the rows in the order of `order_toward`, a `filter` on the number and a
/// `map` that drops it skip the first rows from an end.
pub(in crate::eql) proof fn lemma_skips_toward(
    j: formal::Json,
    filter: formal::Json,
    window: formal::Json,
    input: formal::Json,
    order: formal::Json,
    after: Predicate,
    of: Term,
    count: Term,
    context: Context<'_>,
    latest: bool,
    skip: u32,
)
    requires
        forall|o: means::Choice<Seq<means::OrderKey>>| #[trigger]
            says_order(order, o) ==> o == means::Choice::Set(order_toward(context, latest)),
        is_node(
            window,
            "window"@,
            seq![
                ("input"@, input),
                ("partition"@, formal::Json::List(Seq::empty())),
                ("order"@, order),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![aggregate_json("$place"@, Agg::RowNumber)])),
            ],
        ),
        forall|p: means::Plan| #[trigger]
            says_plan(filter, p) ==> (p matches means::Plan::Filter { input: q, condition }
                && says_plan(window, *q) && says(after.formal(), condition)),
        forall|c: means::Predicate| #[trigger]
            says(after.formal(), c) ==> tests(c, of, Op::Gt, seq![count]),
        is_node(
            j,
            "map"@,
            seq![
                ("input"@, filter),
                ("set"@, formal::Json::List(Seq::empty())),
                ("drop"@, formal::Json::List(seq![formal::Json::Str("$place"@)])),
            ],
        ),
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field("$place"@, None),
        forall|x: means::Term| #[trigger]
            says_term(count.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Int(skip as i64).says(),
                v,
            )),
    ensures
        skips_toward(input, j, context, latest, skip),
{
    assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies (p matches means::Plan::Map {
        input: f,
        ..
    } && *f matches means::Plan::Filter { input: n, .. } && *n matches means::Plan::Window {
        input: q,
        ..
    } && says_plan(input, *q) && forall|w: World, at: Scope|
        admits(w.module, w.env) ==> #[trigger] gives_after(
            w,
            *q,
            p,
            at,
            context,
            latest,
            skip,
        )) by {
        lemma_reads_map(j, filter, p);
        let f = *p->Map_input;
        assert(says_plan(filter, f));
        let n = *f->Filter_input;
        lemma_reads_window(window, input, order, n);
        let q = *n->Window_input;
        assert forall|w: World, at: Scope| admits(w.module, w.env) implies #[trigger] gives_after(
            w,
            q,
            p,
            at,
            context,
            latest,
            skip,
        ) by {
            lemma_gives_after(w, p, f, n, q, at, of, count, context, latest, skip);
        }
    }
}

} // verus!
