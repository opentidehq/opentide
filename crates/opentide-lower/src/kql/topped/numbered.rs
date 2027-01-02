//! A `sort` whose order something reads (#5243): its rows, each with its place.
//!
//! The lowering sets the keys as columns as `top` does, numbers the rows by them in a `window`
//! and drops the keys. The number stands in a column that no query can write
//! ([`place`]), and what comes after goes by it ([`super::super::ordered`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, as_map, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, in_order, over, with};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::super::Kql;
use super::super::cut::orders_by;
use super::super::frame::{had_room, walks_terms};
use super::super::meaning::tables::rows::in_order_of;
use super::super::meaning::tables::{has_keys, in_keys_order, on_row, sorted, sorts_of, ways_of};
use super::super::meaning::{Asked, Tabled};
use super::super::ordered::{are_put, goes_up, lemma_placed, place, placed, put, with_places};
use super::super::scalar::Row;
use super::super::sorted::by_ways;
use super::super::staged::{
    at_work, bare, bare_rows, carries, fits_row, gives, gives_so, runs, sees, stands as holds_here,
    stood,
};
use super::super::tree::{Does, Expr, Sort, Stage};
use super::super::types::{Table, Type};
use super::{
    can_order, cells, covers_keys, gives_key, gives_keys, has_cells, has_no_order, has_none,
    is_key, is_keyed, is_with_keys, key_name, key_names, keys_at, keys_come, keys_of,
    lemma_gives_key, lemma_keys_set, lemma_only_goes, lemma_top_goes_on, lemma_top_rows,
    lemma_with_keys, names_order, own_keys, sets_keys, terms_of,
};
use crate::cql::flow::maps::{lemma_drops, lemma_sets};
use crate::form::{Agg, Frame, Order, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, is_node, lemma_agg, lemma_aggregate_says, lemma_order_key, lemma_set,
    lemma_window_says,
};
use crate::made::{each, each_pair, lemma_absent, lemma_there, says_plan, says_term};
use crate::told::applied::{
    lemma_filter_in_order, lemma_less_map, lemma_same_columns, lemma_with_in_order, lemma_with_map,
    less,
};
use crate::told::gives as term_gives;
use crate::told::rows::{directions, is_sorted, lemma_map_each, lemma_map_tells, set_on, within};
use crate::told::windows::{lemma_numbered_on, numbered};
use opentide_semantics::canonical::{get, member};
use opentide_semantics::meaning::term;

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether the proof covers a `sort` of this table whose order is read.
pub(in crate::kql) open spec fn covers_placed(q: Asked, t: Tabled, by: Seq<Sort>) -> bool {
    &&& has_keys(by)
    &&& exists|row: Record| #[trigger]
        fits_row(q, t, row) && covers_keys(on_row(q, t, row), keys_of(by))
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && super::super::staged::all_fit(q, t, rows) && 0 <= i < rows.len()
            ==> can_order(q, t, keys_of(by), #[trigger] rows[i]) && !as_map(rows[i]).contains_key(
            place(),
        )
}

// ------------------------------------------------------------------ the tables
/// Whether a table is another whose rows have their place by the columns of its order.
pub(in crate::kql) open spec fn is_numbered(from: Table, to: Table) -> bool {
    &&& to == (Table { plan: to.plan, ..from })
    &&& exists|order: Order| #[trigger]
        orders_by(from.order@, order) && is_node(
            to.plan.formal(),
            "window"@,
            seq![
                ("input"@, from.plan.formal()),
                ("partition"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![aggregate_json(place(), Agg::RowNumber)])),
            ],
        )
}

/// How the node that numbers the rows is read.
proof fn lemma_reads_window(
    j: formal::Json,
    input: formal::Json,
    order: formal::Json,
    p: means_as::Plan,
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
                ("aggs"@, formal::Json::List(seq![aggregate_json(place(), Agg::RowNumber)])),
            ],
        ),
    ensures
        p matches means_as::Plan::Window { input: q, partition, order: by, before, after, aggs, .. }
            && says_plan(input, *q) && partition.terms.len() == 0 && crate::made::nodes::says_order(
            order,
            by,
        ) && before is None && after is None && aggs.len() == 1 && aggs[0].agg is RowNumber
            && aggs[0].name == place(),
{
    letters!["node" "input" "partition" "order" "frame" "aggs" "reset" "window" "name" "agg"];
    let one = aggregate_json(place(), Agg::RowNumber);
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
    lemma_agg(place(), Agg::RowNumber, one, a.agg);
    let own = one->Object_0;
    lemma_there(own, 0);
    assert(own[0] == ("name"@, formal::Json::Str(place())));
}

// ------------------------------------------------------------------ one row
/// The place is no key's column.
proof fn lemma_place_apart(j: int)
    ensures
        key_name(j) != place(),
{
    reveal_strlit("order::");
    reveal_strlit("place::1");
    assert(key_name(j)[0] == 'o');
    assert(place()[0] == 'p');
}

/// A row with its keys and its place, once the keys are gone.
proof fn lemma_keys_go(row: Record, vs: Seq<Value>, n: int)
    requires
        in_order(row),
        has_none(row, vs.len()),
    ensures
        less(with(over(row, cells(vs)), place(), Value::Int(n)), is_key(vs.len())) == put(row, n),
        in_order(put(row, n)),
{
    let gone = is_key(vs.len());
    let more = over(row, cells(vs));
    let all = with(more, place(), Value::Int(n));
    lemma_with_keys(row, vs);
    lemma_with_in_order(more, place(), Value::Int(n));
    lemma_with_map(more, place(), Value::Int(n));
    lemma_with_in_order(row, place(), Value::Int(n));
    lemma_with_map(row, place(), Value::Int(n));
    lemma_less_map(more, gone);
    lemma_less_map(all, gone);
    lemma_filter_in_order(all, |c: (Text, Value)| !gone(c.0));
    assert(!gone(place())) by {
        if gone(place()) {
            let j = choose|j: int|
                0 <= j < key_names(vs.len()).len() && key_names(vs.len())[j] == place();
            lemma_place_apart(j);
        }
    }
    assert(as_map(less(all, gone)) =~= as_map(put(row, n))) by {
        assert forall|m: Text|
            as_map(less(all, gone)).contains_key(m) == #[trigger] as_map(put(row, n)).contains_key(
                m,
            ) by {
            assert(as_map(less(more, gone)).contains_key(m) == as_map(row).contains_key(m));
        }
        assert forall|m: Text| #[trigger] as_map(less(all, gone)).contains_key(m) implies as_map(
            less(all, gone),
        )[m] == as_map(put(row, n))[m] by {
            if m != place() {
                assert(as_map(less(more, gone)).contains_key(m));
                assert(as_map(less(more, gone))[m] == as_map(more)[m]);
            }
        }
    }
    lemma_same_columns(less(all, gone), put(row, n));
}

// ------------------------------------------------------------------ one place
/// Whether three plans are the keys' columns, the places by them, and the columns gone.
spec fn is_placed(
    q: Asked,
    t: Tabled,
    es: Seq<Expr>,
    ways: Seq<(bool, bool)>,
    w: World,
    p: means_as::Plan,
) -> bool {
    p matches means_as::Plan::Map { input: k, set: none, keep, drop } && {
        &&& none.len() == 0 && keep is None
        &&& drop.names == key_names(es.len()) && drop.like.len() == 0
        &&& *k matches means_as::Plan::Window {
            input: m,
            partition,
            order,
            before,
            after,
            aggs,
            ..
        } && {
            &&& partition.terms.len() == 0
            &&& before is None && after is None
            &&& aggs.len() == 1 && aggs[0].agg is RowNumber && aggs[0].name == place()
            &&& order matches means_as::Choice::Set(keys) && {
                &&& keys.len() == es.len()
                &&& forall|j: int|
                    0 <= j < keys.len() ==> (#[trigger] keys[j]).by == means_as::Term::Field(
                        key_name(j),
                        None,
                    )
                &&& directions(w.env, keys) == by_ways(ways)
            }
            &&& *m matches means_as::Plan::Map { set, keep, drop, .. } && {
                &&& gives_keys(w, set, q, t, es)
                &&& keep is None
                &&& drop.names.len() == 0 && drop.like.len() == 0
            }
        }
    }
}

/// The plan that the three read.
spec fn placed_input(p: means_as::Plan) -> means_as::Plan {
    *(*(*p->Map_input)->Window_input)->Map_input
}

/// The rows in this order, each with its place.
spec fn in_places(rows: Tuples, turn: Seq<int>) -> Tuples {
    Seq::new(rows.len(), |i: int| Tuple { row: put(rows[turn[i]].row, i + 1), ..rows[turn[i]] })
}

/// The last `map` takes the keys away again, and leaves the places.
#[verifier::spinoff_prover]
proof fn lemma_only_places(
    w: World,
    p: means_as::Plan,
    at: Scope,
    rows: Tuples,
    all: Seq<Seq<Value>>,
    out: Tuples,
    turn: Seq<int>,
    m: nat,
)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& table(w, *input, at.part(0)) == Ok::<Tuples, Stop>(
                Seq::new(out.len(), |i: int| numbered(out[turn[i]], place(), i)),
            )
            &&& set.len() == 0
            &&& keep is None
            &&& drop.names == key_names(m) && drop.like.len() == 0
        },
        has_cells(rows, all, out),
        is_order(turn, rows.len()),
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).len() == m,
        forall|i: int|
            0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row) && has_none(rows[i].row, m),
    ensures
        table(w, p, at) == Ok::<Tuples, Stop>(in_places(rows, turn)),
{
    let none = |row: Record| Seq::<Value>::empty();
    lemma_map_tells(w, p, at, none);
    if let means_as::Plan::Map { set, keep, drop, .. } = p {
        let some = Seq::new(out.len(), |i: int| numbered(out[turn[i]], place(), i));
        let left = some.map_values(
            |t: Tuple| Tuple { row: set_on(t.row, set, keep, drop, none(t.row)), ..t },
        );
        assert forall|i: int| 0 <= i < some.len() implies #[trigger] left[i] == in_places(
            rows,
            turn,
        )[i] by {
            let k = turn[i];
            assert(0 <= k < rows.len());
            let row = rows[k].row;
            assert(all[k].len() == m);
            assert(out[k].row == over(row, cells(all[k])));
            let here = some[i].row;
            assert(here == with(over(row, cells(all[k])), place(), Value::Int(i + 1)));
            lemma_keys_go(row, all[k], i + 1);
            lemma_only_goes(here, drop, m);
            assert(set_on(here, set, keep, drop, none(here)) == put(row, i + 1)) by {
                assert(Seq::new(set.len(), |j: int| (set[j].0, none(here)[j])) =~= Seq::empty());
            }
        }
        assert(left =~= in_places(rows, turn));
    }
}

/// Such plans give the rows of the sort with their places, at one place of the module.
#[verifier::spinoff_prover]
proof fn lemma_placed_here(q: Asked, t: Tabled, s: Stage, w: World, p: means_as::Plan, at: Scope)
    requires
        s.is matches Does::Sort(by) && covers_placed(q, t, by@),
        is_placed(q, t, keys_of(sorts_of(s)), ways_of(sorts_of(s)), w, p),
        gives_so(q, t, w, placed_input(p), at.part(0).part(0).part(0)),
        stood(with_places(in_keys_order(q, t, s)), at),
    ensures
        gives_so(q, with_places(in_keys_order(q, t, s)), w, p, at),
{
    let k = *p->Map_input;
    let m = *k->Window_input;
    let i = *m->Map_input;
    let es = keys_of(sorts_of(s));
    let sorted_t = in_keys_order(q, t, s);
    let u = with_places(sorted_t);
    let (at_k, at_m) = (at.part(0), at.part(0).part(0));
    if let Ok(rows) = table(w, i, at_m.part(0)) {
        assert forall|j: int| 0 <= j < rows.len() implies can_order(
            q,
            t,
            es,
            (#[trigger] rows[j]).row,
        ) && fits_row(q, t, rows[j].row) by {
            assert(bare_rows(rows)[j] == rows[j].row);
        }
    }
    lemma_keys_set(q, t, es, w, m, at_m);
    let own = own_keys(es.len());
    assert forall|here: Scope, j: int|
        within(here, at_k) && 0 <= j < k->Window_order->Set_0.len() implies #[trigger] term_gives(
        w,
        k->Window_order->Set_0[j].by,
        here,
        own(here.row)[j],
    ) by {
        reveal(term);
        reveal(term_gives);
    }
    lemma_numbered_on(w, k, at_k, own, |row: Record| true);
    match table(w, i, at_m.part(0)) {
        Err(stop) => {
            lemma_map_each(w, p, at);
            let g = Err::<Seq<Record>, Stop>(stop);
            assert((t.may)(g));
            assert((sorted_t.may)(g));
            assert((u.may)(g));
        },
        Ok(rows) => {
            let out = table(w, m, at_m)->Ok_0;
            let all = choose|all: Seq<Seq<Value>>| #[trigger]
                has_cells(rows, all, out) && keys_at(q, t, es, rows, all);
            let keys = k->Window_order->Set_0;
            let turn = choose|turn: Seq<int>| #[trigger]
                is_order(turn, out.len()) && is_sorted(out, turn, directions(w.env, keys), own)
                    && table(w, k, at_k)->Ok_0 == Seq::new(
                    out.len(),
                    |i: int| numbered(out[turn[i]], k->Window_aggs[0].name, i),
                );
            assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).len()
                == es.len() by {
                assert(keys_come(q, t, es, rows[i].row, all[i]));
            }
            lemma_only_places(w, p, at, rows, all, out, turn, es.len());
            lemma_top_rows(q, t, s, rows, all, out, turn);
            let of = bare_rows(rows);
            let sorted_rows = in_order_of(of, turn);
            assert((sorted_t.may)(Ok::<Seq<Record>, Stop>(sorted_rows)));
            let made = bare_rows(in_places(rows, turn));
            let nums = Seq::new(rows.len(), |i: int| i + 1);
            assert(are_put(made, sorted_rows, nums));
            assert(goes_up(nums));
            lemma_placed(sorted_t.may, made, sorted_rows, nums);
            assert((u.may)(Ok::<Seq<Record>, Stop>(made)));
            assert forall|j: int| 0 <= j < made.len() implies fits_row(
                q,
                u,
                #[trigger] made[j],
            ) by {
                assert(0 <= turn[j] < rows.len());
                let row = rows[turn[j]].row;
                assert(made[j] == put(row, j + 1));
                assert(fits_row(q, t, row));
                lemma_put_fits(q, t, row, j + 1);
            }
        },
    }
}

/// A row with its place fits where the row does.
pub(in crate::kql) proof fn lemma_put_fits(q: Asked, t: Tabled, row: Record, n: int)
    requires
        fits_row(q, t, row),
    ensures
        fits_row(q, t, put(row, n)),
{
    lemma_with_in_order(row, place(), Value::Int(n));
    lemma_with_map(row, place(), Value::Int(n));
}

// ------------------------------------------------------------------ the plan
/// The three plans are read so.
#[verifier::spinoff_prover]
proof fn lemma_placed_node(
    from: Table,
    keyed_by: Table,
    counted: Table,
    to: Table,
    of: Seq<Term>,
    q: Asked,
    t: Tabled,
    es: Seq<Expr>,
    ways: Seq<(bool, bool)>,
    w: World,
    p: means_as::Plan,
)
    requires
        of.len() == es.len(),
        ways.len() == es.len(),
        is_keyed(from, keyed_by, of, ways),
        is_numbered(keyed_by, counted),
        has_no_order(counted, to),
        says_plan(to.plan.formal(), p),
        forall|j: int, x: means_as::Term|
            0 <= j < of.len() && #[trigger] says_term(of[j].formal(), x) ==> gives_key(
                w,
                x,
                q,
                t,
                es,
                j,
            ),
    ensures
        is_placed(q, t, es, ways, w, p),
        says_plan(from.plan.formal(), placed_input(p)),
{
    let gone = choose|gone: Seq<String>| #[trigger]
        names_order(gone, counted.order@) && is_node(
            to.plan.formal(),
            "map"@,
            seq![
                ("input"@, counted.plan.formal()),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, each(gone)),
            ],
        );
    lemma_drops(to.plan.formal(), counted.plan.formal(), gone, p);
    assert(gone.map_values(|n: String| n@) =~= key_names(es.len())) by {
        assert forall|j: int| 0 <= j < gone.len() implies (#[trigger] gone[j])@ == key_name(j) by {
            assert(keyed_by.order@[j].0@ == key_name(j));
        }
    }
    let order = choose|order: Order| #[trigger]
        orders_by(keyed_by.order@, order) && is_node(
            counted.plan.formal(),
            "window"@,
            seq![
                ("input"@, keyed_by.plan.formal()),
                ("partition"@, formal::Json::List(Seq::empty())),
                ("order"@, order.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![aggregate_json(place(), Agg::RowNumber)])),
            ],
        );
    let k = *p->Map_input;
    lemma_reads_window(counted.plan.formal(), keyed_by.plan.formal(), order.formal(), k);
    crate::made::nodes::lemma_order(order, k->Window_order);
    let keys = k->Window_order->Set_0;
    assert forall|j: int| 0 <= j < keys.len() implies (#[trigger] keys[j]).by
        == means_as::Term::Field(key_name(j), None) && directions(w.env, keys)[j] == by_ways(
        ways,
    )[j] by {
        lemma_order_key(order.0@[j], keys[j]);
        let by = keyed_by.order@[j];
        lemma_set::<Dir>(by.1, keys[j].dir);
        lemma_set::<Place>(by.2, keys[j].missing);
    }
    assert(directions(w.env, keys) =~= by_ways(ways)) by {
        assert forall|j: int| 0 <= j < keys.len() implies #[trigger] directions(w.env, keys)[j]
            == by_ways(ways)[j] by {
            assert(keys[j].by == means_as::Term::Field(key_name(j), None));
        }
    }
    let set = choose|set: Seq<(String, Term)>| #[trigger]
        sets_keys(set, of) && is_node(
            keyed_by.plan.formal(),
            "map"@,
            seq![("input"@, from.plan.formal()), ("set"@, each_pair(set))],
        );
    let m = *k->Window_input;
    lemma_sets(keyed_by.plan.formal(), from.plan.formal(), set, m);
    assert forall|j: int| 0 <= j < m->Map_set.len() implies (#[trigger] m->Map_set[j]).0
        == key_name(j) && gives_key(w, m->Map_set[j].1, q, t, es, j) by {
        assert(set[j].0@ == key_name(j) && set[j].1 == of[j]);
        assert(says_term(of[j].formal(), m->Map_set[j].1));
    }
}

/// The plan of such a table gives the sorted rows with their places.
#[verifier::spinoff_prover]
proof fn lemma_placed_plan(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    made: Seq<(Term, Type)>,
    from: Table,
    keyed_by: Table,
    counted: Table,
    to: Table,
    q: Asked,
    t: Tabled,
    s: Stage,
)
    requires
        s.is matches Does::Sort(by) && covers_placed(q, t, by@),
        walks_terms(k, row0, done, row1, keys_of(sorts_of(s)), made),
        super::super::staged::reads_table(k, row0, q, t),
        had_room(k, done),
        is_keyed(from, keyed_by, terms_of(made), ways_of(sorts_of(s))),
        is_numbered(keyed_by, counted),
        has_no_order(counted, to),
        gives(from.plan.formal(), k.s.named(), q, t),
        super::super::frame::extends(k.s.named(), done.s.named()),
    ensures
        gives(to.plan.formal(), done.s.named(), q, with_places(in_keys_order(q, t, s))),
{
    super::super::staged::lemma_more_named(from.plan.formal(), k.s.named(), done.s.named(), q, t);
    reveal(gives);
    let named = done.s.named();
    let es = keys_of(sorts_of(s));
    let of = terms_of(made);
    let u = with_places(in_keys_order(q, t, s));
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(to.plan.formal(), p) && runs(q, w, named) && stood(
            u,
            at,
        ) implies #[trigger] gives_so(q, u, w, p, at) by {
        super::super::frame::lemma_fewer_plans(k.s.named(), done.s.named(), w);
        assert forall|j: int, x: means_as::Term|
            0 <= j < of.len() && #[trigger] says_term(of[j].formal(), x) implies gives_key(
            w,
            x,
            q,
            t,
            es,
            j,
        ) by {
            assert forall|row: Record, here: Scope|
                #![trigger here.part(j as nat), on_row(q, t, row)]
                fits_row(q, t, row) && covers_keys(on_row(q, t, row), es) && here.row == row
                    && bare(here) implies super::value(on_row(q, t, row), es[j])(
                term(w, x, here.part(j as nat)),
            ) by {
                lemma_gives_key(k, row0, done, row1, es, made, q, t, w, j, x, row, here);
            }
        }
        lemma_placed_node(from, keyed_by, counted, to, of, q, t, es, ways_of(sorts_of(s)), w, p);
        assert(gives_so(q, t, w, placed_input(p), at.part(0).part(0).part(0)));
        lemma_placed_here(q, t, s, w, p, at);
    }
}

/// What the walk of a `sort` whose order is read promises.
pub(in crate::kql) open spec fn walks_placed(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && covers_placed(q, t, sorts_of(s)) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            with_places(sorted(q, t, s)),
        )
}

/// What the lowering of such a `sort` makes is such a table.
pub(in crate::kql) proof fn lemma_sort_placed(
    k: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    made: Seq<(Term, Type)>,
    from: Table,
    keyed_by: Table,
    counted: Table,
    to: Table,
    s: Stage,
)
    requires
        s.is matches Does::Sort(by) && has_keys(by@),
        walks_terms(k, row0, done, row1, keys_of(sorts_of(s)), made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        row1 == row0 ==> is_keyed(from, keyed_by, terms_of(made), ways_of(sorts_of(s))),
        is_numbered(keyed_by, counted),
        counted.order@.len() > 0 ==> has_no_order(counted, to),
    ensures
        walks_placed(k, from, done, to, s),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_placed(q, t, sorts_of(s)) implies carries(
        k,
        from,
        done,
        to,
        q,
        t,
        with_places(sorted(q, t, s)),
    ) by {
        if let Does::Sort(by) = s.is {
            let es = keys_of(sorts_of(s));
            super::super::sourced::lemma_at_hand(k, q);
            assert(super::super::staged::reads_table(k, row0, q, t));
            lemma_top_goes_on(k, row0, done, row1, es, made, q, t, w);
            assert(sorted(q, t, s) == in_keys_order(q, t, s)) by {
                assert(has_keys(by@));
            }
            let u = with_places(in_keys_order(q, t, s));
            super::super::staged::lemma_at_work_on(k, done, from, q, t);
            assert(at_work(done, to, q, u));
            if had_room(k, done) && holds_here(k, from, q, t) {
                lemma_placed_plan(k, row0, done, row1, made, from, keyed_by, counted, to, q, t, s);
            }
        }
    }
}

} // verus!
