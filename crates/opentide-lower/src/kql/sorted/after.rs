//! The stages after a `sort` that do not go row by row (#5243): each makes of the rows in
//! another order what it allows of them as KQL has them.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each, is_order};
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;
use vstd::seq_lib::lemma_multiset_commutative;
use vstd::set::Set;

use super::super::cut::{keeps_so_many, lemma_written_count};
use super::super::meaning::tables::grouped::{
    aggregate, aggregate_at, aggregate_names, aggregates_of, boxed_aggregate, gives_several,
    in_some_order, is_aggregate, is_grouping, keyed_plainly, keys_at, keys_of, of_as_many,
    of_group, one_name, one_of, places, rows_at, stop_of, summaries, summarized, summary_names,
    summary_of,
};
use super::super::meaning::tables::joined::{
    Kind, are_join_rows, are_joined, has_same_left, inner_rows, is_join_row, join_columns,
    join_gives, join_of, join_rows, joined, keeps_one, key_value, kind_of, left_alone, matches,
    one_of_each as one_of_each_key, paired, pairs_of, put_right, right_alone, right_kept,
    same_left,
};
use super::super::meaning::tables::named::{
    gives_many, is_made, item_row, items_at, items_of, made_rows, refuses_items,
};
use super::super::meaning::tables::rows::{
    Rows, exactly, in_any_order, in_order_of, names_of, only_columns, refused, reorders, then,
};
use super::super::meaning::tables::shapes::item_types;
use super::super::meaning::tables::{
    after, at_row, comes_before, count_of, deduplicated, distinct, distinct_of, has_keys, has_same,
    in_keys_order, in_sorted_order, is_of_one, keyed, on_row, projected, same_in, sorted_of,
    sorts_of, source, step, taken, ways_of,
};
use super::super::meaning::{Asked, Members, Tabled, call, found, own_function, plain, value};
use super::super::tree::{Does, Expr, Gives, Item, Join, Says, Sort, Stage};
use super::super::types::Type;
use super::{
    alone, blends, by_columns, commutes, counts_rows, is_column, is_count, items_each,
    lemma_blends_itself, lemma_in_order, lemma_items_along, lemma_no_stop, lemma_of_some_order,
    lemma_some_order, lemma_stop_orders, lemma_then_along,
};
use crate::told::orders::{
    as_often, lemma_run_turned, lemma_same_has, lemma_same_len, lemma_same_turned,
    lemma_turned_back, lemma_turned_same, lemma_turned_twice, run_on, turned,
};
use crate::told::outcomes;
use crate::told::outcomes::just;

verus! {

/// Rows that are allowed in some order, of some that are, are too.
proof fn lemma_any_along(has: Rows, may: Rows)
    requires
        blends(has, may),
    ensures
        blends(in_any_order(has), in_any_order(may)),
{
    assert forall|f: Fate<Seq<Record>>| #[trigger] in_any_order(has)(f) implies in_any_order(
        in_any_order(may),
    )(f) by {
        match f {
            Err(stop) => {
                lemma_stop_orders(has, stop);
                assert(in_any_order(may)(f));
                lemma_stop_orders(in_any_order(may), stop);
            },
            Ok(out) => {
                let g = lemma_of_some_order(has, out);
                assert(in_any_order(may)(Ok(g)));
                let a = lemma_of_some_order(may, g);
                lemma_some_order(may, a, out);
                lemma_blends_itself(in_any_order(may));
            },
        }
    }
}

// ------------------------------------------------------------------ distinct
/// One row of each of some rows that are the same in the columns of a table.
spec fn one_of_each(t: Tabled) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>| f matches Ok(out) && distinct_of(t, rows, names_of(t.columns), out)
}

/// They are the same rows of each in whatever order the rows come.
proof fn lemma_each_of_any_order(t: Tabled, a: Seq<Record>, b: Seq<Record>, out: Seq<Record>)
    requires
        as_often(a, b),
        distinct_of(t, b, names_of(t.columns), out),
    ensures
        distinct_of(t, a, names_of(t.columns), out),
{
    let names = names_of(t.columns);
    assert forall|i: int| 0 <= i < out.len() implies is_of_one(t, a, names, #[trigger] out[i]) by {
        assert(is_of_one(t, b, names, out[i]));
        let j = choose|j: int|
            0 <= j < b.len() && out[i] == only_columns(t.stored, #[trigger] b[j], names);
        assert(b.contains(b[j]));
        lemma_same_has(b, a, b[j]);
        let k = choose|k: int| 0 <= k < a.len() && a[k] == b[j];
        assert(out[i] == only_columns(t.stored, a[k], names));
    }
    assert forall|j: int| 0 <= j < a.len() implies has_same(t, out, names, #[trigger] a[j]) by {
        assert(a.contains(a[j]));
        lemma_same_has(a, b, a[j]);
        let k = choose|k: int| 0 <= k < b.len() && b[k] == a[j];
        assert(has_same(t, out, names, b[k]));
    }
}

/// So one row of each goes along, of tables that differ in their rows alone.
proof fn lemma_deduplicated_along(has: Tabled, may: Tabled)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
    ensures
        blends(deduplicated(has).may, deduplicated(may).may),
{
    let make = one_of_each(has);
    assert forall|a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>|
        #![trigger as_often(a, b), make(b)(f)]
        as_often(a, b) && make(b)(f) implies in_any_order(make(a))(f) by {
        lemma_each_of_any_order(has, a, b, f->Ok_0);
        assert(make(a)(f));
        lemma_blends_itself(make(a));
    }
    lemma_then_along(has.may, may.may, make);
    lemma_any_along(then(has.may, make), then(may.may, make));
    assert forall|rows: Seq<Record>, out: Seq<Record>|
        distinct_of(has, rows, names_of(has.columns), out) == #[trigger] distinct_of(
            may,
            rows,
            names_of(may.columns),
            out,
        ) by {
        let names = names_of(has.columns);
        assert forall|a: Record, b: Record| #[trigger]
            same_in(has, a, b, names) == same_in(may, a, b, names) by {}
        assert forall|row: Record| #[trigger]
            is_of_one(has, rows, names, row) == is_of_one(may, rows, names, row) by {}
        assert forall|row: Record| #[trigger]
            has_same(has, out, names, row) == has_same(may, out, names, row) by {}
    }
    let theirs = one_of_each(may);
    assert forall|rows: Seq<Record>| #[trigger] make(rows) == theirs(rows) by {
        assert(make(rows) =~= theirs(rows));
    }
    assert(make =~= theirs);
    assert(deduplicated(has).may =~= in_any_order(then(has.may, make)));
    assert(deduplicated(may).may =~= in_any_order(then(may.may, theirs)));
}

/// The types of the items are asked of no rows of the table.
proof fn lemma_item_types(q: Asked, a: Tabled, b: Tabled, s: Stage, n: nat)
    requires
        a == (Tabled { may: a.may, ..b }),
    ensures
        item_types(q, a, s, n) == item_types(q, b, s, n),
    decreases n,
{
    if n > 0 {
        lemma_item_types(q, a, b, s, (n - 1) as nat);
        assert(on_row(q, a, Seq::empty()) == on_row(q, b, Seq::empty()));
    }
}

/// The columns that `distinct` lists, of tables that differ in their rows alone.
proof fn lemma_columns_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        alone(items_each(q, has, s)),
        !gives_many(s),
    ensures
        projected(q, has, s) == (Tabled { may: projected(q, has, s).may, ..projected(q, may, s) }),
        blends(projected(q, has, s).may, projected(q, may, s).may),
{
    lemma_blends_itself(refused());
    if !refuses_items(has.columns, s) {
        lemma_items_along(q, has, may, s);
        lemma_item_types(q, has, may, s, items_of(s).len());
    }
}

/// What `distinct` is, said alone: to read all the stages there are is what costs.
proof fn lemma_distinct_step(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Distinct,
    ensures
        step(q, t, s) == distinct(q, t, s),
{
}

/// `distinct` goes along where its columns ask each row alone, and `distinct *` of a table
/// whose columns are known.
pub(super) proof fn lemma_distinct_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        s.is matches Does::Distinct(star, items) && (star ==> items@.len() == 0 && has.open
            == false) && (!star ==> !gives_many(s) && alone(items_each(q, has, s))),
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    lemma_distinct_step(q, has, s);
    lemma_distinct_step(q, may, s);
    if let Does::Distinct(star, _) = s.is {
        if star {
            lemma_distinct_star(q, has, may, s);
        } else {
            lemma_distinct_listed(q, has, may, s);
        }
    }
}

proof fn lemma_distinct_star(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        s.is matches Does::Distinct(star, items) && star && items@.len() == 0 && has.open == false,
    ensures
        blends(distinct(q, has, s).may, distinct(q, may, s).may),
        distinct(q, has, s).given == distinct(q, may, s).given,
        distinct(q, has, s).untold == distinct(q, may, s).untold,
        distinct(q, has, s).sorted == distinct(q, may, s).sorted,
{
    lemma_deduplicated_along(has, may);
}

proof fn lemma_distinct_listed(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        alone(items_each(q, has, s)),
        !gives_many(s),
        s.is matches Does::Distinct(star, _) && !star,
    ensures
        blends(distinct(q, has, s).may, distinct(q, may, s).may),
        distinct(q, has, s).given == distinct(q, may, s).given,
        distinct(q, has, s).untold == distinct(q, may, s).untold,
        distinct(q, has, s).sorted == distinct(q, may, s).sorted,
{
    lemma_columns_along(q, has, may, s);
    lemma_deduplicated_along(projected(q, has, s), projected(q, may, s));
}

// ------------------------------------------------------------------ top
/// The rows in the order of the keys of a sort; of rows tied, any order.
spec fn by_keys(q: Asked, t: Tabled, s: Stage) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>|
            exists|fates: Seq<Seq<Fate<Value>>>, order: Seq<int>| #[trigger]
                sorted_of(sorts_of(s), keyed(q, t, s, rows), rows, fates, order, f)
}

/// The places of an order, and where each went.
proof fn lemma_undone(p: Seq<int>) -> (undo: Seq<int>)
    requires
        is_order(p, p.len()),
    ensures
        is_order(undo, p.len()),
        forall|k: int| 0 <= k < p.len() ==> p[#[trigger] undo[k]] == k,
{
    let places = Seq::new(p.len(), |i: int| i);
    assert(turned(places, p) =~= p) by {
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] turned(places, p)[i] == p[i] by {
            assert(0 <= p[i] < p.len());
        }
    }
    let undo = lemma_turned_back(places, p);
    assert forall|k: int| 0 <= k < p.len() implies p[#[trigger] undo[k]] == k by {
        assert(0 <= undo[k] < p.len());
        assert(turned(p, undo)[k] == places[k]);
    }
    undo
}

/// A sort of rows in another order allows the same rows, where its key is a column: each row
/// has the values of its keys with it, and none of them stops.
proof fn lemma_sorted_turns(
    q: Asked,
    t: Tabled,
    s: Stage,
    a: Seq<Record>,
    b: Seq<Record>,
    f: Fate<Seq<Record>>,
)
    requires
        s.is matches Does::Top(_, by) && by_columns(t, by@),
        as_often(a, b),
        by_keys(q, t, s)(b)(f),
    ensures
        by_keys(q, t, s)(a)(f),
{
    let sorts = sorts_of(s);
    let (fates, order) = choose|fates: Seq<Seq<Fate<Value>>>, order: Seq<int>| #[trigger]
        sorted_of(sorts, keyed(q, t, s, b), b, fates, order, f);
    let n = b.len();
    assert forall|i: int, j: int| 0 <= i < fates.len() && 0 <= j < fates[i].len() implies (
    #[trigger] fates[i][j]) is Ok by {
        assert(keyed(q, t, s, b)(i, j, fates[i][j]));
        if let Does::Top(_, by) = s.is {
            assert(is_column(t, by@[j].by->0));
            lemma_name_gives(on_row(q, t, b[i]), by@[j].by->0);
        }
    }
    lemma_no_stop(fates, n);
    lemma_same_len(a, b);
    let p = lemma_same_turned(b, a);
    let undo = lemma_undone(p);
    let there = turned(fates, p);
    let now = turned(undo, order);
    lemma_turned_twice(a, undo, order);
    assert forall|i: int| 0 <= i < n implies #[trigger] a[i] == b[p[i]] && there[i] == fates[p[i]]
        && 0 <= p[i] < n by {
        assert(0 <= p[i] < n);
        assert(turned(b, p)[i] == b[p[i]]);
    }
    assert forall|i: int| 0 <= i < n implies p[#[trigger] now[i]] == order[i] && 0 <= now[i]
        < n by {
        assert(0 <= order[i] < n);
        assert(0 <= undo[order[i]] < n);
    }
    assert forall|i: int| 0 <= i < n implies (#[trigger] there[i]).len() == sorts.len() && forall|
        j: int,
    |
        0 <= j < sorts.len() ==> keyed(q, t, s, a)(i, j, #[trigger] there[i][j]) by {
        assert(a[i] == b[p[i]]);
        assert(fates[p[i]].len() == sorts.len());
        assert forall|j: int| 0 <= j < sorts.len() implies keyed(q, t, s, a)(
            i,
            j,
            #[trigger] there[i][j],
        ) by {
            assert(keyed(q, t, s, b)(p[i], j, fates[p[i]][j]));
        }
    }
    assert forall|i: int, j: int| 0 <= i < there.len() && 0 <= j < there[i].len() implies (
    #[trigger] there[i][j]) is Ok by {
        assert(a[i] == b[p[i]]);
        assert(there[i][j] == fates[p[i]][j]);
    }
    lemma_no_stop(there, n);
    let keys = fates.map_values(|k: Seq<Fate<Value>>| k.map_values(|v: Fate<Value>| v->Ok_0));
    let keys_there = there.map_values(|k: Seq<Fate<Value>>| k.map_values(|v: Fate<Value>| v->Ok_0));
    assert forall|i: int| 0 <= i < n implies keys_there[#[trigger] now[i]] == keys[order[i]] by {
        assert(0 <= order[i] < n);
        assert(p[now[i]] == order[i]);
        assert(a[now[i]] == b[p[now[i]]]);
    }
    assert(in_sorted_order(keys_there, now, ways_of(sorts))) by {
        assert forall|i: int, k: int| 0 <= i < k < now.len() implies !comes_before(
            #[trigger] keys_there[now[k]],
            #[trigger] keys_there[now[i]],
            ways_of(sorts),
            0,
        ) by {
            assert(keys_there[now[i]] == keys[order[i]]);
            assert(keys_there[now[k]] == keys[order[k]]);
        }
    }
    assert(in_order_of(a, now) =~= in_order_of(b, order)) by {
        assert forall|i: int| 0 <= i < n implies a[#[trigger] now[i]] == b[order[i]] by {
            assert(a[now[i]] == b[p[now[i]]]);
        }
    }
    assert(reorders(exactly(Ok(a)), Ok(a), now, f));
    assert(sorted_of(sorts, keyed(q, t, s, a), a, there, now, f));
}

/// So the sorted table that the lowering has is one that the meaning has, no more than in some
/// order: each of its rows as they are.
proof fn lemma_in_keys_within(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        s.is matches Does::Top(_, by) && by_columns(has, by@),
    ensures
        forall|f: Fate<Seq<Record>>| #[trigger]
            (in_keys_order(q, has, s).may)(f) ==> (in_keys_order(q, may, s).may)(f),
{
    let make = by_keys(q, has, s);
    let theirs = by_keys(q, may, s);
    assert forall|rows: Seq<Record>| #[trigger] make(rows) == theirs(rows) by {
        assert forall|i: int, j: int, v: Fate<Value>| #[trigger]
            keyed(q, has, s, rows)(i, j, v) == keyed(q, may, s, rows)(i, j, v) by {
            assert(on_row(q, has, rows[i]) == on_row(q, may, rows[i]));
        }
        assert(keyed(q, has, s, rows) =~= keyed(q, may, s, rows));
        assert(make(rows) =~= theirs(rows));
    }
    assert(in_keys_order(q, has, s).may =~= then(has.may, make));
    assert(in_keys_order(q, may, s).may =~= then(may.may, theirs));
    assert forall|f: Fate<Seq<Record>>| #[trigger] then(has.may, make)(f) implies then(
        may.may,
        theirs,
    )(f) by {
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            (has.may)(g) && match g {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => make(rows)(f),
            };
        assert(in_any_order(may.may)(g));
        match g {
            Err(stop) => {
                lemma_stop_orders(may.may, stop);
                assert((may.may)(g));
            },
            Ok(b) => {
                let a = lemma_of_some_order(may.may, b);
                lemma_sorted_turns(q, has, s, a, b, f);
                assert((may.may)(Ok(a)));
                assert(theirs(a)(f));
            },
        }
    }
}

/// The first rows of a table that allows no more are allowed of the other.
proof fn lemma_taken_within(a: Tabled, b: Tabled, n: int)
    requires
        forall|f: Fate<Seq<Record>>| #[trigger] (a.may)(f) ==> (b.may)(f),
    ensures
        forall|f: Fate<Seq<Record>>| #[trigger] (taken(a, n).may)(f) ==> (taken(b, n).may)(f),
{
}

/// What `top` of so many is, said alone: to read all the stages there are is what costs.
proof fn lemma_top_step(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Top(n, by) && n is Some && has_keys(by@) && count_of(
            after(q, t),
            n,
        ) is Some,
    ensures
        s.is matches Does::Top(n, _) && step(q, t, s) == taken(
            in_keys_order(q, t, s),
            count_of(after(q, t), n)->0,
        ),
{
}

/// `top` goes along where its key is a column.
pub(super) proof fn lemma_top_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        s.is matches Does::Top(n, by) && by_columns(has, by@) && keeps_so_many(n),
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    if let Does::Top(n, _) = s.is {
        assert(after(q, has) == after(q, may));
        lemma_written_count(after(q, has), n->0);
        let count = count_of(after(q, has), n)->0;
        lemma_top_step(q, has, s);
        lemma_top_step(q, may, s);
        lemma_in_keys_within(q, has, may, s);
        lemma_taken_within(in_keys_order(q, has, s), in_keys_order(q, may, s), count);
        let (x, y) = (step(q, has, s).may, step(q, may, s).may);
        assert forall|f: Fate<Seq<Record>>| #[trigger] x(f) implies in_any_order(y)(f) by {
            lemma_blends_itself(y);
        }
    }
}

// ------------------------------------------------------------------ join and lookup
/// Rows in turn are as `run_on` has them.
proof fn lemma_flat_run<T>(of: Seq<Seq<T>>)
    ensures
        of.flatten() == run_on(of),
    decreases of.len(),
{
    of.lemma_flatten_and_flatten_alt_are_equivalent();
    lemma_flat_alt(of);
}

proof fn lemma_flat_alt<T>(of: Seq<Seq<T>>)
    ensures
        of.flatten_alt() == run_on(of),
    decreases of.len(),
{
    reveal_with_fuel(Seq::flatten_alt, 2);
    if of.len() > 0 {
        lemma_flat_alt(of.drop_last());
    }
}

/// Lists in another order give the same elements.
proof fn lemma_flat_turned<T>(x: Seq<Seq<T>>, y: Seq<Seq<T>>)
    requires
        as_often(x, y),
    ensures
        as_often(x.flatten(), y.flatten()),
{
    lemma_flat_run(x);
    lemma_flat_run(y);
    lemma_run_turned(x, y);
}

/// What each of some rows gives, by what the row is, in another order of the rows.
proof fn lemma_of_each_turned<T>(a: Seq<Record>, b: Seq<Record>, one: spec_fn(Record) -> Seq<T>)
    requires
        as_often(a, b),
    ensures
        as_often(
            Seq::new(a.len(), |i: int| one(a[i])).flatten(),
            Seq::new(b.len(), |i: int| one(b[i])).flatten(),
        ),
{
    let x = Seq::new(a.len(), |i: int| one(a[i]));
    let y = Seq::new(b.len(), |i: int| one(b[i]));
    let p = lemma_same_turned(a, b);
    lemma_same_len(a, b);
    assert(y =~= turned(x, p)) by {
        assert forall|i: int| 0 <= i < b.len() implies #[trigger] y[i] == turned(x, p)[i] by {
            assert(0 <= p[i] < a.len());
            assert(turned(a, p)[i] == a[p[i]]);
        }
    }
    lemma_turned_same(x, p);
    lemma_flat_turned(x, y);
}

/// A row, where a test keeps it.
spec fn if_kept(keeps: spec_fn(Record) -> bool) -> spec_fn(Record) -> Seq<Record> {
    |r: Record|
        if keeps(r) {
            seq![r]
        } else {
            Seq::empty()
        }
}

proof fn lemma_filter_run(a: Seq<Record>, keeps: spec_fn(Record) -> bool)
    ensures
        a.filter(keeps) == run_on(Seq::new(a.len(), |i: int| if_kept(keeps)(a[i]))),
    decreases a.len(),
{
    reveal_with_fuel(Seq::filter, 2);
    let of = Seq::new(a.len(), |i: int| if_kept(keeps)(a[i]));
    if a.len() > 0 {
        lemma_filter_run(a.drop_last(), keeps);
        assert(of.drop_last() =~= Seq::new(
            a.drop_last().len(),
            |i: int| if_kept(keeps)(a.drop_last()[i]),
        ));
        assert(a.filter(keeps) =~= run_on(of));
    } else {
        assert(a.filter(keeps) =~= run_on(of));
    }
}

/// The rows of some that a test keeps are the same in whatever order they come.
proof fn lemma_filter_turned(a: Seq<Record>, b: Seq<Record>, keeps: spec_fn(Record) -> bool)
    requires
        as_often(a, b),
    ensures
        as_often(a.filter(keeps), b.filter(keeps)),
{
    lemma_of_each_turned(a, b, if_kept(keeps));
    lemma_flat_run(Seq::new(a.len(), |i: int| if_kept(keeps)(a[i])));
    lemma_flat_run(Seq::new(b.len(), |i: int| if_kept(keeps)(b[i])));
    lemma_filter_run(a, keeps);
    lemma_filter_run(b, keeps);
}

/// Two tests that say the same of every row keep the same rows.
proof fn lemma_same_kept(a: Seq<Record>, f: spec_fn(Record) -> bool, g: spec_fn(Record) -> bool)
    requires
        forall|r: Record| #[trigger] f(r) == g(r),
    ensures
        a.filter(f) == a.filter(g),
{
    assert(f =~= g);
}

/// The right rows that match a left one, each beside it.
spec fn beside_one(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    rs: Seq<Record>,
) -> spec_fn(Record) -> Seq<Record> {
    |l: Record|
        rs.filter(|r: Record| matches(t, u, pairs, l, r)).map_values(
            |r: Record| paired(t, u, pairs, looks_up, Some(l), Some(r)),
        )
}

proof fn lemma_inner_of_each(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    ls: Seq<Record>,
    rs: Seq<Record>,
)
    ensures
        inner_rows(t, u, pairs, looks_up, ls, rs) == Seq::new(
            ls.len(),
            |i: int| beside_one(t, u, pairs, looks_up, rs)(ls[i]),
        ).flatten(),
{
    let want = Seq::new(
        ls.len(),
        |i: int|
            rs.filter(|r: Record| matches(t, u, pairs, ls[i], r)).map_values(
                |r: Record| paired(t, u, pairs, looks_up, Some(ls[i]), Some(r)),
            ),
    );
    assert(want =~= Seq::new(ls.len(), |i: int| beside_one(t, u, pairs, looks_up, rs)(ls[i])));
}

/// The pairs of rows that match are the same of left rows in another order.
proof fn lemma_inner_turned(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    a: Seq<Record>,
    b: Seq<Record>,
    rs: Seq<Record>,
)
    requires
        as_often(a, b),
    ensures
        as_often(
            inner_rows(t, u, pairs, looks_up, a, rs),
            inner_rows(t, u, pairs, looks_up, b, rs),
        ),
{
    lemma_of_each_turned(a, b, beside_one(t, u, pairs, looks_up, rs));
    lemma_inner_of_each(t, u, pairs, looks_up, a, rs);
    lemma_inner_of_each(t, u, pairs, looks_up, b, rs);
}

/// So are the left rows that match some right one, or none.
proof fn lemma_left_turned(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    a: Seq<Record>,
    b: Seq<Record>,
    rs: Seq<Record>,
    matched: bool,
)
    requires
        as_often(a, b),
    ensures
        as_often(left_alone(t, u, pairs, a, rs, matched), left_alone(t, u, pairs, b, rs, matched)),
{
    let keeps = |l: Record|
        (exists|j: int| 0 <= j < rs.len() && matches(t, u, pairs, l, #[trigger] rs[j])) == matched;
    assert(left_alone(t, u, pairs, a, rs, matched) == a.filter(keeps));
    assert(left_alone(t, u, pairs, b, rs, matched) == b.filter(keeps));
    lemma_filter_turned(a, b, keeps);
}

/// The right rows that match some left one, or none, are just the same.
proof fn lemma_right_same(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    a: Seq<Record>,
    b: Seq<Record>,
    rs: Seq<Record>,
    matched: bool,
)
    requires
        as_often(a, b),
    ensures
        right_alone(t, u, pairs, a, rs, matched) == right_alone(t, u, pairs, b, rs, matched),
{
    let of_a = |r: Record|
        (exists|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r)) == matched;
    let of_b = |r: Record|
        (exists|i: int| 0 <= i < b.len() && matches(t, u, pairs, #[trigger] b[i], r)) == matched;
    assert forall|r: Record| #[trigger] of_a(r) == of_b(r) by {
        if exists|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r) {
            let i = choose|i: int| 0 <= i < a.len() && matches(t, u, pairs, #[trigger] a[i], r);
            assert(a.contains(a[i]));
            lemma_same_has(a, b, a[i]);
            let k = choose|k: int| 0 <= k < b.len() && b[k] == a[i];
            assert(matches(t, u, pairs, b[k], r));
        }
        if exists|i: int| 0 <= i < b.len() && matches(t, u, pairs, #[trigger] b[i], r) {
            let i = choose|i: int| 0 <= i < b.len() && matches(t, u, pairs, #[trigger] b[i], r);
            assert(b.contains(b[i]));
            lemma_same_has(b, a, b[i]);
            let k = choose|k: int| 0 <= k < a.len() && a[k] == b[i];
            assert(matches(t, u, pairs, a[k], r));
        }
    }
    lemma_same_kept(rs, of_a, of_b);
    assert(right_alone(t, u, pairs, a, rs, matched) == rs.filter(of_a));
    assert(right_alone(t, u, pairs, b, rs, matched) == rs.filter(of_b));
}

/// A `join` of left rows in another order gives what it gives of them as they were, in some
/// order. What `innerunique` keeps of the left it may keep of either.
proof fn lemma_gives_turned(
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    a: Seq<Record>,
    b: Seq<Record>,
    rs: Seq<Record>,
    out: Seq<Record>,
) -> (made: Seq<Record>)
    requires
        as_often(a, b),
        join_gives(t, u, pairs, looks_up, kind, b, rs, out),
    ensures
        join_gives(t, u, pairs, looks_up, kind, a, rs, made),
        as_often(made, out),
{
    let pad = |l: Record| paired(t, u, pairs, looks_up, Some(l), None);
    let unpaired = |r: Record| paired(t, u, pairs, looks_up, None, Some(r));
    let inner = inner_rows(t, u, pairs, looks_up, a, rs);
    let was = inner_rows(t, u, pairs, looks_up, b, rs);
    lemma_inner_turned(t, u, pairs, looks_up, a, b, rs);
    lemma_left_turned(t, u, pairs, a, b, rs, false);
    lemma_left_turned(t, u, pairs, a, b, rs, true);
    lemma_right_same(t, u, pairs, a, b, rs, false);
    lemma_right_same(t, u, pairs, a, b, rs, true);
    let (x, y) = (left_alone(t, u, pairs, a, rs, false), left_alone(t, u, pairs, b, rs, false));
    let p = lemma_same_turned(x, y);
    lemma_same_len(x, y);
    let (pad_a, pad_b) = (x.map_values(pad), y.map_values(pad));
    assert(pad_b =~= turned(pad_a, p)) by {
        assert forall|i: int| 0 <= i < y.len() implies #[trigger] pad_b[i] == turned(
            pad_a,
            p,
        )[i] by {
            assert(0 <= p[i] < x.len());
            assert(turned(x, p)[i] == x[p[i]]);
        }
    }
    lemma_turned_same(pad_a, p);
    let right = right_alone(t, u, pairs, a, rs, false).map_values(unpaired);
    lemma_multiset_commutative(inner, pad_a);
    lemma_multiset_commutative(was, pad_b);
    lemma_multiset_commutative(inner, right);
    lemma_multiset_commutative(was, right);
    lemma_multiset_commutative(inner + pad_a, right);
    lemma_multiset_commutative(was + pad_b, right);
    match kind {
        Kind::InnerUnique => {
            let kept = choose|kept: Seq<Record>| #[trigger]
                one_of_each_key(t, pairs, b, kept) && out == inner_rows(
                    t,
                    u,
                    pairs,
                    looks_up,
                    kept,
                    rs,
                );
            assert forall|i: int| 0 <= i < kept.len() implies a.contains(#[trigger] kept[i]) by {
                assert(b.contains(kept[i]));
                lemma_same_has(b, a, kept[i]);
            }
            assert forall|j: int| 0 <= j < a.len() implies has_same_left(
                t,
                pairs,
                kept,
                #[trigger] a[j],
            ) by {
                assert(a.contains(a[j]));
                lemma_same_has(a, b, a[j]);
                let k = choose|k: int| 0 <= k < b.len() && b[k] == a[j];
                assert(has_same_left(t, pairs, kept, b[k]));
            }
            assert(one_of_each_key(t, pairs, a, kept));
            out
        },
        Kind::Inner => inner,
        Kind::LeftOuter => inner + pad_a,
        Kind::RightOuter => inner + right,
        Kind::FullOuter => inner + pad_a + right,
        Kind::LeftSemi => left_alone(t, u, pairs, a, rs, true),
        Kind::LeftAnti => x,
        Kind::RightSemi => right_alone(t, u, pairs, a, rs, true),
        Kind::RightAnti => right_alone(t, u, pairs, a, rs, false),
    }
}

/// The same with the rows as KQL has them.
proof fn lemma_joined_turned(
    names: Set<Text>,
    t: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    a: Seq<Record>,
    b: Seq<Record>,
    rs: Seq<Record>,
    out: Seq<Record>,
) -> (made: Seq<Record>)
    requires
        as_often(a, b),
        are_joined(names, t, u, pairs, looks_up, kind, b, rs, out),
    ensures
        are_joined(names, t, u, pairs, looks_up, kind, a, rs, made),
        as_often(made, out),
{
    if keeps_one(kind) {
        lemma_gives_turned(t, u, pairs, looks_up, kind, a, b, rs, out)
    } else {
        let columns = join_columns(t, u, pairs, looks_up, kind);
        let was = choose|was: Seq<Record>| #[trigger]
            join_gives(t, u, pairs, looks_up, kind, b, rs, was) && are_join_rows(
                names,
                columns,
                was,
                out,
            );
        let is = lemma_gives_turned(t, u, pairs, looks_up, kind, a, b, rs, was);
        lemma_same_len(is, was);
        let p = lemma_same_turned(was, is);
        let made = turned(out, p);
        assert forall|i: int| 0 <= i < made.len() implies is_join_row(
            names,
            columns,
            is[i],
            #[trigger] made[i],
        ) by {
            assert(0 <= p[i] < was.len());
            assert(turned(was, p)[i] == was[p[i]]);
            assert(is_join_row(names, columns, was[p[i]], out[p[i]]));
        }
        assert(are_join_rows(names, columns, is, made));
        lemma_turned_same(out, p);
        made
    }
}

/// The rows of a `join` are the same to tables that differ in their rows alone.
proof fn lemma_joined_same(
    names: Set<Text>,
    t: Tabled,
    v: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    ls: Seq<Record>,
    rs: Seq<Record>,
    out: Seq<Record>,
)
    requires
        t == (Tabled { may: t.may, ..v }),
        are_joined(names, t, u, pairs, looks_up, kind, ls, rs, out),
    ensures
        are_joined(names, v, u, pairs, looks_up, kind, ls, rs, out),
{
    assert forall|made: Seq<Record>| #[trigger]
        join_gives(t, u, pairs, looks_up, kind, ls, rs, made) implies join_gives(
        v,
        u,
        pairs,
        looks_up,
        kind,
        ls,
        rs,
        made,
    ) by {
        lemma_gives_same(t, v, u, pairs, looks_up, kind, ls, rs, made);
    }
    assert(join_columns(t, u, pairs, looks_up, kind) == join_columns(v, u, pairs, looks_up, kind));
    if !keeps_one(kind) {
        let made = choose|made: Seq<Record>| #[trigger]
            join_gives(t, u, pairs, looks_up, kind, ls, rs, made) && are_join_rows(
                names,
                join_columns(t, u, pairs, looks_up, kind),
                made,
                out,
            );
        assert(join_gives(v, u, pairs, looks_up, kind, ls, rs, made));
    }
}

proof fn lemma_gives_same(
    t: Tabled,
    v: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    ls: Seq<Record>,
    rs: Seq<Record>,
    out: Seq<Record>,
)
    requires
        t == (Tabled { may: t.may, ..v }),
        join_gives(t, u, pairs, looks_up, kind, ls, rs, out),
    ensures
        join_gives(v, u, pairs, looks_up, kind, ls, rs, out),
{
    assert forall|l: Record, r: Record| #[trigger]
        matches(t, u, pairs, l, r) == matches(v, u, pairs, l, r) by {
        assert forall|name: Text| #[trigger] key_value(t, l, name) == key_value(v, l, name) by {}
    }
    assert forall|l: Option<Record>, r: Option<Record>| #[trigger]
        paired(t, u, pairs, looks_up, l, r) == paired(v, u, pairs, looks_up, l, r) by {
        if r is Some {
            let kept = right_kept(u, pairs, looks_up);
            let into = match l {
                Some(l) => l,
                None => Seq::empty(),
            };
            assert forall|from: Record| #[trigger]
                put_right(t, u, kept, from, r->0, kept.len()) == put_right(
                    v,
                    u,
                    kept,
                    from,
                    r->0,
                    kept.len(),
                ) by {
                lemma_put_same(t, v, u, kept, from, r->0, kept.len());
            }
        }
    }
    assert forall|l: Record| #[trigger]
        beside_one(t, u, pairs, looks_up, rs)(l) == beside_one(v, u, pairs, looks_up, rs)(l) by {
        let f = |r: Record| matches(t, u, pairs, l, r);
        let g = |r: Record| matches(v, u, pairs, l, r);
        lemma_same_kept(rs, f, g);
        assert((|r: Record| paired(t, u, pairs, looks_up, Some(l), Some(r))) =~= (|r: Record|
            paired(v, u, pairs, looks_up, Some(l), Some(r))));
    }
    assert forall|some: Seq<Record>| #[trigger]
        inner_rows(t, u, pairs, looks_up, some, rs) == inner_rows(
            v,
            u,
            pairs,
            looks_up,
            some,
            rs,
        ) by {
        lemma_inner_of_each(t, u, pairs, looks_up, some, rs);
        lemma_inner_of_each(v, u, pairs, looks_up, some, rs);
        assert(Seq::new(some.len(), |i: int| beside_one(t, u, pairs, looks_up, rs)(some[i]))
            =~= Seq::new(some.len(), |i: int| beside_one(v, u, pairs, looks_up, rs)(some[i])));
    }
    assert forall|matched: bool| #[trigger]
        left_alone(t, u, pairs, ls, rs, matched) == left_alone(v, u, pairs, ls, rs, matched) by {
        let f = |l: Record|
            (exists|j: int| 0 <= j < rs.len() && matches(t, u, pairs, l, #[trigger] rs[j]))
                == matched;
        let g = |l: Record|
            (exists|j: int| 0 <= j < rs.len() && matches(v, u, pairs, l, #[trigger] rs[j]))
                == matched;
        assert forall|l: Record| #[trigger] f(l) == g(l) by {
            assert forall|j: int| 0 <= j < rs.len() implies matches(
                t,
                u,
                pairs,
                l,
                #[trigger] rs[j],
            ) == matches(v, u, pairs, l, rs[j]) by {}
        }
        lemma_same_kept(ls, f, g);
    }
    assert forall|matched: bool| #[trigger]
        right_alone(t, u, pairs, ls, rs, matched) == right_alone(v, u, pairs, ls, rs, matched) by {
        let f = |r: Record|
            (exists|i: int| 0 <= i < ls.len() && matches(t, u, pairs, #[trigger] ls[i], r))
                == matched;
        let g = |r: Record|
            (exists|i: int| 0 <= i < ls.len() && matches(v, u, pairs, #[trigger] ls[i], r))
                == matched;
        assert forall|r: Record| #[trigger] f(r) == g(r) by {
            assert forall|i: int| 0 <= i < ls.len() implies matches(
                t,
                u,
                pairs,
                #[trigger] ls[i],
                r,
            ) == matches(v, u, pairs, ls[i], r) by {}
        }
        lemma_same_kept(rs, f, g);
    }
    let pad = |l: Record| paired(t, u, pairs, looks_up, Some(l), None);
    let pad_v = |l: Record| paired(v, u, pairs, looks_up, Some(l), None);
    assert(pad =~= pad_v);
    let unpaired = |r: Record| paired(t, u, pairs, looks_up, None, Some(r));
    let unpaired_v = |r: Record| paired(v, u, pairs, looks_up, None, Some(r));
    assert(unpaired =~= unpaired_v);
    assert forall|kept: Seq<Record>| #[trigger]
        one_of_each_key(t, pairs, ls, kept) == one_of_each_key(v, pairs, ls, kept) by {
        assert forall|a: Record, b: Record| #[trigger]
            same_left(t, pairs, a, b) == same_left(v, pairs, a, b) by {
            assert forall|name: Text| #[trigger]
                key_value(t, a, name) == key_value(v, a, name) by {}
            assert forall|name: Text| #[trigger]
                key_value(t, b, name) == key_value(v, b, name) by {}
        }
        assert forall|l: Record| #[trigger]
            has_same_left(t, pairs, kept, l) == has_same_left(v, pairs, kept, l) by {}
    }
}

proof fn lemma_put_same(
    t: Tabled,
    v: Tabled,
    u: Tabled,
    kept: Seq<(Text, Type)>,
    into: Record,
    r: Record,
    n: nat,
)
    requires
        t.stored == v.stored,
        t.columns == v.columns,
    ensures
        put_right(t, u, kept, into, r, n) == put_right(v, u, kept, into, r, n),
    decreases n,
{
    if 0 < n <= kept.len() {
        lemma_put_same(t, v, u, kept, into, r, (n - 1) as nat);
    }
}

/// The rows of a `join` go along with those of its left side.
proof fn lemma_rows_along(
    names: Set<Text>,
    has: Tabled,
    may: Tabled,
    u: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
    ensures
        blends(
            join_rows(names, has, u, pairs, looks_up, kind),
            join_rows(names, may, u, pairs, looks_up, kind),
        ),
{
    let made = join_rows(names, may, u, pairs, looks_up, kind);
    assert forall|f: Fate<Seq<Record>>| #[trigger]
        join_rows(names, has, u, pairs, looks_up, kind)(f) implies in_any_order(made)(f) by {
        let (a, b) = choose|a: Fate<Seq<Record>>, b: Fate<Seq<Record>>| #[trigger]
            join_of(names, has, u, pairs, looks_up, kind, a, b, f);
        assert(in_any_order(may.may)(a));
        match a {
            Err(stop) => {
                lemma_stop_orders(may.may, stop);
                assert(join_of(names, may, u, pairs, looks_up, kind, a, b, f));
                assert(made(f));
                lemma_stop_orders(made, stop);
            },
            Ok(ls) => {
                let first = lemma_of_some_order(may.may, ls);
                let was = Ok::<Seq<Record>, Stop>(first);
                match b {
                    Err(stop) => {
                        assert(join_of(names, may, u, pairs, looks_up, kind, was, b, f));
                        assert(made(f));
                        lemma_stop_orders(made, stop);
                    },
                    Ok(rs) => {
                        let out = f->Ok_0;
                        lemma_joined_same(names, has, may, u, pairs, looks_up, kind, ls, rs, out);
                        let is = lemma_joined_turned(
                            names,
                            may,
                            u,
                            pairs,
                            looks_up,
                            kind,
                            first,
                            ls,
                            rs,
                            out,
                        );
                        let g = Ok::<Seq<Record>, Stop>(is);
                        assert(join_of(names, may, u, pairs, looks_up, kind, was, b, g));
                        assert(made(g));
                        lemma_some_order(made, is, out);
                    },
                }
            },
        }
    }
}

/// What `join` is, said alone: to read all the stages there are is what costs.
proof fn lemma_join_step(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Join,
    ensures
        step(q, t, s) == joined(q, t, s),
{
}

/// `join` and `lookup` go along.
pub(super) proof fn lemma_join_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        s.is is Join,
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    lemma_join_step(q, has, s);
    lemma_join_step(q, may, s);
    lemma_blends_itself(refused());
    assert(after(q, has) == after(q, may));
    if let Does::Join(j) = s.is {
        if let (Some(r), Some(on), Some(kind)) = (j.right, j.on, kind_of(j)) {
            if let Some(pairs) = pairs_of(on@) {
                let u = source(after(q, has), r);
                lemma_rows_along(q.names, has, may, u, pairs, j.looks_up, kind);
                lemma_any_along(
                    join_rows(q.names, has, u, pairs, j.looks_up, kind),
                    join_rows(q.names, may, u, pairs, j.looks_up, kind),
                );
            }
        }
    }
}

// ------------------------------------------------------------------ summarize count()
/// `count()` of a group is how many rows it has.
proof fn lemma_count_is(here: Asked, e: Expr)
    requires
        here.group matches Some(rows) && !rows.free,
        is_count(e),
    ensures
        value(here, e) == just(Value::Int(here.group->0.of.len() as int)),
        !gives_several(e),
        e.says matches Says::Call(c) && is_aggregate(c.name@),
{
    reveal(is_aggregate);
    reveal(boxed_aggregate);
    letters!["count" "arg_max" "arg_min" "argmax" "argmin" "percentiles" "take_any" "any"];
    letters!["hll_merge" "binary_all_and" "binary_all_or" "binary_all_xor" "buildschema" "make_bag"
        "make_bag_if" "make_dictionary" "make_list_with_nulls" "hll" "hll_if" "percentilesw"
        "percentilesw_array" "tdigest" "tdigest_merge" "covariance" "covarianceif" "covariancep"
        "covariancepif" "percentilew" "percentiles_array"];
    assert(value(here, e) == plain(here, e));
    assert(plain(here, e) == call(here, e));
    assert(call(here, e) == aggregate(here, e));
    assert(aggregate(here, e) =~= just(Value::Int(here.group->0.of.len() as int)));
}

/// The names of such counts are by the columns alone.
proof fn lemma_count_names(a: Tabled, b: Tabled, keys: Seq<Item>, aggs: Seq<Item>, n: nat)
    requires
        a == (Tabled { may: a.may, ..b }),
        n <= aggs.len(),
        forall|i: int| 0 <= i < aggs.len() ==> counts_rows(#[trigger] aggs[i]),
    ensures
        aggregate_names(a, keys, aggs, n) == aggregate_names(b, keys, aggs, n),
    decreases n,
{
    if n > 0 {
        lemma_count_names(a, b, keys, aggs, (n - 1) as nat);
        let it = aggs[n - 1];
        assert(counts_rows(it));
        let e = match it.gives {
            Gives::Unnamed(e) => e,
            Gives::Named(_, Some(e)) => e,
            _ => arbitrary(),
        };
        let none = Members { of: Seq::empty(), free: false };
        lemma_count_is(Asked { group: Some(none), ..arbitrary() }, e);
        if let Says::Call(c) = e.says {
            assert(one_name(a, c) == one_name(b, c));
        }
    }
}

/// What a count gives a group it gives any group of as many rows.
proof fn lemma_count_at(
    q: Asked,
    has: Tabled,
    may: Tabled,
    s: Stage,
    was: Seq<Record>,
    is: Seq<Record>,
    k: int,
    xs: Seq<Fate<Value>>,
    vs: Fate<Seq<Value>>,
)
    requires
        s.is matches Does::Summarize(aggs, _) && 0 <= k < aggs@.len() && counts_rows(aggs@[k]),
        was.len() == is.len(),
        aggregate_at(q, has, s, was, k, xs, vs),
    ensures
        aggregate_at(q, may, s, is, k, xs, vs),
{
    let it = aggregates_of(s)[k];
    let e = match it.gives {
        Gives::Unnamed(e) => e,
        Gives::Named(_, Some(e)) => e,
        _ => arbitrary(),
    };
    lemma_count_is(of_group(q, has, was), e);
    assert(one_of(in_some_order(q, has, was, e), vs));
    let v = choose|v: Fate<Value>| #[trigger]
        in_some_order(q, has, was, e)(v) && vs == match v {
            Ok(v) => Ok::<Seq<Value>, Stop>(seq![v]),
            Err(stop) => Err::<Seq<Value>, Stop>(stop),
        };
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, was.len()) && (has.sorted ==> order == places(was.len())) && value(
            of_group(q, has, in_order_of(was, order)),
            e,
        )(v);
    lemma_count_is(of_group(q, has, in_order_of(was, order)), e);
    assert(v == Ok::<Value, Stop>(Value::Int(was.len() as int)));
    let same = places(is.len());
    assert(is_order(same, is.len()));
    lemma_count_is(of_group(q, may, in_order_of(is, same)), e);
    assert(value(of_group(q, may, in_order_of(is, same)), e)(v));
    assert(in_some_order(q, may, is, e)(v));
    assert(one_of(in_some_order(q, may, is, e), vs));
}

/// No keys come to nothing at each row, and stop nothing.
proof fn lemma_no_keys(
    q: Asked,
    has: Tabled,
    may: Tabled,
    s: Stage,
    a: Seq<Record>,
    b: Seq<Record>,
    ks: Seq<Seq<Fate<Value>>>,
)
    requires
        s.is matches Does::Summarize(_, keys) && keys@.len() == 0,
        a.len() == b.len(),
        keys_at(q, has, s, b, ks),
    ensures
        keys_at(q, may, s, a, ks),
        stop_of(ks.flatten()) is None,
{
    assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).len() == 0 by {}
    lemma_flat_run(ks);
    lemma_none_run(ks);
}

/// So it is with the counts of the one group.
proof fn lemma_groups_at(
    q: Asked,
    has: Tabled,
    may: Tabled,
    s: Stage,
    a: Seq<Record>,
    b: Seq<Record>,
    groups: Seq<Seq<int>>,
    xs: Seq<Seq<Seq<Fate<Value>>>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
)
    requires
        s.is matches Does::Summarize(aggs, _) && forall|i: int|
            0 <= i < aggs@.len() ==> counts_rows(#[trigger] aggs@[i]),
        a.len() == b.len(),
        groups == seq![Seq::new(b.len(), |i: int| i)],
        vs.len() == groups.len(),
        xs.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> (#[trigger] vs[g]).len() == aggregates_of(s).len()
                && xs[g].len() == aggregates_of(s).len() && forall|k: int|
                0 <= k < aggregates_of(s).len() ==> aggregate_at(
                    q,
                    has,
                    s,
                    rows_at(b, groups[g]),
                    k,
                    xs[g][k],
                    #[trigger] vs[g][k],
                ),
    ensures
        forall|g: int|
            0 <= g < groups.len() ==> (#[trigger] vs[g]).len() == aggregates_of(s).len()
                && xs[g].len() == aggregates_of(s).len() && forall|k: int|
                0 <= k < aggregates_of(s).len() ==> aggregate_at(
                    q,
                    may,
                    s,
                    rows_at(a, groups[g]),
                    k,
                    xs[g][k],
                    #[trigger] vs[g][k],
                ),
{
    assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] vs[g]).len() == aggregates_of(
        s,
    ).len() && xs[g].len() == aggregates_of(s).len() && forall|k: int|
        0 <= k < aggregates_of(s).len() ==> aggregate_at(
            q,
            may,
            s,
            rows_at(a, groups[g]),
            k,
            xs[g][k],
            #[trigger] vs[g][k],
        ) by {
        assert forall|k: int| 0 <= k < aggregates_of(s).len() implies aggregate_at(
            q,
            may,
            s,
            rows_at(a, groups[g]),
            k,
            xs[g][k],
            #[trigger] vs[g][k],
        ) by {
            assert(aggregate_at(q, has, s, rows_at(b, groups[g]), k, xs[g][k], vs[g][k]));
            lemma_count_at(
                q,
                has,
                may,
                s,
                rows_at(b, groups[g]),
                rows_at(a, groups[g]),
                k,
                xs[g][k],
                vs[g][k],
            );
        }
    }
}

/// A `summarize` without keys, of counts, gives of rows in another order what it gives of them
/// as they were.
proof fn lemma_summary_same(
    q: Asked,
    has: Tabled,
    may: Tabled,
    s: Stage,
    names: Seq<Text>,
    a: Seq<Record>,
    b: Seq<Record>,
    ks: Seq<Seq<Fate<Value>>>,
    groups: Seq<Seq<int>>,
    xs: Seq<Seq<Seq<Fate<Value>>>>,
    vs: Seq<Seq<Fate<Seq<Value>>>>,
    f: Fate<Seq<Record>>,
)
    requires
        s.is matches Does::Summarize(aggs, keys) && keys@.len() == 0 && forall|i: int|
            0 <= i < aggs@.len() ==> counts_rows(#[trigger] aggs@[i]),
        a.len() == b.len(),
        summary_of(q, has, s, b, names, ks, groups, xs, vs, f),
    ensures
        summary_of(q, may, s, a, names, ks, groups, xs, vs, f),
{
    assert(keys_of(s).len() == 0);
    lemma_no_keys(q, has, may, s, a, b, ks);
    assert(is_grouping(ks, false, groups));
    lemma_groups_at(q, has, may, s, a, b, groups, xs, vs);
}

proof fn lemma_counts_same(
    q: Asked,
    has: Tabled,
    may: Tabled,
    s: Stage,
    names: Seq<Text>,
    a: Seq<Record>,
    b: Seq<Record>,
    f: Fate<Seq<Record>>,
)
    requires
        s.is matches Does::Summarize(aggs, keys) && keys@.len() == 0 && forall|i: int|
            0 <= i < aggs@.len() ==> counts_rows(#[trigger] aggs@[i]),
        a.len() == b.len(),
        summaries(q, has, s, names)(b)(f),
    ensures
        summaries(q, may, s, names)(a)(f),
{
    let (ks, groups, xs, vs) = choose|
        ks: Seq<Seq<Fate<Value>>>,
        groups: Seq<Seq<int>>,
        xs: Seq<Seq<Seq<Fate<Value>>>>,
        vs: Seq<Seq<Fate<Seq<Value>>>>,
    | #[trigger]
        of_as_many(b, ks, groups, xs, vs) && summary_of(q, has, s, b, names, ks, groups, xs, vs, f);
    lemma_summary_same(q, has, may, s, names, a, b, ks, groups, xs, vs, f);
    assert(of_as_many(a, ks, groups, xs, vs));
}

/// Lists of nothing are nothing in turn.
proof fn lemma_none_run<T>(of: Seq<Seq<T>>)
    requires
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).len() == 0,
    ensures
        run_on(of) == Seq::<T>::empty(),
    decreases of.len(),
{
    if of.len() > 0 {
        assert(of.last().len() == 0);
        lemma_none_run(of.drop_last());
    }
    assert(run_on(of) =~= Seq::<T>::empty());
}

/// What a `summarize` without keys is, said alone.
proof fn lemma_counts_step(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::Summarize(_, keys) && keys@.len() == 0,
    ensures
        step(q, t, s).given == t.given,
        step(q, t, s).untold == t.untold,
        !step(q, t, s).sorted,
        step(q, t, s).may == in_any_order(then(t.may, summaries(q, t, s, summary_names(t, s)))),
{
    assert(keyed_plainly(s));
    assert(step(q, t, s) == summarized(q, t, s));
}

/// `summarize count()` goes along.
pub(super) proof fn lemma_counts_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        s.is matches Does::Summarize(aggs, keys) && keys@.len() == 0 && forall|i: int|
            0 <= i < aggs@.len() ==> counts_rows(#[trigger] aggs@[i]),
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    lemma_counts_step(q, has, s);
    lemma_counts_step(q, may, s);
    let aggs = aggregates_of(s);
    lemma_count_names(has, may, keys_of(s), aggs, aggs.len());
    let names = summary_names(has, s);
    assert(names == summary_names(may, s));
    let make = summaries(q, has, s, names);
    let theirs = summaries(q, may, s, names);
    assert forall|a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>|
        #![trigger as_often(a, b), make(b)(f)]
        as_often(a, b) && make(b)(f) implies theirs(a)(f) by {
        lemma_same_len(a, b);
        lemma_counts_same(q, has, may, s, names, a, b, f);
    }
    lemma_within(has.may, may.may, make, theirs);
}

/// A step that allows of rows in another order what another allows of them goes along.
proof fn lemma_within(
    has: Rows,
    may: Rows,
    make: spec_fn(Seq<Record>) -> Rows,
    theirs: spec_fn(Seq<Record>) -> Rows,
)
    requires
        blends(has, may),
        forall|a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>|
            #![trigger as_often(a, b), make(b)(f)]
            as_often(a, b) && make(b)(f) ==> theirs(a)(f),
    ensures
        blends(in_any_order(then(has, make)), in_any_order(then(may, theirs))),
{
    let (x, y) = (then(has, make), then(may, theirs));
    assert forall|f: Fate<Seq<Record>>| #[trigger] x(f) implies in_any_order(y)(f) by {
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            has(g) && match g {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => make(rows)(f),
            };
        assert(in_any_order(may)(g));
        match g {
            Err(stop) => {
                lemma_stop_orders(may, stop);
                assert(may(g));
                assert(y(f));
            },
            Ok(b) => {
                let a = lemma_of_some_order(may, b);
                assert(may(Ok(a)));
                assert(theirs(a)(f));
                assert(y(f));
            },
        }
        lemma_blends_itself(y);
    }
    lemma_any_along(x, y);
}

// ------------------------------------------------------------------ examples
/// A column comes to a value: it stops nothing.
proof fn lemma_name_gives(here: Asked, e: Expr)
    requires
        e.says matches Says::Name(n) && found(here.columns, n.text@) is Some,
    ensures
        forall|f: Fate<Value>| #[trigger] value(here, e)(f) ==> f is Ok,
{
}

/// What a column listed alone gives of a row, it gives of that row wherever it stands.
proof fn lemma_name_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    name: Expr,
    a: Seq<Record>,
    i: int,
    b: Seq<Record>,
    k: int,
    g: Fate<Seq<Record>>,
)
    requires
        items_of(s).len() == 1,
        items_of(s)[0].gives == Gives::Unnamed(name),
        name.says matches Says::Name(n) && found(t.columns, n.text@) is Some,
        0 <= i < a.len() && 0 <= k < b.len() && a[i] == b[k],
        items_each(q, t, s)(a)(i, g),
    ensures
        items_each(q, t, s)(b)(k, g),
{
    let vs = choose|vs: Seq<Fate<Value>>|
        items_at(q, t, s, a, i, vs) && is_made(s, g, #[trigger] item_row(t, s, a[i], vs));
    assert(value(at_row(q, t, a, i), name) =~= value(at_row(q, t, b, k), name));
    assert(items_at(q, t, s, b, k, vs));
    assert(is_made(s, g, item_row(t, s, b[k], vs)));
}

/// And it stops nothing.
proof fn lemma_name_stops(
    q: Asked,
    t: Tabled,
    s: Stage,
    name: Expr,
    a: Seq<Record>,
    i: int,
    g: Fate<Seq<Record>>,
)
    requires
        items_of(s).len() == 1,
        items_of(s)[0].gives == Gives::Unnamed(name),
        name.says matches Says::Name(n) && found(t.columns, n.text@) is Some,
        items_each(q, t, s)(a)(i, g),
    ensures
        g is Ok,
{
    let vs = choose|vs: Seq<Fate<Value>>|
        items_at(q, t, s, a, i, vs) && is_made(s, g, #[trigger] item_row(t, s, a[i], vs));
    lemma_name_gives(at_row(q, t, a, i), name);
    assert(value(at_row(q, t, a, i), name)(vs[0]));
    reveal_with_fuel(each, 2);
    assert(outcomes::in_order(vs) is Ok);
}

/// `distinct name` after a `sort` makes the same of rows in another order.
proof fn check_a_distinct_commutes(q: Asked, t: Tabled, s: Stage, of: Vec<Item>, name: Expr)
    requires
        s.is == Does::Distinct(false, of),
        of@.len() == 1,
        of@[0].gives == Gives::Unnamed(name),
        name.says matches Says::Name(n) && found(t.columns, n.text@) == Some(Type::Str),
    ensures
        commutes(q, t, s),
{
    let one = items_each(q, t, s);
    assert forall|a: Seq<Record>, i: int, b: Seq<Record>, k: int, g: Fate<Seq<Record>>|
        #![trigger one(a)(i, g), one(b)(k, g)]
        0 <= i < a.len() && 0 <= k < b.len() && a[i] == b[k] && one(a)(i, g) implies one(b)(
        k,
        g,
    ) by {
        lemma_name_row(q, t, s, name, a, i, b, k, g);
    }
    assert forall|a: Seq<Record>, i: int, g: Fate<Seq<Record>>| #[trigger]
        one(a)(i, g) && 0 <= i < a.len() implies (g matches Err(stop) ==> stop is Row) by {
        lemma_name_stops(q, t, s, name, a, i, g);
    }
}

/// `top 3 by a` after a `sort` does, too.
proof fn check_a_top_commutes(q: Asked, t: Tabled, s: Stage, n: Expr, by: Sort, e: Expr)
    requires
        s.is matches Does::Top(count, sorts) && count == Some(n) && sorts@ == seq![by],
        by.by == Some(e),
        e.says matches Says::Name(name) && found(t.columns, name.text@) == Some(Type::Long),
    ensures
        commutes(q, t, s),
{
}

/// `join` and `lookup` of the sorted table do, whatever they are joined to.
proof fn check_a_join_commutes(q: Asked, t: Tabled, s: Stage, j: Join)
    requires
        s.is == Does::Join(j),
    ensures
        commutes(q, t, s),
{
}

/// `summarize count()` does.
proof fn check_a_count_commutes(
    q: Asked,
    t: Tabled,
    s: Stage,
    aggs: Vec<Item>,
    keys: Vec<Item>,
    e: Expr,
)
    requires
        s.is == Does::Summarize(aggs, keys),
        keys@.len() == 0,
        aggs@.len() == 1,
        aggs@[0].gives == Gives::Unnamed(e),
        is_count(e),
    ensures
        commutes(q, t, s),
{
}

} // verus!
