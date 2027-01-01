//! The stages after a `sort` that do not go row by row (#5243): each makes of the rows in
//! another order what it allows of them as KQL has them.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each, is_order};
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::super::cut::{keeps_so_many, lemma_written_count};
use super::super::meaning::tables::named::{
    gives_many, is_made, item_row, items_at, items_of, made_rows, refuses_items,
};
use super::super::meaning::tables::rows::{
    Rows, exactly, in_any_order, in_order_of, names_of, only_columns, refused, reorders, then,
};
use super::super::meaning::tables::shapes::item_types;
use super::super::meaning::tables::{
    after, at_row, comes_before, count_of, deduplicated, distinct, distinct_of, has_same,
    in_keys_order, in_sorted_order, is_of_one, keyed, on_row, projected, same_in, sorted_of,
    sorts_of, step, taken, ways_of,
};
use super::super::meaning::{Asked, Tabled, found, value};
use super::super::tree::{Does, Expr, Gives, Item, Says, Sort, Stage};
use super::super::types::Type;
use super::{
    alone, blends, commutes, is_column, items_each, lemma_blends_itself, lemma_in_order,
    lemma_items_along, lemma_no_stop, lemma_of_some_order, lemma_some_order, lemma_stop_orders,
    lemma_then_along,
};
use crate::told::orders::{
    as_often, lemma_same_has, lemma_same_len, lemma_same_turned, lemma_turned_back,
    lemma_turned_same, lemma_turned_twice, turned,
};
use crate::told::outcomes;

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
        s.is matches Does::Top(_, Some(by)) && by.by matches Some(e) && is_column(t, e),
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
        if let Does::Top(_, Some(by)) = s.is {
            lemma_name_gives(on_row(q, t, b[i]), by.by->0);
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
        s.is matches Does::Top(_, Some(by)) && by.by matches Some(e) && is_column(has, e),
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
        s.is matches Does::Top(n, Some(by)) && by.by is Some && count_of(after(q, t), n) is Some,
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
        s.is matches Does::Top(n, Some(by)) && by.by matches Some(e) && is_column(has, e)
            && keeps_so_many(n),
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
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

// ------------------------------------------------------------------ examples
/// A column comes to a value: it stops nothing.
proof fn lemma_name_gives(here: Asked, e: Expr)
    requires
        e.says matches Says::Name(n) && found(here.columns, n.text@) is Some,
    ensures
        forall|f: Fate<Value>| #[trigger] value(here, e)(f) ==> f is Ok,
{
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
        0 <= i < a.len() && 0 <= k < b.len() && a[i] == b[k] && #[trigger] one(a)(
            i,
            g,
        ) implies #[trigger] one(b)(k, g) by {
        let vs = choose|vs: Seq<Fate<Value>>|
            items_at(q, t, s, a, i, vs) && is_made(s, g, #[trigger] item_row(t, s, a[i], vs));
        assert(value(at_row(q, t, a, i), name) =~= value(at_row(q, t, b, k), name));
        assert(items_at(q, t, s, b, k, vs));
        assert(is_made(s, g, item_row(t, s, b[k], vs)));
    }
    assert forall|a: Seq<Record>, i: int, g: Fate<Seq<Record>>| #[trigger]
        one(a)(i, g) && 0 <= i < a.len() implies (g matches Err(stop) ==> stop is Row) by {
        let vs = choose|vs: Seq<Fate<Value>>|
            items_at(q, t, s, a, i, vs) && is_made(s, g, #[trigger] item_row(t, s, a[i], vs));
        lemma_name_gives(at_row(q, t, a, i), name);
        assert(value(at_row(q, t, a, i), name)(vs[0]));
        reveal_with_fuel(each, 2);
        assert(outcomes::in_order(vs) is Ok);
    }
}

/// `top 3 by a` after a `sort` does, too.
proof fn check_a_top_commutes(q: Asked, t: Tabled, s: Stage, n: Expr, by: Sort, e: Expr)
    requires
        s.is == Does::Top(Some(n), Some(by)),
        by.by == Some(e),
        e.says matches Says::Name(name) && found(t.columns, name.text@) == Some(Type::Long),
    ensures
        commutes(q, t, s),
{
}

} // verus!
