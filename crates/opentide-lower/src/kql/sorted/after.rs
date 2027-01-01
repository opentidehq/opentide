//! The stages after a `sort` that do not go row by row (#5243): each makes of the rows in
//! another order what it allows of them as KQL has them.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each};
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::super::meaning::tables::named::{
    gives_many, is_made, item_row, items_at, items_of, made_rows, refuses_items,
};
use super::super::meaning::tables::rows::{
    Rows, in_any_order, names_of, only_columns, refused, reorders, then,
};
use super::super::meaning::tables::shapes::item_types;
use super::super::meaning::tables::{
    at_row, deduplicated, distinct, distinct_of, has_same, is_of_one, on_row, projected, same_in,
    step,
};
use super::super::meaning::{Asked, Tabled, found, value};
use super::super::tree::{Does, Expr, Gives, Item, Says, Stage};
use super::super::types::Type;
use super::{
    alone, blends, commutes, items_each, lemma_blends_itself, lemma_in_order, lemma_items_along,
    lemma_of_some_order, lemma_some_order, lemma_stop_orders, lemma_then_along,
};
use crate::told::orders::{as_often, lemma_same_has, lemma_turned_same};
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

} // verus!
