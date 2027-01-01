//! `union kind=inner` (#5243): the columns that every table has, and the rows of those alone.
//!
//! The walk is that of any `union` ([`super::united`]). Covered is one whose tables have all
//! their columns known, some column in common, and none of whose shared columns has a `.` in its name: where a row
//! does not have such a one, the name reads a part of another column.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Scope, Stop, Table as Tuples, as_map};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::nodes;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use vstd::prelude::*;

use super::meaning::tables::joined::{clashes, columns_for, columns_until, in_all, union_columns};
use super::meaning::tables::named::same_but_nulls;
use super::meaning::tables::rows::{names_of, only_columns};
use super::meaning::tables::{Kept, kept_value};
use super::narrowed::lemma_only;
use super::projected::lemma_held;
use super::staged::bare_rows;
use super::types::Type;
use super::united::{lemma_set_has, lemma_until, merges, set_of};
use crate::esql::value::doubled;
use crate::told::applied::{
    lemma_filter_in_order, lemma_less_map, lemma_over_in_order, lemma_over_map,
    lemma_with_in_order, less,
};
use crate::told::rows::lemma_map_on;

verus! {

// ------------------------------------------------------------------ the columns
/// Whether every one of some tables has a column, by its name.
pub(in crate::kql) open spec fn held(of: Seq<Seq<(Text, Type)>>) -> spec_fn((Text, Type)) -> bool {
    |c: (Text, Type)| in_all(of, c.0)
}

/// Where no name has two types, `kind=inner` keeps of the columns of a `union` those that
/// every table has, as they are.
pub(in crate::kql) proof fn lemma_shared_filter(of: Seq<Seq<(Text, Type)>>, out: Seq<(Text, Type)>)
    requires
        merges(of, of.len(), 0, out),
        forall|name: Text| !#[trigger] clashes(of, name),
    ensures
        union_columns(of, true) == out.filter(held(of)),
        forall|k: int|
            0 <= k < out.filter(held(of)).len() ==> out.contains(
                #[trigger] out.filter(held(of))[k],
            ),
        forall|a: int, b: int|
            0 <= a < b < out.filter(held(of)).len() ==> (#[trigger] out.filter(held(of))[a]).0 != (
            #[trigger] out.filter(held(of))[b]).0,
{
    assert(names_of(out).len() == out.len());
    lemma_shared_until(of, out, out.len());
    assert(out.take(out.len() as int) =~= out);
}

/// The same of the first `n` names.
proof fn lemma_shared_until(of: Seq<Seq<(Text, Type)>>, out: Seq<(Text, Type)>, n: nat)
    requires
        merges(of, of.len(), 0, out),
        forall|name: Text| !#[trigger] clashes(of, name),
        n <= out.len(),
    ensures
        columns_until(of, true, n) == out.take(n as int).filter(held(of)),
        forall|k: int|
            0 <= k < out.take(n as int).filter(held(of)).len() ==> exists|m: int|
                0 <= m < n && out[m] == #[trigger] out.take(n as int).filter(held(of))[k],
        forall|a: int, b: int|
            0 <= a < b < out.take(n as int).filter(held(of)).len() ==> (#[trigger] out.take(
                n as int,
            ).filter(held(of))[a]).0 != (#[trigger] out.take(n as int).filter(held(of))[b]).0,
    decreases n,
{
    reveal(Seq::filter);
    if n == 0 {
        assert(out.take(0) =~= Seq::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_shared_until(of, out, m);
        lemma_until(of, out, m);
        lemma_until(of, out, n);
        let c = out[n - 1];
        assert(names_of(out)[n - 1] == c.0);
        let (was, is) = (columns_until(of, false, m), columns_until(of, false, n));
        let one = columns_for(of, c.0, false);
        assert(is == was + one);
        assert(one =~= seq![c]) by {
            assert(one =~= is.subrange(was.len() as int, is.len() as int));
        }
        assert(columns_for(of, c.0, true) =~= if in_all(of, c.0) {
            seq![c]
        } else {
            Seq::empty()
        });
        let (before, now) = (out.take(m as int), out.take(n as int));
        assert(now.drop_last() =~= before);
        assert(now.last() == c);
        let (left, more) = (before.filter(held(of)), now.filter(held(of)));
        assert(more =~= if in_all(of, c.0) {
            left.push(c)
        } else {
            left
        });
        assert(columns_until(of, true, n) =~= more);
        assert forall|k: int| 0 <= k < more.len() implies exists|j: int|
            0 <= j < n && out[j] == #[trigger] more[k] by {
            if k < left.len() {
                assert(more[k] == left[k]);
            } else {
                assert(out[n - 1] == more[k]);
            }
        }
        assert forall|a: int, b: int| 0 <= a < b < more.len() implies (#[trigger] more[a]).0 != (
        #[trigger] more[b]).0 by {
            assert(more[a] == left[a]);
            if b < left.len() {
                assert(more[b] == left[b]);
            } else {
                let j = choose|j: int| 0 <= j < m && out[j] == left[a];
                assert(out[j].0 != out[n - 1].0);
            }
        }
    }
}

// ------------------------------------------------------------------ the rows
/// A row of the columns with these names, as a module keeps them.
pub(in crate::kql) open spec fn kept_of(row: Record, names: Seq<Text>) -> Record {
    row.filter(|c: (Text, Value)| names.contains(c.0))
}

/// The same of each of some rows.
pub(in crate::kql) open spec fn kept_rows(names: Seq<Text>, rows: Seq<Record>) -> Seq<Record> {
    rows.map_values(|row: Record| kept_of(row, names))
}

/// Whether each of some names is one that a module writes once and that reads a column.
pub(in crate::kql) open spec fn all_simple(names: Seq<Text>) -> bool {
    forall|c: Text| #[trigger] names.contains(c) ==> doubled(c) == c && !c.contains('.')
}

/// Whether each of some columns that are set is a text of these names, read from itself.
pub(in crate::kql) open spec fn texts_of(kept: Seq<Kept>, names: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < kept.len() ==> {
            &&& (#[trigger] kept[i]).is_text
            &&& kept[i].of == kept[i].name
            &&& names.contains(kept[i].name)
        }
}

/// A row of some columns alone is in order.
proof fn lemma_only_in_order(row: Record, names: Seq<Text>)
    ensures
        in_order(only_columns(Map::empty(), row, names)),
    decreases names.len(),
{
    if names.len() > 0 {
        let rest = names.drop_last();
        lemma_only_in_order(row, rest);
        let name = super::meaning::kept_as(Map::empty(), names.last());
        lemma_with_in_order(
            only_columns(Map::empty(), row, rest),
            name,
            column(Value::Map(row), name),
        );
    }
}

/// What the module keeps of a row, and what the meaning's row of those columns has.
proof fn lemma_both(row: Record, names: Seq<Text>)
    requires
        in_order(row),
        all_simple(names),
    ensures
        in_order(kept_of(row, names)),
        in_order(only_columns(Map::empty(), row, names)),
        forall|c: Text| #[trigger]
            as_map(kept_of(row, names)).contains_key(c) <==> as_map(row).contains_key(c)
                && names.contains(c),
        forall|c: Text|
            as_map(kept_of(row, names)).contains_key(c) ==> #[trigger] as_map(
                kept_of(row, names),
            )[c] == as_map(row)[c],
        forall|c: Text| #[trigger]
            as_map(only_columns(Map::empty(), row, names)).contains_key(c) <==> names.contains(c),
        forall|c: Text|
            names.contains(c) ==> #[trigger] as_map(only_columns(Map::empty(), row, names))[c]
                == column(Value::Map(row), c),
        forall|c: Text| #[trigger]
            names.contains(c) ==> column(Value::Map(kept_of(row, names)), c) == column(
                Value::Map(only_columns(Map::empty(), row, names)),
                c,
            ),
{
    let x = kept_of(row, names);
    let y = only_columns(Map::empty(), row, names);
    let gone = |c: Text| !names.contains(c);
    let left = |c: (Text, Value)| !gone(c.0);
    let same = |c: (Text, Value)| names.contains(c.0);
    assert(left =~= same);
    assert(x == less(row, gone));
    lemma_less_map(row, gone);
    lemma_filter_in_order(row, same);
    lemma_only_in_order(row, names);
    lemma_only(row, names);
    assert forall|c: Text| names.contains(c) implies #[trigger] as_map(y)[c] == column(
        Value::Map(row),
        c,
    ) by {
        assert(as_map(y).contains_key(c));
    }
    assert forall|c: Text| #[trigger] names.contains(c) implies column(Value::Map(x), c) == column(
        Value::Map(y),
        c,
    ) by {
        lemma_held(row, c);
        lemma_held(x, c);
        lemma_held(y, c);
        assert(as_map(x).contains_key(c) == as_map(row).contains_key(c));
        assert(as_map(y).contains_key(c));
    }
}

/// With its texts set, the row that a module keeps is the meaning's.
pub(in crate::kql) proof fn lemma_shared_row(row: Record, names: Seq<Text>, kept: Seq<Kept>)
    requires
        in_order(row),
        all_simple(names),
        texts_of(kept, names),
    ensures
        in_order(kept_of(row, names)),
        same_but_nulls(
            over(kept_of(row, names), set_of(kept, kept_of(row, names))),
            over(
                only_columns(Map::empty(), row, names),
                set_of(kept, only_columns(Map::empty(), row, names)),
            ),
        ),
{
    let x = kept_of(row, names);
    let y = only_columns(Map::empty(), row, names);
    lemma_both(row, names);
    let set = set_of(kept, x);
    assert(set =~= set_of(kept, y)) by {
        assert forall|k: int| 0 <= k < kept.len() implies kept_value(#[trigger] kept[k], x)
            == kept_value(kept[k], y) by {
            assert(names.contains(kept[k].name));
        }
    }
    let (a, b) = (over(x, set), over(y, set));
    lemma_over_in_order(x, set);
    lemma_over_map(x, set);
    lemma_over_map(y, set);
    assert forall|c: Text| #[trigger] as_map(a).contains_key(c) implies as_map(b).contains_key(c)
        && as_map(a)[c] == as_map(b)[c] by {
        if !as_map(set).contains_key(c) {
            assert(as_map(x).contains_key(c));
            assert(names.contains(c));
            lemma_held(row, c);
        }
    }
    assert forall|c: Text| #[trigger]
        as_map(b).contains_key(c) && !as_map(a).contains_key(c) implies one(as_map(b)[c]) is Missing
        && !c.contains('.') by {
        assert(names.contains(c));
        assert(!as_map(x).contains_key(c));
        lemma_held(row, c);
    }
}

/// So is that row as the module keeps it, where it has every text already.
pub(in crate::kql) proof fn lemma_shared_alone(row: Record, names: Seq<Text>, kept: Seq<Kept>)
    requires
        in_order(row),
        all_simple(names),
        texts_of(kept, names),
        forall|i: int|
            0 <= i < kept.len() ==> as_map(row).contains_key((#[trigger] kept[i]).name) && !(one(
                as_map(row)[kept[i].name],
            ) is Missing),
    ensures
        same_but_nulls(
            kept_of(row, names),
            over(
                only_columns(Map::empty(), row, names),
                set_of(kept, only_columns(Map::empty(), row, names)),
            ),
        ),
{
    let x = kept_of(row, names);
    let y = only_columns(Map::empty(), row, names);
    lemma_both(row, names);
    let set = set_of(kept, y);
    let b = over(y, set);
    lemma_over_map(y, set);
    assert(set.take(kept.len() as int) =~= set);
    assert forall|c: Text| #[trigger] as_map(set).contains_key(c) implies as_map(x).contains_key(c)
        && as_map(set)[c] == one(as_map(x)[c]) by {
        lemma_set_has(kept, y, c, kept.len());
        let i = choose|i: int| 0 <= i < kept.len() && (#[trigger] kept[i]).name == c;
        assert(names.contains(c));
        assert(as_map(row).contains_key(c) && !(one(as_map(row)[c]) is Missing));
        lemma_held(row, c);
        lemma_held(y, c);
    }
    assert forall|c: Text| #[trigger] as_map(x).contains_key(c) implies as_map(b).contains_key(c)
        && (as_map(x)[c] == as_map(b)[c] || one(as_map(x)[c]) == as_map(b)[c]) by {
        assert(names.contains(c));
        lemma_held(row, c);
        assert(as_map(y).contains_key(c));
    }
    assert forall|c: Text| #[trigger]
        as_map(b).contains_key(c) && !as_map(x).contains_key(c) implies one(as_map(b)[c]) is Missing
        && !c.contains('.') by {
        assert(!as_map(set).contains_key(c));
        assert(names.contains(c));
        lemma_held(row, c);
    }
}

// ------------------------------------------------------------------ the plan
/// A `map` that sets nothing and keeps some columns gives those of each row.
pub(in crate::kql) proof fn lemma_kept_here(w: World, p: means_as::Plan, at: Scope)
    requires
        p matches means_as::Plan::Map { set, keep, drop, .. } && set.len() == 0 && (
        keep matches Some(all) && all.like.len() == 0) && drop.names.len() == 0 && drop.like.len()
            == 0,
    ensures
        match table(w, *p->Map_input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Tuples, Stop>(stop),
            Ok(rows) => table(w, p, at) matches Ok(got) && bare_rows(got) == kept_rows(
                (p->Map_keep->0).names,
                bare_rows(rows),
            ),
        },
{
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let names = (keep->0).names;
        let values = |row: Record| Seq::<Value>::empty();
        let good = |row: Record| true;
        lemma_map_on(w, p, at, values, good);
        if let Ok(before) = table(w, *input, at.part(0)) {
            let after = table(w, p, at)->Ok_0;
            let want = kept_rows(names, bare_rows(before));
            assert forall|i: int| 0 <= i < want.len() implies #[trigger] bare_rows(after)[i]
                == want[i] by {
                let row = before[i].row;
                assert(bare_rows(before)[i] == row);
                let stays = |c: (Text, Value)|
                    !nodes::names_it(drop, c.0) && match keep {
                        Some(of) => nodes::names_it(of, c.0),
                        None => true,
                    };
                let named = |c: (Text, Value)| names.contains(c.0);
                assert forall|c: (Text, Value)| #[trigger] stays(c) == named(c) by {
                    assert(!drop.names.contains(c.0));
                }
                assert(stays =~= named);
                assert(Seq::new(set.len(), |k: int| (set[k].0, values(row)[k])) =~= Seq::empty());
            }
            assert(bare_rows(after) =~= want);
        }
    }
}

} // verus!
