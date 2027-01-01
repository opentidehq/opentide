//! `mv-expand … limit` without an index (#5243): the lowering numbers the elements under a name
//! that no query has, and takes that column away again. What is left is what the stage gives.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, as_map, each_row};
use opentide_semantics::value::{Record, Text, Value, holds, place, with};
use vstd::prelude::*;

use super::abreast::all_without;
use super::beside::{cell, lemma_found_has, lemma_without, without};
use super::cast::{index_apart, names_apart};
use super::extended::lemma_found_set;
use super::meaning::tables::expanded::{
    expand_at, expand_of, expand_rows, expanded, expanded_columns, expanded_row, expands,
    expansion, list_name, list_values, listed_columns, listed_row, rows_expanded, well_listed,
};
use super::meaning::tables::rows::{has_column, picks, row_by_row, set_column, then};
use super::meaning::{Asked, Tabled, found};
use super::spread::name_of;
use super::staged::{all_fit, fits_row};
use super::tree::{Does, Expand, Stage};
use super::types::Type;
use crate::told::applied::lemma_keys;

verus! {

/// The name of the column that numbers the elements where the query gives it none.
pub(in crate::kql) open spec fn hidden() -> Text {
    "index::1"@
}

/// A module has that name as it is.
pub(in crate::kql) proof fn lemma_hidden_plain()
    ensures
        crate::esql::value::doubled(hidden()) == hidden(),
{
    reveal_strlit("index::1");
}

/// A name that is neither a column's nor a list's is none of what the lists make.
pub(in crate::kql) proof fn lemma_none_listed(t: Tabled, x: Expand, h: Text, k: nat)
    requires
        names_apart(t, x),
        k <= x.lists@.len(),
        !has_column(t.columns, h),
        forall|k: int| 0 <= k < x.lists@.len() ==> name_of((#[trigger] x.lists@[k]).0) != h,
    ensures
        !has_column(listed_columns(t, x, k), h),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_none_listed(t, x, h, m);
        let before = listed_columns(t, x, m);
        let one = x.lists@[m as int];
        lemma_found_has(before, h);
        lemma_found_has(listed_columns(t, x, k), h);
        lemma_found_set(before, name_of(one.0), super::spread::asked_as(one.1), h);
    }
}

/// The same rows without one column, or the same stop.
pub(in crate::kql) open spec fn dropped(h: Text, f: Fate<Seq<Record>>) -> Fate<Seq<Record>> {
    match f {
        Ok(rows) => Ok(all_without(rows, seq![h])),
        Err(stop) => Err(stop),
    }
}

/// A record without a name, and one value after it.
proof fn lemma_one_more(rest: Record, last: (Text, Value), h: Text)
    ensures
        without(rest.push(last), seq![h]) == if last.0 == h {
            without(rest, seq![h])
        } else {
            without(rest, seq![h]).push(last)
        },
{
    reveal(Seq::filter);
    assert(seq![h][0] == h);
    assert(rest.push(last).drop_last() =~= rest);
    assert(seq![h].contains(last.0) == (last.0 == h));
}

/// A record that does not hold a name is itself without it, and so is one where it is set.
proof fn lemma_never_there(r: Record, h: Text, v: Value)
    requires
        !holds(r, h),
    ensures
        without(r, seq![h]) == r,
        without(with(r, h, v), seq![h]) == r,
    decreases r.len(),
{
    let all = with(r, h, v);
    lemma_one_more(r, (h, v), h);
    if r.len() == 0 {
        assert(without(r, seq![h]) =~= r) by {
            reveal(Seq::filter);
        }
        assert(all =~= r.push((h, v)));
    } else {
        let (rest, last) = (r.drop_last(), r.last());
        assert(last.0 != h && !holds(rest, h));
        assert(rest.push(last) =~= r);
        lemma_never_there(rest, h, v);
        lemma_one_more(rest, last, h);
        lemma_one_more(with(rest, h, v), last, h);
        lemma_one_more(rest, (h, v), h);
        if opentide_semantics::value::texts(last.0, h) is Tied {
            opentide_semantics::records::lemma_texts(last.0, h);
        }
    }
}

/// Rows in turn without a column are those of each in turn without it.
proof fn lemma_dropped_each(
    h: Text,
    n: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] g(i) == dropped(h, f(i)),
    ensures
        each_row(n, g) == dropped(h, each_row(n, f)),
    decreases n,
{
    if n > 0 {
        lemma_dropped_each(h, (n - 1) as nat, f, g);
        assert(g(n - 1) == dropped(h, f(n - 1)));
        if let (Ok(a), Ok(b)) = (each_row((n - 1) as nat, f), f(n - 1)) {
            assert(all_without(a + b, seq![h]) =~= all_without(a, seq![h]) + all_without(
                b,
                seq![h],
            ));
        }
    } else {
        assert(all_without(Seq::empty(), seq![h]) =~= Seq::empty());
    }
}

/// Whether the second stage is the first with a number under this name.
pub(in crate::kql) open spec fn numbered(x: Expand, y: Expand, h: Text) -> bool {
    &&& x.index is None
    &&& y == (Expand { index: y.index, ..x })
    &&& y.index matches Some(index) && index@ == h
}

/// The lists are set the same, and never under the hidden name.
proof fn lemma_listed_same(
    t: Tabled,
    x: Expand,
    y: Expand,
    h: Text,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
)
    requires
        numbered(x, y, h),
        names_apart(t, x),
        index_apart(y),
        k <= x.lists@.len(),
        !holds(row, h),
    ensures
        listed_row(t, x, row, cs, j, k) == listed_row(t, y, row, cs, j, k),
        listed_columns(t, x, k) == listed_columns(t, y, k),
        !holds(listed_row(t, x, row, cs, j, k), h),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_listed_same(t, x, y, h, row, cs, j, m);
        assert(x.lists@[m as int] == y.lists@[m as int]);
        assert(name_of(y.lists@[m as int].0) != h);
        opentide_semantics::kept_columns::lemma_with(
            listed_row(t, x, row, cs, j, m),
            name_of(x.lists@[m as int].0),
            cs[m as int][j]->Ok_0,
            h,
        );
    }
}

/// What a row gives with the number is what it gives without, once the number is gone.
proof fn lemma_one_dropped(
    q: Asked,
    t: Tabled,
    s: Stage,
    z: Stage,
    x: Expand,
    y: Expand,
    h: Text,
    row: Record,
    g: Fate<Seq<Record>>,
)
    requires
        s.is == Does::Expand(x),
        z.is == Does::Expand(y),
        numbered(x, y, h),
        names_apart(t, x),
        index_apart(y),
        crate::esql::value::doubled(h) == h,
        !holds(row, h),
        expands(q, t, z, row, g),
    ensures
        expands(q, t, s, row, dropped(h, g)),
{
    assert(expand_of(s) == Some(x) && expand_of(z) == Some(y));
    assert(exists|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
        list_values(q, t, z, row, vs) && #[trigger] expansion(q, t, y, row, vs, cs, g));
    let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
        list_values(q, t, z, row, vs) && #[trigger] expansion(q, t, y, row, vs, cs, g);
    let n = x.lists@.len();
    assert(list_values(q, t, s, row, vs));
    let (a, b) = (rows_expanded(t, y, row, cs, n), rows_expanded(t, x, row, cs, n));
    assert forall|j: int| #[trigger] b(j) == dropped(h, a(j)) by {
        lemma_listed_same(t, x, y, h, row, cs, j, n);
        let listed = listed_row(t, x, row, cs, j, n);
        lemma_never_there(listed, h, Value::Int(j));
        if a(j) is Ok {
            assert(expanded_row(t, y, row, cs, j, n) == with(listed, h, Value::Int(j)));
            assert(all_without(a(j)->Ok_0, seq![h]) =~= seq![listed]);
        }
    }
    if !(exists|k: int| 0 <= k < n && (#[trigger] vs[k]) is Err) {
        let lists = Seq::new(
            n,
            |k: int| super::meaning::tables::expanded::elements(vs[k]->Ok_0, x.as_arrays),
        );
        let many = super::meaning::tables::expanded::longest(
            lists,
            super::meaning::tables::count_of(super::meaning::tables::after(q, t), x.limit),
        );
        assert(lists =~= Seq::new(
            n,
            |k: int| super::meaning::tables::expanded::elements(vs[k]->Ok_0, y.as_arrays),
        ));
        lemma_dropped_each(h, many, a, b);
    }
    assert(expansion(q, t, x, row, vs, cs, dropped(h, g)));
    assert(list_values(q, t, s, row, vs) && expansion(
        q,
        t,
        expand_of(s)->0,
        row,
        vs,
        cs,
        dropped(h, g),
    ));
}

/// The rows that the stage with the number allows are those of the stage without, once the
/// number is gone.
pub(in crate::kql) proof fn lemma_dropped(
    q: Asked,
    t: Tabled,
    s: Stage,
    z: Stage,
    x: Expand,
    y: Expand,
    h: Text,
    f: Fate<Seq<Record>>,
)
    requires
        s.is == Does::Expand(x),
        z.is == Does::Expand(y),
        numbered(x, y, h),
        !x.as_arrays,
        well_listed(t, x),
        names_apart(t, x),
        index_apart(y),
        crate::esql::value::doubled(h) == h,
        !has_column(listed_columns(t, x, x.lists@.len()), h),
        forall|rows: Seq<Record>, i: int|
            (t.may)(Ok::<Seq<Record>, Stop>(rows)) && 0 <= i < rows.len() ==> !holds(
                #[trigger] rows[i],
                h,
            ),
        (expanded(q, t, z).may)(f),
        f matches Ok(rows) ==> all_fit(q, expanded(q, t, z), rows),
    ensures
        (expanded(q, t, s).may)(dropped(h, f)),
        dropped(h, f) matches Ok(rows) ==> all_fit(q, expanded(q, t, s), rows),
{
    assert(well_listed(t, y)) by {
        assert forall|k: int| 0 <= k < y.lists@.len() implies list_name(
            t,
            (#[trigger] y.lists@[k]).0,
        ) is Some by {
            assert(x.lists@[k] == y.lists@[k]);
        }
    }
    let (u, v) = (expanded(q, t, s), expanded(q, t, z));
    let g = choose|g: Fate<Seq<Record>>| #[trigger]
        (t.may)(g) && match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => expand_rows(q, t, z)(rows)(f),
        };
    if let Ok(rows) = g {
        let one = expand_at(q, t, z, rows);
        assert(row_by_row(rows.len(), one)(f));
        let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
            picks(rows.len(), one, pick, f);
        let less = |i: int| dropped(h, pick(i));
        assert forall|i: int| 0 <= i < rows.len() implies expand_at(q, t, s, rows)(
            i,
            #[trigger] less(i),
        ) by {
            assert(one(i, pick(i)));
            assert(!holds(rows[i], h));
            lemma_one_dropped(q, t, s, z, x, y, h, rows[i], pick(i));
        }
        lemma_dropped_each(h, rows.len(), pick, less);
        assert(picks(rows.len(), expand_at(q, t, s, rows), less, dropped(h, f)));
        assert(expand_rows(q, t, s)(rows)(dropped(h, f)));
    }
    assert(then(t.may, expand_rows(q, t, s))(dropped(h, f)));
    if let Ok(made) = f {
        let n = x.lists@.len();
        let listed = listed_columns(t, x, n);
        lemma_columns_same(t, x, y, h, n);
        assert(u.columns == listed);
        assert(v.columns == set_column(listed, h, Type::Long));
        let out = all_without(made, seq![h]);
        assert forall|i: int| 0 <= i < out.len() implies fits_row(q, u, #[trigger] out[i]) by {
            assert(fits_row(q, v, made[i]));
            lemma_still_fits(q, u, v, listed, h, made[i]);
        }
    }
}

/// The columns are the same but for the number.
proof fn lemma_columns_same(t: Tabled, x: Expand, y: Expand, h: Text, k: nat)
    requires
        numbered(x, y, h),
        k <= x.lists@.len(),
    ensures
        listed_columns(t, x, k) == listed_columns(t, y, k),
    decreases k,
{
    if k > 0 {
        lemma_columns_same(t, x, y, h, (k - 1) as nat);
        assert(x.lists@[k - 1] == y.lists@[k - 1]);
    }
}

/// A row that has its texts has them without a column that is none of its table's.
proof fn lemma_still_fits(
    q: Asked,
    u: Tabled,
    v: Tabled,
    columns: Seq<(Text, Type)>,
    h: Text,
    row: Record,
)
    requires
        u.stored == Map::<Text, Text>::empty(),
        v.stored == u.stored,
        u.columns == columns,
        v.columns == set_column(columns, h, Type::Long),
        !has_column(columns, h),
        crate::esql::value::doubled(h) == h,
        fits_row(q, v, row),
    ensures
        fits_row(q, u, without(row, seq![h])),
{
    let less = without(row, seq![h]);
    lemma_without(row, seq![h]);
    assert forall|c: Text| #[trigger]
        found(u.columns, c) == Some(Type::Str) && q.names.contains(c) implies as_map(
        less,
    ).contains_key(super::meaning::kept_as(u.stored, c)) && !(opentide_semantics::value::one(
        as_map(less)[super::meaning::kept_as(u.stored, c)],
    ) is Missing) by {
        let at = super::meaning::kept_as(u.stored, c);
        lemma_found_has(columns, c);
        lemma_found_set(columns, h, Type::Long, c);
        assert(c != h);
        assert(found(v.columns, c) == Some(Type::Str));
        assert(at != h);
        assert(!seq![h].contains(at));
        assert(cell(less, at) == cell(row, at));
        lemma_keys(row, at);
        lemma_keys(less, at);
    }
}

} // verus!
