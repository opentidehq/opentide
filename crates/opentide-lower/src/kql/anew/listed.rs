//! What a row's lists expand to over two rows that are alike under the names that the query
//! writes (#5243): the plan of an `mv-apply` runs over a row that has only the columns it names,
//! and expands the lists as the whole row would.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each_row};
use opentide_semantics::value::{Record, Text, Value};
use vstd::iset::ISet;
use vstd::prelude::*;

use super::super::meaning::kept_as;
use super::super::meaning::tables::expanded::{
    cells_at, elements, expand_of, expanded_columns, expanded_row, expands, expansion, list_name,
    list_values, listed_columns, listed_row, longest, names_once, own_name, placed, rows_expanded,
    typed_element, typed_somewhere,
};
use super::super::meaning::tables::named::put_items;
use super::super::meaning::tables::shapes::{columns_typed, set_columns};
use super::super::meaning::tables::{after, count_of, on_row};
use super::super::meaning::{Asked, Tabled, value};
use super::super::tree::{Does, Expand, Gives, Item, Says, Stage};
use super::super::types::Type;
use super::super::unnamed::{lemma_by_row, lemma_converted, lemma_value, like_for, rows_alike};
use super::super::unnamed_stages::{
    lemma_each_paired, lemma_put, lemma_set_columns, paired, plain_item, shapes_alike, with_names,
};

verus! {

// ------------------------------------------------------------------ the lists that are taken
/// The name that an item has of its own, whatever the columns.
pub(in crate::kql) open spec fn title(it: Item) -> Text {
    match it.gives {
        Gives::Named(name, _) => name@,
        Gives::Unnamed(e) => match e.says {
            Says::Name(name) => name.text@,
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// The names of the lists.
pub(in crate::kql) open spec fn titles(x: Expand) -> Seq<Text> {
    Seq::new(x.lists@.len(), |k: int| title(x.lists@[k].0))
}

/// The types of the lists' columns.
pub(in crate::kql) open spec fn kinds(x: Expand) -> Seq<Type> {
    Seq::new(
        x.lists@.len(),
        |k: int|
            match x.lists@[k].1 {
                Some(to) => to,
                None => Type::Dyn,
            },
    )
}

/// The names under which two rows are alike once the lists are set, which were so under `n`
/// before.
pub(in crate::kql) open spec fn listed_names(x: Expand, n: ISet<Text>) -> ISet<Text> {
    with_names(n, titles(x), titles(x).len())
}

/// The lists that are shown: each written of the names of `n`, and with a name of its own that
/// no other has; no index, no limit, and bags as bags.
pub(in crate::kql) open spec fn plain_lists(t: Tabled, x: Expand, n: ISet<Text>) -> bool {
    &&& x.index is None
    &&& x.limit is None
    &&& !x.as_arrays
    &&& names_once(t.columns, x)
    &&& forall|k: int| 0 <= k < x.lists@.len() ==> plain_item((#[trigger] x.lists@[k]).0, n)
    &&& forall|name: Text|
        #![trigger listed_names(x, n).contains(name)]
        listed_names(x, n).contains(name) ==> !kept_as(t.stored, name).contains('.')
}

/// Such a list's name is its own.
pub(in crate::kql) proof fn lemma_title(t: Tabled, x: Expand, n: ISet<Text>, k: int)
    requires
        0 <= k < x.lists@.len(),
        plain_item(x.lists@[k].0, n),
    ensures
        list_name(t, x.lists@[k].0) == Some(titles(x)[k]),
        own_name(t.columns, x.lists@[k].0) == Some(titles(x)[k]),
{
}

/// Of a table that is alike the lists are taken too, and no list gets another name.
pub(in crate::kql) proof fn lemma_plain_lists(a: Tabled, b: Tabled, x: Expand, n: ISet<Text>)
    requires
        plain_lists(a, x, n),
        a.stored == b.stored,
    ensures
        plain_lists(b, x, n),
        placed(a, x, true) == x,
        placed(a, x, false) == x,
{
    reveal(names_once);
    assert forall|k: int| 0 <= k < x.lists@.len() implies own_name(
        a.columns,
        (#[trigger] x.lists@[k]).0,
    ) == own_name(b.columns, x.lists@[k].0) by {
        lemma_title(a, x, n, k);
        lemma_title(b, x, n, k);
    }
}

// ------------------------------------------------------------------ the rows
/// The row with the lists set is the row with such items put in.
proof fn lemma_listed_put(
    t: Tabled,
    x: Expand,
    n: ISet<Text>,
    row: Record,
    cs: Seq<Seq<Fate<Value>>>,
    j: int,
    k: nat,
)
    requires
        k <= x.lists@.len(),
        cs.len() == x.lists@.len(),
        plain_lists(t, x, n),
    ensures
        listed_row(t, x, row, cs, j, k) == put_items(
            t.stored,
            row,
            titles(x),
            cells_at(cs, j, x.lists@.len()),
            k,
        ),
    decreases k,
{
    if k > 0 {
        lemma_listed_put(t, x, n, row, cs, j, (k - 1) as nat);
        assert(plain_item(x.lists@[k - 1].0, n));
        lemma_title(t, x, n, k - 1);
    }
}

/// An element comes to the same in a row of either table.
proof fn lemma_typed(q: Asked, a: Tabled, b: Tabled, to: Type, el: Value, f: Fate<Value>)
    requires
        typed_somewhere(q, a, to, el)(f),
    ensures
        typed_somewhere(q, b, to, el)(f),
{
    let row = choose|row: Record| #[trigger] typed_element(on_row(q, a, row), to, el)(f);
    let (l, r) = (on_row(q, a, row), on_row(q, b, row));
    lemma_converted(l, r, crate::told::outcomes::just(el), Type::Dyn, to);
    lemma_by_row(
        l,
        r,
        "conversion"@,
        "typeof::"@ + super::super::meaning::values::type_name(to),
        seq![crate::told::outcomes::just(el)],
    );
    assert(typed_element(r, to, el)(f));
}

/// The lists come to the same of both rows.
proof fn lemma_list_values(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    x: Expand,
    n: ISet<Text>,
    ra: Record,
    rb: Record,
    vs: Seq<Fate<Value>>,
)
    requires
        expand_of(s) == Some(x),
        plain_lists(a, x, n),
        shapes_alike(a, b, n),
        rows_alike(ra, rb, a.stored, n),
        list_values(q, a, s, ra, vs),
    ensures
        list_values(q, b, s, rb, vs),
{
    let (l, r) = (on_row(q, a, ra), on_row(q, b, rb));
    assert(like_for(l, r, n));
    let lists = x.lists@;
    assert forall|k: int| 0 <= k < lists.len() implies match lists[k].0.gives {
        Gives::Named(_, Some(e)) => value(r, e)(#[trigger] vs[k]),
        Gives::Unnamed(e) => value(r, e)(#[trigger] vs[k]),
        _ => false,
    } by {
        assert(plain_item(lists[k].0, n));
        match lists[k].0.gives {
            Gives::Named(_, Some(e)) => {
                assert(value(l, e)(vs[k]));
                lemma_value(l, r, e, n);
            },
            Gives::Unnamed(e) => {
                assert(value(l, e)(vs[k]));
                lemma_value(l, r, e, n);
            },
            _ => {},
        }
    }
}

/// The rows at each place pair.
proof fn lemma_rows_expanded(
    a: Tabled,
    b: Tabled,
    x: Expand,
    n: ISet<Text>,
    ra: Record,
    rb: Record,
    cs: Seq<Seq<Fate<Value>>>,
    many: nat,
)
    requires
        plain_lists(a, x, n),
        a.stored == b.stored,
        rows_alike(ra, rb, a.stored, n),
        cs.len() == x.lists@.len(),
    ensures
        paired(
            a.stored,
            listed_names(x, n),
            each_row(many, rows_expanded(a, x, ra, cs, x.lists@.len())),
            each_row(many, rows_expanded(b, x, rb, cs, x.lists@.len())),
        ),
{
    let len = x.lists@.len();
    let m = listed_names(x, n);
    let (f, g) = (rows_expanded(a, x, ra, cs, len), rows_expanded(b, x, rb, cs, len));
    lemma_plain_lists(a, b, x, n);
    assert forall|j: int| 0 <= j < many implies paired(a.stored, m, #[trigger] f(j), g(j)) by {
        let vs = cells_at(cs, j, len);
        lemma_listed_put(a, x, n, ra, cs, j, len);
        lemma_listed_put(b, x, n, rb, cs, j, len);
        lemma_put(a.stored, n, ra, rb, titles(x), vs, len);
        assert(expanded_row(a, x, ra, cs, j, len) == put_items(a.stored, ra, titles(x), vs, len));
        assert(expanded_row(b, x, rb, cs, j, len) == put_items(b.stored, rb, titles(x), vs, len));
    }
    lemma_each_paired(a.stored, m, many, f, g);
}

/// What one row expands to pairs with what one that is alike does.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_expands_pair(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    other: Stage,
    x: Expand,
    n: ISet<Text>,
    ra: Record,
    rb: Record,
    g: Fate<Seq<Record>>,
) -> (h: Fate<Seq<Record>>)
    requires
        expand_of(s) == Some(x),
        expand_of(other) == Some(x),
        plain_lists(a, x, n),
        shapes_alike(a, b, n),
        rows_alike(ra, rb, a.stored, n),
        expands(q, a, s, ra, g),
    ensures
        expands(q, b, other, rb, h),
        paired(a.stored, listed_names(x, n), g, h),
{
    lemma_plain_lists(a, b, x, n);
    lemma_plain_lists(b, a, x, n);
    let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
        list_values(q, a, s, ra, vs) && #[trigger] expansion(
            q,
            a,
            placed(a, x, s.is is Expand),
            ra,
            vs,
            cs,
            g,
        );
    lemma_list_values(q, a, b, s, x, n, ra, rb, vs);
    assert(list_values(q, b, other, rb, vs));
    let len = x.lists@.len();
    if exists|k: int| 0 <= k < len && (#[trigger] vs[k]) is Err {
        assert(expansion(q, b, placed(b, x, other.is is Expand), rb, vs, cs, g));
        g
    } else {
        let lists = Seq::new(len, |k: int| elements(vs[k]->Ok_0, x.as_arrays));
        let many = longest(lists, count_of(after(q, a), x.limit));
        assert(many == longest(lists, count_of(after(q, b), x.limit)));
        let h = each_row(many, rows_expanded(b, x, rb, cs, len));
        assert forall|k: int| 0 <= k < len implies (#[trigger] cs[k]).len() == many && forall|
            j: int,
        |
            0 <= j < many ==> {
                let el = if j < lists[k].len() {
                    lists[k][j]
                } else {
                    Value::Missing
                };
                match x.lists@[k].1 {
                    Some(to) => typed_somewhere(q, b, to, el)(#[trigger] cs[k][j]),
                    None => super::super::meaning::tables::expanded::as_it_is(el)(cs[k][j]),
                }
            } by {
            assert forall|j: int| 0 <= j < many implies {
                let el = if j < lists[k].len() {
                    lists[k][j]
                } else {
                    Value::Missing
                };
                match x.lists@[k].1 {
                    Some(to) => typed_somewhere(q, b, to, el)(#[trigger] cs[k][j]),
                    None => super::super::meaning::tables::expanded::as_it_is(el)(cs[k][j]),
                }
            } by {
                let el = if j < lists[k].len() {
                    lists[k][j]
                } else {
                    Value::Missing
                };
                if let Some(to) = x.lists@[k].1 {
                    assert(typed_somewhere(q, a, to, el)(cs[k][j]));
                    lemma_typed(q, a, b, to, el, cs[k][j]);
                }
            }
        }
        assert(expansion(q, b, placed(b, x, other.is is Expand), rb, vs, cs, h));
        lemma_rows_expanded(a, b, x, n, ra, rb, cs, many);
        h
    }
}

// ------------------------------------------------------------------ the columns
/// The columns with the lists are those with such columns set.
proof fn lemma_listed_columns(t: Tabled, x: Expand, n: ISet<Text>, k: nat)
    requires
        k <= x.lists@.len(),
        plain_lists(t, x, n),
    ensures
        listed_columns(t, x, k) == set_columns(t.columns, columns_typed(titles(x), kinds(x)), k),
    decreases k,
{
    if k > 0 {
        lemma_listed_columns(t, x, n, (k - 1) as nat);
        assert(plain_item(x.lists@[k - 1].0, n));
        lemma_title(t, x, n, k - 1);
    }
}

/// The columns after the lists are alike where those before were.
pub(in crate::kql) proof fn lemma_columns_pair(a: Tabled, b: Tabled, x: Expand, n: ISet<Text>)
    requires
        plain_lists(a, x, n),
        shapes_alike(a, b, n),
    ensures
        ({
            let len = x.lists@.len();
            shapes_alike(
                Tabled { columns: expanded_columns(a, x, len), ..a },
                Tabled { columns: expanded_columns(b, x, len), ..b },
                listed_names(x, n),
            )
        }),
{
    let len = x.lists@.len();
    let (c, d) = (expanded_columns(a, x, len), expanded_columns(b, x, len));
    lemma_plain_lists(a, b, x, n);
    lemma_listed_columns(a, x, n, len);
    lemma_listed_columns(b, x, n, len);
    let more = columns_typed(titles(x), kinds(x));
    assert forall|name: Text| #[trigger]
        listed_names(x, n).contains(name) implies super::super::meaning::found(c, name)
        == super::super::meaning::found(d, name) by {
        if !n.contains(name) {
            let i = choose|i: int| 0 <= i < titles(x).len() && #[trigger] titles(x)[i] == name;
            assert(more[i].0 == name);
        }
        lemma_set_columns(a.columns, b.columns, more, len, name);
    }
}

} // verus!
