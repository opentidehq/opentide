//! Stages over two tables that differ in columns no name says (#5243): the outcomes of one pair
//! up with outcomes of the other, and what they make is again alike for the names written
//! ([`super::unnamed`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each_row, is_order};
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, below, column, with};
use vstd::prelude::*;

use super::beside::{cell, lemma_with_cell};
use super::extended::lemma_found_set;
use super::meaning::kept_as;
use super::meaning::tables::named::{
    first_names, gives_many, is_made, item_row, items_at, items_of, made_at, made_names, made_rows,
    put_items, refuses_items,
};
use super::meaning::tables::{first_stop, in_keys_order, key_at, keyed, on_row, sorted_of, sorts_of, taken};
use super::meaning::tables::shapes::{columns_typed, item_types, set_columns};
use super::meaning::value;
use super::tree::{Gives, Item};
use super::types::Type;

use super::meaning::tables::rows::{
    Rows, exactly, in_order_of, picks, reorders, row_by_row, set_value, then,
};
use super::meaning::tables::{after, at_row, count_of, kept_row, where_at, where_rows};
use super::meaning::{Asked, Tabled, found, test};
use super::staged::{after_stage, after_stages};
use super::tree::{Does, Expr, Stage};
use super::unnamed::{lemma_test, lemma_type, lemma_value, like_for, rows_alike, valued, writes};

verus! {

/// The same stop, or as many rows, alike one by one under the names of `n`.
pub(in crate::kql) open spec fn paired(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    f: Fate<Seq<Record>>,
    g: Fate<Seq<Record>>,
) -> bool {
    match (f, g) {
        (Err(a), Err(b)) => a == b,
        (Ok(x), Ok(y)) => x.len() == y.len() && forall|i: int|
            0 <= i < x.len() ==> rows_alike(#[trigger] x[i], y[i], stored, n),
        _ => false,
    }
}

/// Every outcome of `a` has one of `b` that pairs with it.
pub(in crate::kql) open spec fn rows_pair(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    a: Rows,
    b: Rows,
) -> bool {
    forall|f: Fate<Seq<Record>>| #[trigger]
        a(f) ==> exists|g: Fate<Seq<Record>>| #[trigger] b(g) && paired(stored, n, f, g)
}

/// Two tables that a stage cannot tell apart by the names of `n`.
pub(in crate::kql) open spec fn tables_alike(
    a: Tabled,
    b: Tabled,
    n: vstd::set::Set<Text>,
) -> bool {
    &&& a.stored == b.stored
    &&& a.open == b.open
    &&& a.given == b.given
    &&& forall|name: Text|
        #![trigger n.contains(name)]
        n.contains(name) ==> found(a.columns, name) == found(b.columns, name)
    &&& rows_pair(a.stored, n, a.may, b.may)
    &&& rows_pair(a.stored, n, b.may, a.may)
}

/// An item of `extend` or `project` that is shown: one with a name of its own, or a column.
pub(in crate::kql) open spec fn plain_item(it: Item, n: vstd::set::Set<Text>) -> bool {
    match it.gives {
        Gives::Named(_, Some(e)) => writes(e, n) && valued(e),
        Gives::Unnamed(e) => e.says is Name && writes(e, n) && valued(e),
        _ => false,
    }
}

pub(in crate::kql) open spec fn plain_items(s: Stage, n: vstd::set::Set<Text>) -> bool {
    forall|k: int| 0 <= k < items_of(s).len() ==> plain_item(#[trigger] items_of(s)[k], n)
}

/// The stages that are shown to keep two such tables alike: `where`, `take` of a written count,
/// `count`, `sort` (which `after_stage` leaves as it is), `top` of a written count, and `project` and `extend` of plain items that Kusto does not refuse. `extend` keeps
/// the row, so the names are then ones that no row holds as a path (`a.b`).
pub(in crate::kql) open spec fn plain_stage(
    q: Asked,
    t: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
) -> bool {
    match s.is {
        Does::Where(Some(e)) => writes(e, n) && valued(e),
        Does::Take(word, c) => word@ != "sample"@ && count_of(after(q, t), c) is Some,
        Does::Count(_) => true,
        Does::Sort(_) => true,
        Does::Top(c, Some(_)) => plain_key(s, n) && count_of(after(q, t), c) is Some,
        Does::Project(_) => plain_items(s, n) && !refuses_items(t.columns, s),
        Does::Extend(_) => plain_items(s, n) && !refuses_items(t.columns, s) && forall|name: Text|
            #![trigger n.contains(name)]
            n.contains(name) ==> !kept_as(t.stored, name).contains('.'),
        _ => false,
    }
}

proof fn lemma_each_paired(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    k: nat,
    f: spec_fn(int) -> Fate<Seq<Record>>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < k ==> paired(stored, n, #[trigger] f(i), g(i)),
    ensures
        paired(stored, n, each_row(k, f), each_row(k, g)),
    decreases k,
{
    reveal_with_fuel(each_row, 2);
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_each_paired(stored, n, m, f, g);
        assert(paired(stored, n, f(k - 1), g(k - 1)));
        if let (Ok(done), Ok(other)) = (each_row(m, f), each_row(m, g)) {
            if let (Ok(x), Ok(y)) = (f(k - 1), g(k - 1)) {
                let l = done + x;
                let r = other + y;
                assert forall|i: int| 0 <= i < l.len() implies rows_alike(
                    #[trigger] l[i],
                    r[i],
                    stored,
                    n,
                ) by {
                    if i < done.len() {
                        assert(l[i] == done[i] && r[i] == other[i]);
                    } else {
                        assert(l[i] == x[i - done.len()] && r[i] == y[i - done.len()]);
                    }
                }
            }
        }
    }
}

proof fn lemma_row_by_row(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    k: nat,
    a: spec_fn(int, Fate<Seq<Record>>) -> bool,
    b: spec_fn(int, Fate<Seq<Record>>) -> bool,
)
    requires
        forall|i: int, f: Fate<Seq<Record>>|
            0 <= i < k && #[trigger] a(i, f) ==> exists|g: Fate<Seq<Record>>| #[trigger]
                b(i, g) && paired(stored, n, f, g),
    ensures
        rows_pair(stored, n, row_by_row(k, a), row_by_row(k, b)),
{
    assert forall|f: Fate<Seq<Record>>| #[trigger] row_by_row(k, a)(f) implies exists|
        g: Fate<Seq<Record>>,
    | #[trigger]
        row_by_row(k, b)(g) && paired(stored, n, f, g) by {
        let one = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger] picks(k, a, pick, f);
        let other = |i: int|
            choose|g: Fate<Seq<Record>>| #[trigger] b(i, g) && paired(stored, n, one(i), g);
        assert forall|i: int| 0 <= i < k implies b(i, #[trigger] other(i)) && paired(
            stored,
            n,
            one(i),
            other(i),
        ) by {
            assert(a(i, one(i)));
        }
        assert forall|i: int| 0 <= i < k implies paired(stored, n, #[trigger] one(i), other(i)) by {
            assert(b(i, other(i)));
        }
        lemma_each_paired(stored, n, k, one, other);
        let g = each_row(k, other);
        assert(picks(k, b, other, g));
        assert(row_by_row(k, b)(g));
    }
}

proof fn lemma_then(
    stored: Map<Text, Text>,
    after: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    a: Rows,
    b: Rows,
    s: spec_fn(Seq<Record>) -> Rows,
    t: spec_fn(Seq<Record>) -> Rows,
)
    requires
        rows_pair(stored, n, a, b),
        forall|x: Seq<Record>, y: Seq<Record>|
            paired(stored, n, Ok(x), Ok(y)) ==> #[trigger] rows_pair(after, n, s(x), t(y)),
    ensures
        rows_pair(after, n, then(a, s), then(b, t)),
{
    assert forall|f: Fate<Seq<Record>>| #[trigger] then(a, s)(f) implies exists|
        g: Fate<Seq<Record>>,
    | #[trigger]
        then(b, t)(g) && paired(after, n, f, g) by {
        let h = choose|h: Fate<Seq<Record>>| #[trigger]
            a(h) && match h {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => s(rows)(f),
            };
        let k = choose|k: Fate<Seq<Record>>| #[trigger] b(k) && paired(stored, n, h, k);
        match (h, k) {
            (Ok(x), Ok(y)) => {
                assert(rows_pair(after, n, s(x), t(y)));
                let g = choose|g: Fate<Seq<Record>>| #[trigger] t(y)(g) && paired(after, n, f, g);
                assert(then(b, t)(g));
            },
            _ => {
                assert(then(b, t)(f));
            },
        }
    }
}

proof fn lemma_where(
    q: Asked,
    a: Tabled,
    b: Tabled,
    e: Expr,
    n: vstd::set::Set<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
)
    requires
        tables_alike(a, b, n),
        writes(e, n),
        valued(e),
        paired(a.stored, n, Ok(x), Ok(y)),
    ensures
        rows_pair(a.stored, n, where_rows(q, a, e)(x), where_rows(q, b, e)(y)),
{
    let one = where_at(q, a, e, x);
    let other = where_at(q, b, e, y);
    assert forall|i: int, f: Fate<Seq<Record>>|
        0 <= i < x.len() && #[trigger] one(i, f) implies exists|g: Fate<Seq<Record>>| #[trigger]
        other(i, g) && paired(a.stored, n, f, g) by {
        let l = at_row(q, a, x, i);
        let r = at_row(q, b, y, i);
        assert(rows_alike(x[i], y[i], a.stored, n));
        assert(like_for(l, r, n));
        lemma_test(l, r, e, n);
        let v = choose|v: Fate<Truth>| #[trigger]
            test(l, e)(v) && f == match v {
                Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![x[i]]),
                Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
            };
        let g = match v {
            Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![y[i]]),
            Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
        };
        assert(test(r, e)(v));
        assert(kept_row(test(r, e), y[i], g));
        assert(other(i, g));
    }
    lemma_row_by_row(a.stored, n, x.len(), one, other);
}

// ------------------------------------------------------------------ items
proof fn lemma_names(
    s: Stage,
    n: vstd::set::Set<Text>,
    c: Seq<(Text, Type)>,
    d: Seq<(Text, Type)>,
    u: Seq<(Text, Type)>,
    v: Seq<(Text, Type)>,
    k: nat,
)
    requires
        plain_items(s, n),
        k <= items_of(s).len(),
    ensures
        first_names(c, u, items_of(s), k) == first_names(d, v, items_of(s), k),
    decreases k,
{
    if k > 0 {
        lemma_names(s, n, c, d, u, v, (k - 1) as nat);
        assert(plain_item(items_of(s)[k - 1], n));
    }
}

proof fn lemma_item_types(q: Asked, a: Tabled, b: Tabled, s: Stage, n: vstd::set::Set<Text>, k: nat)
    requires
        tables_alike(a, b, n),
        plain_items(s, n),
        s.is is Extend || s.is is Project,
        k <= items_of(s).len(),
    ensures
        item_types(q, a, s, k) == item_types(q, b, s, k),
    decreases k,
{
    if k > 0 {
        lemma_item_types(q, a, b, s, n, (k - 1) as nat);
        let it = items_of(s)[k - 1];
        assert(plain_item(it, n));
        let l = on_row(q, a, Seq::empty());
        let r = on_row(q, b, Seq::empty());
        assert(like_for(l, r, n));
        match it.gives {
            Gives::Named(_, Some(e)) => lemma_type(l, r, e, n),
            Gives::Unnamed(e) => lemma_type(l, r, e, n),
            _ => {},
        }
    }
}

proof fn lemma_items_at(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
    i: int,
    vs: Seq<Fate<Value>>,
)
    requires
        tables_alike(a, b, n),
        plain_items(s, n),
        s.is is Extend || s.is is Project,
        paired(a.stored, n, Ok(x), Ok(y)),
        0 <= i < x.len(),
        items_at(q, a, s, x, i, vs),
    ensures
        items_at(q, b, s, y, i, vs),
{
    let l = at_row(q, a, x, i);
    let r = at_row(q, b, y, i);
    assert(rows_alike(x[i], y[i], a.stored, n));
    assert(like_for(l, r, n));
    let items = items_of(s);
    assert forall|k: int| 0 <= k < items.len() implies match items[k].gives {
        Gives::Named(_, Some(e)) => value(r, e)(#[trigger] vs[k]),
        Gives::Unnamed(e) => value(r, e)(#[trigger] vs[k]),
        _ => false,
    } by {
        assert(plain_item(items[k], n));
        match items[k].gives {
            Gives::Named(_, Some(e)) => {
                lemma_value(l, r, e, n);
                assert(value(l, e)(vs[k]));
            },
            Gives::Unnamed(e) => {
                lemma_value(l, r, e, n);
                assert(value(l, e)(vs[k]));
            },
            _ => {},
        }
    }
}

proof fn lemma_no_path(r: Record, name: Text, most: nat)
    requires
        !name.contains('.'),
    ensures
        below(Value::Map(r), name, most) == Value::Missing,
    decreases most,
{
    reveal_with_fuel(below, 2);
    if !(most <= 1 || most > name.len()) {
        assert(name[most - 1] != '.');
        lemma_no_path(r, name, (most - 1) as nat);
    }
}

/// Setting the same cells keeps two rows alike.
proof fn lemma_put(
    stored: Map<Text, Text>,
    n: vstd::set::Set<Text>,
    x: Record,
    y: Record,
    names: Seq<Text>,
    vs: Seq<Fate<Value>>,
    k: nat,
)
    requires
        rows_alike(x, y, stored, n),
        forall|name: Text|
            #![trigger n.contains(name)]
            n.contains(name) ==> !kept_as(stored, name).contains('.'),
    ensures
        rows_alike(
            put_items(stored, x, names, vs, k),
            put_items(stored, y, names, vs, k),
            stored,
            n,
        ),
    decreases k,
{
    if 0 < k <= names.len() && k <= vs.len() {
        let m = (k - 1) as nat;
        lemma_put(stored, n, x, y, names, vs, m);
        let u = put_items(stored, x, names, vs, m);
        let w = put_items(stored, y, names, vs, m);
        let set = kept_as(stored, names[k - 1]);
        let v = vs[k - 1]->Ok_0;
        assert forall|name: Text| #[trigger] n.contains(name) implies column(
            Value::Map(with(u, set, v)),
            kept_as(stored, name),
        ) == column(Value::Map(with(w, set, v)), kept_as(stored, name)) by {
            let c = kept_as(stored, name);
            reveal_with_fuel(column, 2);
            assert(cell(with(u, set, v), c) == if c == set {
                (true, v)
            } else {
                cell(u, c)
            }) by {
                lemma_with_cell(u, set, v, c);
            }
            assert(cell(with(w, set, v), c) == if c == set {
                (true, v)
            } else {
                cell(w, c)
            }) by {
                lemma_with_cell(w, set, v, c);
            }
            assert(column(Value::Map(u), c) == column(Value::Map(w), c));
            lemma_with_cell(u, set, v, c);
            lemma_with_cell(w, set, v, c);
            lemma_no_path(u, c, c.len());
            lemma_no_path(w, c, c.len());
            lemma_no_path(with(u, set, v), c, c.len());
            lemma_no_path(with(w, set, v), c, c.len());
        }
    }
}

proof fn lemma_set_columns(
    c: Seq<(Text, Type)>,
    d: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
    k: nat,
    name: Text,
)
    requires
        found(c, name) == found(d, name),
    ensures
        found(set_columns(c, more, k), name) == found(set_columns(d, more, k), name),
    decreases k,
{
    if 0 < k <= more.len() {
        let m = (k - 1) as nat;
        lemma_set_columns(c, d, more, m, name);
        lemma_found_set(set_columns(c, more, m), more[k - 1].0, more[k - 1].1, name);
        lemma_found_set(set_columns(d, more, m), more[k - 1].0, more[k - 1].1, name);
    }
}

/// `extend` and `project`.
proof fn lemma_items_stage(q: Asked, a: Tabled, b: Tabled, s: Stage, n: vstd::set::Set<Text>)
    requires
        tables_alike(a, b, n),
        s.is is Extend || s.is is Project,
        plain_stage(q, a, s, n),
    ensures
        tables_alike(after_stage(q, a, s), after_stage(q, b, s), n),
        plain_stage(q, b, s, n),
{
    let items = items_of(s);
    let len = items.len();
    assert(plain_items(s, n));
    lemma_names(s, n, a.columns, b.columns, a.columns, b.columns, len);
    lemma_names(s, n, a.columns, b.columns, Seq::empty(), Seq::empty(), len);
    let names = made_names(a.columns, s);
    assert(names == made_names(b.columns, s));
    assert(!refuses_items(b.columns, s));
    assert(!gives_many(s)) by {
        assert forall|k: int| 0 <= k < items.len() implies !((
        #[trigger] items[k]).gives is Several) by {
            assert(plain_item(items[k], n));
        }
    }
    lemma_item_types(q, a, b, s, n, len);
    let l = made_rows(q, a, s);
    let r = made_rows(q, b, s);
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(a.stored, n, l(x), r(y)) by {
        lemma_made(q, a, b, s, n, x, y);
    }
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(a.stored, n, r(x), l(y)) by {
        lemma_made(q, b, a, s, n, x, y);
    }
    lemma_then(a.stored, a.stored, n, a.may, b.may, l, r);
    lemma_then(a.stored, a.stored, n, b.may, a.may, r, l);
    if s.is is Extend {
        let made = columns_typed(names, item_types(q, a, s, len));
        assert forall|name: Text| #[trigger] n.contains(name) implies found(
            set_columns(a.columns, made, made.len()),
            name,
        ) == found(set_columns(b.columns, made, made.len()), name) by {
            lemma_set_columns(a.columns, b.columns, made, made.len(), name);
        }
    }
}

proof fn lemma_made(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
)
    requires
        tables_alike(a, b, n),
        plain_items(s, n),
        s.is is Extend || s.is is Project,
        s.is is Extend ==> forall|name: Text|
            #![trigger n.contains(name)]
            n.contains(name) ==> !kept_as(a.stored, name).contains('.'),
        paired(a.stored, n, Ok(x), Ok(y)),
    ensures
        rows_pair(a.stored, n, made_rows(q, a, s)(x), made_rows(q, b, s)(y)),
{
    let one = made_at(q, a, s, x);
    let other = made_at(q, b, s, y);
    assert forall|i: int, f: Fate<Seq<Record>>|
        0 <= i < x.len() && #[trigger] one(i, f) implies exists|g: Fate<Seq<Record>>| #[trigger]
        other(i, g) && paired(a.stored, n, f, g) by {
        let vs = choose|vs: Seq<Fate<Value>>|
            items_at(q, a, s, x, i, vs) && is_made(s, f, #[trigger] item_row(a, s, x[i], vs));
        lemma_items_at(q, a, b, s, n, x, y, i, vs);
        lemma_names(s, n, a.columns, b.columns, a.columns, b.columns, items_of(s).len());
        lemma_names(s, n, a.columns, b.columns, Seq::empty(), Seq::empty(), items_of(s).len());
        let names = made_names(a.columns, s);
        assert(names == made_names(b.columns, s));
        assert(rows_alike(x[i], y[i], a.stored, n));
        if s.is is Extend {
            let g = item_row(b, s, y[i], vs);
            lemma_put(a.stored, n, x[i], y[i], names, vs, names.len());
            assert(f == item_row(a, s, x[i], vs));
            assert(other(i, g));
            assert(paired(a.stored, n, f, g));
        } else {
            assert(item_row(a, s, x[i], vs) == item_row(b, s, y[i], vs));
            assert(other(i, f));
            assert(paired(a.stored, n, f, f));
        }
    }
    lemma_row_by_row(a.stored, n, x.len(), one, other);
}

// ------------------------------------------------------------------ cuts and orders
proof fn lemma_cut(a: Tabled, b: Tabled, k: int, n: vstd::set::Set<Text>)
    requires
        tables_alike(a, b, n),
    ensures
        tables_alike(taken(a, k), taken(b, k), n),
{
    let cut = |rows: Seq<Record>|
        exactly(
            Ok(
                if k <= 0 {
                    Seq::empty()
                } else if k >= rows.len() {
                    rows
                } else {
                    rows.take(k)
                },
            ),
        );
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(
        a.stored,
        n,
        cut(x),
        cut(y),
    ) by {
        let u = if k <= 0 {
            Seq::empty()
        } else if k >= x.len() {
            x
        } else {
            x.take(k)
        };
        let v = if k <= 0 {
            Seq::empty()
        } else if k >= y.len() {
            y
        } else {
            y.take(k)
        };
        assert(paired(a.stored, n, Ok(u), Ok(v)));
        assert(cut(y)(Ok(v)));
    }
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(y), Ok(x)) implies #[trigger] rows_pair(
        a.stored,
        n,
        cut(y),
        cut(x),
    ) by {
        let u = if k <= 0 {
            Seq::empty()
        } else if k >= x.len() {
            x
        } else {
            x.take(k)
        };
        let v = if k <= 0 {
            Seq::empty()
        } else if k >= y.len() {
            y
        } else {
            y.take(k)
        };
        assert(paired(a.stored, n, Ok(v), Ok(u)));
        assert(cut(x)(Ok(u)));
    }
    lemma_then(a.stored, a.stored, n, a.may, b.may, cut, cut);
    lemma_then(a.stored, a.stored, n, b.may, a.may, cut, cut);
}

/// The rows of `before`, each in the order of the keys.
spec fn ordered(q: Asked, t: Tabled, s: Stage) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>|
            exists|fates: Seq<Seq<Fate<Value>>>, order: Seq<int>| #[trigger]
                sorted_of(sorts_of(s), keyed(q, t, s, rows), rows, fates, order, f)
}

/// What `top` is shown of: one key, which is written of the names.
pub(in crate::kql) open spec fn plain_key(s: Stage, n: vstd::set::Set<Text>) -> bool {
    match s.is {
        Does::Top(_, Some(by)) => match by.by {
            Some(e) => writes(e, n) && valued(e),
            None => false,
        },
        _ => false,
    }
}

proof fn lemma_sorted(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
)
    requires
        tables_alike(a, b, n),
        plain_key(s, n),
        paired(a.stored, n, Ok(x), Ok(y)),
    ensures
        rows_pair(a.stored, n, ordered(q, a, s)(x), ordered(q, b, s)(y)),
{
    let one = ordered(q, a, s)(x);
    let other = ordered(q, b, s)(y);
    let sorts = sorts_of(s);
    assert forall|f: Fate<Seq<Record>>| #[trigger] one(f) implies exists|g: Fate<Seq<Record>>|
     #[trigger]
        other(g) && paired(a.stored, n, f, g) by {
        let (fates, order) = choose|fates: Seq<Seq<Fate<Value>>>, order: Seq<int>| #[trigger]
            sorted_of(sorts, keyed(q, a, s, x), x, fates, order, f);
        let first = keyed(q, a, s, x);
        let second = keyed(q, b, s, y);
        assert forall|i: int, j: int, v: Fate<Value>|
            0 <= i < x.len() && #[trigger] first(i, j, v) implies second(i, j, v) by {
            assert(rows_alike(x[i], y[i], a.stored, n));
            let l = on_row(q, a, x[i]);
            let r = on_row(q, b, y[i]);
            assert(like_for(l, r, n));
            if let Does::Top(_, Some(by)) = s.is {
                lemma_value(l, r, by.by->0, n);
                assert(key_at(q, a, s, x[i], j, v));
                assert(key_at(q, b, s, y[i], j, v));
            }
        }
        assert forall|i: int| 0 <= i < y.len() implies (#[trigger] fates[i]).len() == sorts.len()
            && forall|j: int| 0 <= j < sorts.len() ==> second(i, j, #[trigger] fates[i][j]) by {
            assert(fates[i].len() == sorts.len());
            assert forall|j: int| 0 <= j < sorts.len() implies second(
                i,
                j,
                #[trigger] fates[i][j],
            ) by {
                assert(first(i, j, fates[i][j]));
            }
        }
        match first_stop(fates, x.len()) {
            Some(stop) => {
                assert(sorted_of(sorts, second, y, fates, order, f));
                assert(other(f));
            },
            None => {
                let g = Ok::<Seq<Record>, Stop>(in_order_of(y, order));
                assert(reorders(exactly(Ok(y)), Ok(y), order, g));
                assert(sorted_of(sorts, second, y, fates, order, g));
                assert(other(g));
                assert(is_order(order, x.len()));
                let u = in_order_of(x, order);
                let w = in_order_of(y, order);
                assert(u.len() == w.len());
                assert forall|i: int| 0 <= i < u.len() implies rows_alike(
                    #[trigger] u[i],
                    w[i],
                    a.stored,
                    n,
                ) by {
                    assert(0 <= order[i] < x.len());
                    assert(rows_alike(x[order[i]], y[order[i]], a.stored, n));
                }
                assert(paired(a.stored, n, f, g));
            },
        }
    }
}

proof fn lemma_ordered(q: Asked, a: Tabled, b: Tabled, s: Stage, n: vstd::set::Set<Text>)
    requires
        tables_alike(a, b, n),
        plain_key(s, n),
    ensures
        tables_alike(in_keys_order(q, a, s), in_keys_order(q, b, s), n),
{
    let l = ordered(q, a, s);
    let r = ordered(q, b, s);
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(a.stored, n, l(x), r(y)) by {
        lemma_sorted(q, a, b, s, n, x, y);
    }
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(a.stored, n, r(x), l(y)) by {
        lemma_sorted(q, b, a, s, n, x, y);
    }
    lemma_then(a.stored, a.stored, n, a.may, b.may, l, r);
    lemma_then(a.stored, a.stored, n, b.may, a.may, r, l);
    assert(in_keys_order(q, a, s).may == then(a.may, l));
    assert(in_keys_order(q, b, s).may == then(b.may, r));
}

pub(in crate::kql) proof fn lemma_stage(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::set::Set<Text>,
)
    requires
        tables_alike(a, b, n),
        plain_stage(q, a, s, n),
    ensures
        tables_alike(after_stage(q, a, s), after_stage(q, b, s), n),
        plain_stage(q, b, s, n),
{
    match s.is {
        Does::Where(Some(e)) => {
            let l = where_rows(q, a, e);
            let r = where_rows(q, b, e);
            assert forall|x: Seq<Record>, y: Seq<Record>|
                paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(
                a.stored,
                n,
                l(x),
                r(y),
            ) by {
                lemma_where(q, a, b, e, n, x, y);
            }
            assert forall|x: Seq<Record>, y: Seq<Record>|
                paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(
                a.stored,
                n,
                r(x),
                l(y),
            ) by {
                lemma_where(q, b, a, e, n, x, y);
            }
            lemma_then(a.stored, a.stored, n, a.may, b.may, l, r);
            lemma_then(a.stored, a.stored, n, b.may, a.may, r, l);
        },
        Does::Take(word, c) => {
            assert(after(q, a) == after(q, b));
            lemma_cut(a, b, count_of(after(q, a), c)->0, n);
        },
        Does::Sort(_) => {},
        Does::Top(c, Some(by)) => {
            assert(after(q, a) == after(q, b));
            lemma_ordered(q, a, b, s, n);
            lemma_cut(
                in_keys_order(q, a, s),
                in_keys_order(q, b, s),
                count_of(after(q, a), c)->0,
                n,
            );
        },
        Does::Count(name) => {
            let count = |rows: Seq<Record>|
                exactly(
                    Ok(
                        seq![
                            set_value(
                                Map::empty(),
                                Seq::empty(),
                                name@,
                                Value::Int(rows.len() as int),
                            ),
                        ],
                    ),
                );
            assert forall|x: Seq<Record>, y: Seq<Record>|
                paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(
                Map::empty(),
                n,
                count(x),
                count(y),
            ) by {
                let u = seq![
                    set_value(Map::empty(), Seq::empty(), name@, Value::Int(x.len() as int)),
                ];
                assert(paired(Map::empty(), n, Ok(u), Ok(u)));
                assert(count(y)(Ok(u)));
            }
            lemma_then(a.stored, Map::empty(), n, a.may, b.may, count, count);
            lemma_then(a.stored, Map::empty(), n, b.may, a.may, count, count);
        },
        Does::Project(_) => lemma_items_stage(q, a, b, s, n),
        Does::Extend(_) => lemma_items_stage(q, a, b, s, n),
        _ => {},
    }
}

/// The same after each of a list of such stages.
pub(in crate::kql) proof fn lemma_stages(
    q: Asked,
    a: Tabled,
    b: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: vstd::set::Set<Text>,
)
    requires
        tables_alike(a, b, n),
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(q, after_stages(q, a, of, i as nat), #[trigger] of[i], n),
    ensures
        tables_alike(after_stages(q, a, of, k), after_stages(q, b, of, k), n),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_stages(q, a, b, of, m, n);
        assert(plain_stage(q, after_stages(q, a, of, m), of[m as int], n));
        lemma_stage(q, after_stages(q, a, of, m), after_stages(q, b, of, m), of[m as int], n);
    }
}

} // verus!
