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
use super::meaning::own_function;
use super::meaning::tables::grouped::{self, aggregates_of, gives_several, keys_of};
use super::meaning::tables::named::{argument_name, name_by};
use super::meaning::tables::named::{
    first_names, gives_many, is_made, item_row, items_at, items_of, made_at, made_names, made_rows,
    put_items, refuses_items,
};
use super::meaning::tables::rows::{in_any_order, with_rows};
use super::meaning::tables::shapes::{columns_typed, item_types, set_columns};
use super::meaning::tables::step;
use super::meaning::tables::{
    first_stop, has_keys, in_keys_order, key_at, keyed, on_row, sampled, sorted_of, sorts_of, taken,
};
use super::meaning::value;
use super::tree::{Argument, Call, Gives, Item, Says};
use super::types::Type;

use super::meaning::tables::rows::{
    Rows, exactly, in_order_of, picks, reorders, row_by_row, set_value, then,
};
use super::meaning::tables::{after, at_row, count_of, kept_row, where_at, where_rows};
use super::meaning::{Asked, Tabled, constant, found, test};
use super::staged::{after_stage, after_stages};
use super::tree::{Does, Expr, Sort, Stage};
use super::unnamed::{
    lemma_constant, lemma_first_type, lemma_given, lemma_given_valued_args, lemma_test, lemma_type,
    lemma_value, like_for, rows_alike, valued, valued_args, writes,
};

verus! {

/// The same stop, or as many rows, alike one by one under the names of `n`.
pub(in crate::kql) open spec fn paired(
    stored: Map<Text, Text>,
    n: vstd::iset::ISet<Text>,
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
    n: vstd::iset::ISet<Text>,
    a: Rows,
    b: Rows,
) -> bool {
    forall|f: Fate<Seq<Record>>| #[trigger]
        a(f) ==> exists|g: Fate<Seq<Record>>| #[trigger] b(g) && paired(stored, n, f, g)
}

/// Two tables that say the same of the names of `n`, whatever rows each has.
pub(in crate::kql) open spec fn shapes_alike(
    a: Tabled,
    b: Tabled,
    n: vstd::iset::ISet<Text>,
) -> bool {
    &&& a.stored == b.stored
    &&& a.open == b.open
    &&& a.given == b.given
    &&& a.sorted == b.sorted
    &&& forall|name: Text|
        #![trigger n.contains(name)]
        n.contains(name) ==> found(a.columns, name) == found(b.columns, name)
}

/// Two tables that a stage cannot tell apart by the names of `n`.
pub(in crate::kql) open spec fn tables_alike(
    a: Tabled,
    b: Tabled,
    n: vstd::iset::ISet<Text>,
) -> bool {
    &&& shapes_alike(a, b, n)
    &&& rows_pair(a.stored, n, a.may, b.may)
    &&& rows_pair(a.stored, n, b.may, a.may)
}

/// An item of `extend` or `project` that is shown: one with a name of its own, or a column.
pub(in crate::kql) open spec fn plain_item(it: Item, n: vstd::iset::ISet<Text>) -> bool {
    match it.gives {
        Gives::Named(_, Some(e)) => writes(e, n) && valued(e),
        Gives::Unnamed(e) => e.says is Name && writes(e, n) && valued(e),
        _ => false,
    }
}

pub(in crate::kql) open spec fn plain_items(s: Stage, n: vstd::iset::ISet<Text>) -> bool {
    forall|k: int| 0 <= k < items_of(s).len() ==> plain_item(#[trigger] items_of(s)[k], n)
}

/// Some names, and the first `k` of a list of them.
pub(in crate::kql) open spec fn with_names(
    n: vstd::iset::ISet<Text>,
    names: Seq<Text>,
    k: nat,
) -> vstd::iset::ISet<Text> {
    vstd::iset::ISet::new(
        |name: Text|
            n.contains(name) || exists|i: int|
                0 <= i < k && i < names.len() && #[trigger] names[i] == name,
    )
}

/// The names under which two tables are alike after a stage, which were so under `n` before it:
/// also those that an `extend` sets, and all where the stage makes its rows anew.
pub(in crate::kql) open spec fn grown(
    t: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
) -> vstd::iset::ISet<Text> {
    match s.is {
        Does::Count(_) | Does::Project(_) | Does::Summarize(..) => vstd::iset::ISet::full(),
        Does::Extend(_) => {
            let names = made_names(t.columns, s);
            with_names(n, names, names.len())
        },
        _ => n,
    }
}

/// The stages that are shown to keep two such tables alike: `summarize` of [`plain_summary`],
/// `where`, `take` of a written count,
/// `count`, `sort` (which `after_stage` leaves as it is), `top` of a written count, and `project` and `extend` of plain items that Kusto does not refuse. `extend` keeps
/// the row, so the names are then ones that no row holds as a path (`a.b`).
pub(in crate::kql) open spec fn plain_stage(
    q: Asked,
    t: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
) -> bool {
    match s.is {
        Does::Where(Some(e)) => writes(e, n) && valued(e),
        Does::Take(_, c) => count_of(after(q, t), c) is Some,
        Does::Count(_) => true,
        Does::Summarize(..) => plain_summary(s, n),
        Does::Sort(_) => true,
        Does::Top(c, _) => plain_key(s, n) && count_of(after(q, t), c) is Some,
        Does::Project(_) => plain_items(s, n) && !refuses_items(t.columns, s),
        Does::Extend(_) => plain_items(s, n) && !refuses_items(t.columns, s) && forall|name: Text|
            #![trigger grown(t, s, n).contains(name)]
            grown(t, s, n).contains(name) ==> !kept_as(t.stored, name).contains('.'),
        _ => false,
    }
}

pub(in crate::kql) proof fn lemma_each_paired(
    stored: Map<Text, Text>,
    n: vstd::iset::ISet<Text>,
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
    n: vstd::iset::ISet<Text>,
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
    n: vstd::iset::ISet<Text>,
    m: vstd::iset::ISet<Text>,
    a: Rows,
    b: Rows,
    s: spec_fn(Seq<Record>) -> Rows,
    t: spec_fn(Seq<Record>) -> Rows,
)
    requires
        rows_pair(stored, n, a, b),
        forall|x: Seq<Record>, y: Seq<Record>|
            paired(stored, n, Ok(x), Ok(y)) ==> #[trigger] rows_pair(after, m, s(x), t(y)),
    ensures
        rows_pair(after, m, then(a, s), then(b, t)),
{
    assert forall|f: Fate<Seq<Record>>| #[trigger] then(a, s)(f) implies exists|
        g: Fate<Seq<Record>>,
    | #[trigger]
        then(b, t)(g) && paired(after, m, f, g) by {
        let h = choose|h: Fate<Seq<Record>>| #[trigger]
            a(h) && match h {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => s(rows)(f),
            };
        let k = choose|k: Fate<Seq<Record>>| #[trigger] b(k) && paired(stored, n, h, k);
        match (h, k) {
            (Ok(x), Ok(y)) => {
                assert(rows_pair(after, m, s(x), t(y)));
                let g = choose|g: Fate<Seq<Record>>| #[trigger] t(y)(g) && paired(after, m, f, g);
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
    n: vstd::iset::ISet<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
)
    requires
        shapes_alike(a, b, n),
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
proof fn lemma_first_names(
    items: Seq<Item>,
    n: vstd::iset::ISet<Text>,
    c: Seq<(Text, Type)>,
    d: Seq<(Text, Type)>,
    u: Seq<(Text, Type)>,
    v: Seq<(Text, Type)>,
    k: nat,
)
    requires
        forall|i: int| 0 <= i < items.len() ==> plain_item(#[trigger] items[i], n),
        k <= items.len(),
    ensures
        first_names(c, u, items, k) == first_names(d, v, items, k),
    decreases k,
{
    if k > 0 {
        lemma_first_names(items, n, c, d, u, v, (k - 1) as nat);
        assert(plain_item(items[k - 1], n));
        reveal_with_fuel(name_by, 2);
    }
}

pub(in crate::kql) proof fn lemma_names(
    s: Stage,
    n: vstd::iset::ISet<Text>,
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
{
    lemma_first_names(items_of(s), n, c, d, u, v, k);
}

/// Each item has one name.
proof fn lemma_one_name_each(
    s: Stage,
    n: vstd::iset::ISet<Text>,
    c: Seq<(Text, Type)>,
    u: Seq<(Text, Type)>,
    k: nat,
)
    requires
        plain_items(s, n),
        k <= items_of(s).len(),
    ensures
        first_names(c, u, items_of(s), k).len() == k,
    decreases k,
{
    if k > 0 {
        lemma_one_name_each(s, n, c, u, (k - 1) as nat);
        assert(plain_item(items_of(s)[k - 1], n));
    }
}

pub(in crate::kql) proof fn lemma_item_types(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
    k: nat,
)
    requires
        shapes_alike(a, b, n),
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

pub(in crate::kql) proof fn lemma_items_at(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
    i: int,
    vs: Seq<Fate<Value>>,
)
    requires
        shapes_alike(a, b, n),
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
pub(in crate::kql) proof fn lemma_put(
    stored: Map<Text, Text>,
    n: vstd::iset::ISet<Text>,
    x: Record,
    y: Record,
    names: Seq<Text>,
    vs: Seq<Fate<Value>>,
    k: nat,
)
    requires
        rows_alike(x, y, stored, n),
        k <= names.len() && k <= vs.len(),
        forall|name: Text|
            #![trigger with_names(n, names, k).contains(name)]
            with_names(n, names, k).contains(name) ==> !kept_as(stored, name).contains('.'),
    ensures
        rows_alike(
            put_items(stored, x, names, vs, k),
            put_items(stored, y, names, vs, k),
            stored,
            with_names(n, names, k),
        ),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        assert forall|name: Text| #[trigger]
            with_names(n, names, m).contains(name) implies !kept_as(stored, name).contains('.') by {
            assert(with_names(n, names, k).contains(name));
        }
        lemma_put(stored, n, x, y, names, vs, m);
        let u = put_items(stored, x, names, vs, m);
        let w = put_items(stored, y, names, vs, m);
        let set = kept_as(stored, names[k - 1]);
        let v = vs[k - 1]->Ok_0;
        assert forall|name: Text| #[trigger] with_names(n, names, k).contains(name) implies column(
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
            if name != names[k - 1] {
                assert(with_names(n, names, m).contains(name));
                assert(column(Value::Map(u), c) == column(Value::Map(w), c));
            }
            lemma_with_cell(u, set, v, c);
            lemma_with_cell(w, set, v, c);
            lemma_no_path(u, c, c.len());
            lemma_no_path(w, c, c.len());
            lemma_no_path(with(u, set, v), c, c.len());
            lemma_no_path(with(w, set, v), c, c.len());
        }
    }
}

pub(in crate::kql) proof fn lemma_set_columns(
    c: Seq<(Text, Type)>,
    d: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
    k: nat,
    name: Text,
)
    requires
        k <= more.len(),
        found(c, name) == found(d, name) || exists|i: int|
            0 <= i < k && i < more.len() && (#[trigger] more[i]).0 == name,
    ensures
        found(set_columns(c, more, k), name) == found(set_columns(d, more, k), name),
    decreases k,
{
    if 0 < k <= more.len() {
        let m = (k - 1) as nat;
        if more[k - 1].0 != name {
            lemma_set_columns(c, d, more, m, name);
        }
        lemma_found_set(set_columns(c, more, m), more[k - 1].0, more[k - 1].1, name);
        lemma_found_set(set_columns(d, more, m), more[k - 1].0, more[k - 1].1, name);
    }
}

/// `extend` and `project`.
proof fn lemma_items_stage(q: Asked, a: Tabled, b: Tabled, s: Stage, n: vstd::iset::ISet<Text>)
    requires
        tables_alike(a, b, n),
        s.is is Extend || s.is is Project,
        plain_stage(q, a, s, n),
    ensures
        tables_alike(after_stage(q, a, s), after_stage(q, b, s), grown(a, s, n)),
        plain_stage(q, b, s, n),
{
    let items = items_of(s);
    let m = grown(a, s, n);
    let len = items.len();
    assert(plain_items(s, n));
    lemma_names(s, n, a.columns, b.columns, a.columns, b.columns, len);
    lemma_names(s, n, a.columns, b.columns, Seq::empty(), Seq::empty(), len);
    let names = made_names(a.columns, s);
    assert(names == made_names(b.columns, s));
    assert(grown(b, s, n) == m);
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
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(a.stored, m, l(x), r(y)) by {
        lemma_made(q, a, b, s, n, x, y);
    }
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(a.stored, m, r(x), l(y)) by {
        lemma_made(q, b, a, s, n, x, y);
    }
    lemma_then(a.stored, a.stored, n, m, a.may, b.may, l, r);
    lemma_then(a.stored, a.stored, n, m, b.may, a.may, r, l);
    if s.is is Extend {
        let made = columns_typed(names, item_types(q, a, s, len));
        assert(made.len() == names.len());
        assert forall|name: Text| #[trigger] m.contains(name) implies found(
            set_columns(a.columns, made, made.len()),
            name,
        ) == found(set_columns(b.columns, made, made.len()), name) by {
            if !n.contains(name) {
                let i = choose|i: int| 0 <= i < names.len() && #[trigger] names[i] == name;
                assert(made[i].0 == name);
            }
            lemma_set_columns(a.columns, b.columns, made, made.len(), name);
        }
    }
}

proof fn lemma_made(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
)
    requires
        shapes_alike(a, b, n),
        plain_items(s, n),
        s.is is Extend || s.is is Project,
        s.is is Extend ==> forall|name: Text|
            #![trigger grown(a, s, n).contains(name)]
            grown(a, s, n).contains(name) ==> !kept_as(a.stored, name).contains('.'),
        paired(a.stored, n, Ok(x), Ok(y)),
    ensures
        rows_pair(a.stored, grown(a, s, n), made_rows(q, a, s)(x), made_rows(q, b, s)(y)),
{
    let m = grown(a, s, n);
    let one = made_at(q, a, s, x);
    let other = made_at(q, b, s, y);
    assert forall|i: int, f: Fate<Seq<Record>>|
        0 <= i < x.len() && #[trigger] one(i, f) implies exists|g: Fate<Seq<Record>>| #[trigger]
        other(i, g) && paired(a.stored, m, f, g) by {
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
            assert(vs.len() == items_of(s).len());
            lemma_one_name_each(s, n, a.columns, a.columns, items_of(s).len());
            lemma_put(a.stored, n, x[i], y[i], names, vs, names.len());
            assert(f == item_row(a, s, x[i], vs));
            assert(other(i, g));
            assert(paired(a.stored, m, f, g));
        } else {
            assert(item_row(a, s, x[i], vs) == item_row(b, s, y[i], vs));
            assert(other(i, f));
            assert(paired(a.stored, m, f, f));
        }
    }
    lemma_row_by_row(a.stored, m, x.len(), one, other);
}

// ------------------------------------------------------------------ cuts and orders
proof fn lemma_cut(a: Tabled, b: Tabled, k: int, n: vstd::iset::ISet<Text>)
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
    lemma_then(a.stored, a.stored, n, n, a.may, b.may, cut, cut);
    lemma_then(a.stored, a.stored, n, n, b.may, a.may, cut, cut);
}

/// The rows of `before`, each in the order of the keys.
pub(in crate::kql) open spec fn ordered(q: Asked, t: Tabled, s: Stage) -> spec_fn(
    Seq<Record>,
) -> Rows {
    |rows: Seq<Record>|
        |f: Fate<Seq<Record>>|
            exists|fates: Seq<Seq<Fate<Value>>>, order: Seq<int>| #[trigger]
                sorted_of(sorts_of(s), keyed(q, t, s, rows), rows, fates, order, f)
}

/// Whether a key is written of the names.
pub(in crate::kql) open spec fn plain_by(by: Sort, n: vstd::iset::ISet<Text>) -> bool {
    by.by matches Some(e) && writes(e, n) && valued(e)
}

/// What `top` is shown of: keys that are written of the names.
pub(in crate::kql) open spec fn plain_key(s: Stage, n: vstd::iset::ISet<Text>) -> bool {
    match s.is {
        Does::Top(_, by) => has_keys(by@) && forall|j: int|
            0 <= j < by@.len() ==> #[trigger] plain_by(by@[j], n),
        _ => false,
    }
}

proof fn lemma_sorted(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
)
    requires
        shapes_alike(a, b, n),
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
            if let Does::Top(_, by) = s.is {
                assert(plain_by(by@[j], n));
                lemma_value(l, r, by@[j].by->0, n);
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

proof fn lemma_ordered(q: Asked, a: Tabled, b: Tabled, s: Stage, n: vstd::iset::ISet<Text>)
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
    lemma_then(a.stored, a.stored, n, n, a.may, b.may, l, r);
    lemma_then(a.stored, a.stored, n, n, b.may, a.may, r, l);
    assert(in_keys_order(q, a, s).may == then(a.may, l));
    assert(in_keys_order(q, b, s).may == then(b.may, r));
}

// ------------------------------------------------------------------ summarize
/// An aggregate that gives one value, of arguments that are said.
pub(in crate::kql) open spec fn plain_call(e: Expr, n: vstd::iset::ISet<Text>) -> bool {
    &&& writes(e, n)
    &&& !gives_several(e)
    &&& e.says matches Says::Call(c) && own_function(c) is None && grouped::is_aggregate(c.name@)
        && valued_args(c)
}

/// An aggregate item that is shown: one with a name of its own, or one with no argument or with
/// columns as arguments (`count()`), which its name is made of.
pub(in crate::kql) open spec fn plain_aggregate(it: Item, n: vstd::iset::ISet<Text>) -> bool {
    match it.gives {
        Gives::Named(_, Some(e)) => plain_call(e, n),
        Gives::Unnamed(e) => plain_call(e, n) && (e.says matches Says::Call(c) && forall|i: int|
            0 <= i < c.args@.len() ==> ((#[trigger] c.args@[i]) matches Argument::Of(x)
                && x.says is Name)),
        _ => false,
    }
}

/// The `summarize`s that are shown.
pub(in crate::kql) open spec fn plain_summary(s: Stage, n: vstd::iset::ISet<Text>) -> bool {
    &&& s.is is Summarize
    &&& forall|k: int| 0 <= k < keys_of(s).len() ==> plain_item(#[trigger] keys_of(s)[k], n)
    &&& forall|k: int|
        0 <= k < aggregates_of(s).len() ==> plain_aggregate(#[trigger] aggregates_of(s)[k], n)
}

proof fn lemma_one_value(
    a: Asked,
    b: Asked,
    name: Text,
    k: nat,
    ty: Type,
    xs: Seq<Fate<Value>>,
    ps: Option<Seq<Fate<Truth>>>,
    limit: Option<int>,
    p: Option<Value>,
)
    requires
        a.env == b.env,
    ensures
        grouped::one_value(a, name, k, ty, xs, ps, limit, p) == grouped::one_value(
            b,
            name,
            k,
            ty,
            xs,
            ps,
            limit,
            p,
        ),
{
    reveal(grouped::one_value);
    assert forall|v: Value| #[trigger] grouped::estimated(a, v) == grouped::estimated(b, v) by {
        assert(grouped::estimated(a, v) =~= grouped::estimated(b, v));
    }
    assert(grouped::aggregate_box(a, name) =~= grouped::aggregate_box(b, name));
}

proof fn lemma_group_values(
    a: Asked,
    b: Asked,
    e: Expr,
    k: int,
    fates: Seq<Fate<Value>>,
    n: vstd::iset::ISet<Text>,
)
    requires
        like_for(a, b, n),
        plain_call(e, n),
        grouped::values_at(a, e, k, fates),
    ensures
        grouped::values_at(b, e, k, fates),
{
    reveal(grouped::values_at);
    reveal_with_fuel(value, 2);
    if let (Some(x), Says::Call(c)) = (a.group, e.says) {
        let y = b.group->0.of;
        let x = x.of;
        assert(b.group is Some && y.len() == x.len());
        assert(fates.len() == y.len() && 0 <= k < c.args@.len());
        if y.len() > 0 {
            let first = fates[0];
            assert((c.args@[k] is Of || (c.args@[k] matches Argument::Named(_, Some(_), _))));
        }
        assert(grouped::values_at(b, e, k, fates)) by {
            reveal(grouped::values_at);
            assert forall|i: int| 0 <= i < y.len() implies match c.args@[k] {
                Argument::Of(z) => value(grouped::member(b, y[i]), z)(#[trigger] fates[i]),
                Argument::Named(_, Some(z), _) => value(grouped::member(b, y[i]), z)(
                    #[trigger] fates[i],
                ),
                _ => false,
            } by {
                assert(rows_alike(x[i], y[i], a.stored, n));
                let l = grouped::member(a, x[i]);
                let r = grouped::member(b, y[i]);
                assert(like_for(l, r, n));
                match c.args@[k] {
                    Argument::Of(z) => {
                        lemma_given(e, c, k, z, n);
                        lemma_given_valued_args(c, k, z);
                        lemma_value(l, r, z, n);
                        assert(value(l, z)(fates[i]));
                    },
                    Argument::Named(_, Some(z), _) => {
                        lemma_given(e, c, k, z, n);
                        lemma_given_valued_args(c, k, z);
                        lemma_value(l, r, z, n);
                        assert(value(l, z)(fates[i]));
                    },
                    _ => {
                        assert(false) by {
                            assert(fates.len() == x.len());
                            let w = fates[i];
                        }
                    },
                }
            }
        }
    }
}

proof fn lemma_group_tests(
    a: Asked,
    b: Asked,
    e: Expr,
    k: int,
    fates: Seq<Fate<Truth>>,
    n: vstd::iset::ISet<Text>,
)
    requires
        like_for(a, b, n),
        plain_call(e, n),
        grouped::tests_at(a, e, k, fates),
    ensures
        grouped::tests_at(b, e, k, fates),
{
    reveal(grouped::tests_at);
    reveal_with_fuel(test, 2);
    if let (Some(x), Says::Call(c)) = (a.group, e.says) {
        let y = b.group->0.of;
        let x = x.of;
        assert(b.group is Some && y.len() == x.len());
        assert(fates.len() == y.len() && 0 <= k < c.args@.len());
        if y.len() > 0 {
            let first = fates[0];
            assert(c.args@[k] is Of);
        }
        assert(grouped::tests_at(b, e, k, fates)) by {
            reveal(grouped::tests_at);
            assert forall|i: int| 0 <= i < y.len() implies match c.args@[k] {
                Argument::Of(z) => test(grouped::member(b, y[i]), z)(#[trigger] fates[i]),
                _ => false,
            } by {
                assert(rows_alike(x[i], y[i], a.stored, n));
                let l = grouped::member(a, x[i]);
                let r = grouped::member(b, y[i]);
                assert(like_for(l, r, n));
                let w = fates[i];
                if let Argument::Of(z) = c.args@[k] {
                    lemma_given(e, c, k, z, n);
                    lemma_given_valued_args(c, k, z);
                    lemma_test(l, r, z, n);
                    assert(test(l, z)(fates[i]));
                }
            }
        }
    }
}

/// What the outcomes of an aggregate are made of.
#[verifier::spinoff_prover]
proof fn lemma_outcomes_are(
    q: Asked,
    e: Expr,
    k: nat,
    reads: bool,
    tested: Option<int>,
    limit: Option<int>,
    p: Option<Value>,
    xs: Seq<Fate<Value>>,
    ps: Seq<Fate<Truth>>,
    f: Fate<Value>,
)
    ensures
        grouped::aggregated_of(q, e, k, reads, tested, limit, p, xs, ps, f) == {
            &&& if reads {
                grouped::values_at(q, e, 0, xs)
            } else {
                xs == Seq::new(k, |i: int| Ok::<Value, Stop>(Value::Missing))
            }
            &&& match tested {
                Some(at) => grouped::tests_at(q, e, at, ps),
                None => ps.len() == k,
            }
            &&& match (grouped::stop_of(xs), grouped::stop_of(ps)) {
                (Some(stop), _) => f == Err::<Value, Stop>(stop),
                (None, Some(stop)) => f == Err::<Value, Stop>(stop),
                (None, None) => grouped::of_outcomes(
                    q,
                    e,
                    k,
                    xs,
                    if tested is Some {
                        Some(ps)
                    } else {
                        None
                    },
                    limit,
                    p,
                )(f),
            }
        },
{
    reveal(grouped::aggregated_of);
    reveal(grouped::values_at);
    reveal(grouped::tests_at);
    reveal(grouped::of_outcomes);
}

/// What such outcomes come to is the same of both.
proof fn lemma_come_alike(
    a: Asked,
    b: Asked,
    e: Expr,
    k: nat,
    xs: Seq<Fate<Value>>,
    ps: Option<Seq<Fate<Truth>>>,
    limit: Option<int>,
    p: Option<Value>,
    n: vstd::iset::ISet<Text>,
)
    requires
        like_for(a, b, n),
        plain_call(e, n),
    ensures
        grouped::of_outcomes(a, e, k, xs, ps, limit, p) == grouped::of_outcomes(
            b,
            e,
            k,
            xs,
            ps,
            limit,
            p,
        ),
{
    reveal(grouped::of_outcomes);
    reveal(grouped::first_type);
    if let Says::Call(c) = e.says {
        if c.args@.len() > 0 {
            if let Argument::Of(x) = c.args@[0] {
                lemma_given(e, c, 0, x, n);
                lemma_given_valued_args(c, 0, x);
                let l = grouped::member(a, Seq::empty());
                let r = grouped::member(b, Seq::empty());
                assert(rows_alike(l.row, r.row, a.stored, n));
                assert(like_for(l, r, n));
                lemma_type(l, r, x, n);
            }
        }
        assert(grouped::first_type(a, e) == grouped::first_type(b, e));
        lemma_one_value(a, b, c.name@, k, grouped::first_type(a, e), xs, ps, limit, p);
    }
}

/// A constant argument is the same of both.
proof fn lemma_member_constant(
    a: Asked,
    b: Asked,
    e: Expr,
    c: Call,
    k: int,
    x: Expr,
    n: vstd::iset::ISet<Text>,
)
    requires
        like_for(a, b, n),
        plain_call(e, n),
        e.says == Says::Call(c),
        0 <= k < c.args@.len(),
        c.args@[k] == Argument::Of(x),
    ensures
        constant(grouped::member(a, Seq::empty()), x) == constant(
            grouped::member(b, Seq::empty()),
            x,
        ),
{
    lemma_given(e, c, k, x, n);
    let l = grouped::member(a, Seq::empty());
    let r = grouped::member(b, Seq::empty());
    assert(rows_alike(l.row, r.row, a.stored, n));
    assert(like_for(l, r, n));
    lemma_constant(l, r, x, n);
}

/// What an aggregate may come to of the one it may of the other.
#[verifier::spinoff_prover]
proof fn lemma_aggregate_goes(
    a: Asked,
    b: Asked,
    e: Expr,
    n: vstd::iset::ISet<Text>,
    f: Fate<Value>,
)
    requires
        like_for(a, b, n),
        plain_call(e, n),
        grouped::aggregate(a, e)(f),
    ensures
        grouped::aggregate(b, e)(f),
{
    reveal_with_fuel(grouped::aggregate, 2);
    if let (Some(x), Says::Call(c)) = (a.group, e.says) {
        let (name, args, k) = (c.name@, c.args@.len(), x.of.len());
        assert(grouped::aggregate_box(a, name) =~= grouped::aggregate_box(b, name));
        if !grouped::boxed_aggregate(name) && !(name == "count"@ && args == 0) {
            assert(grouped::limit_of(a, c) == grouped::limit_of(b, c)) by {
                reveal(grouped::limit_of);
                if let Some(at) = grouped::limit_place(name, args) {
                    if let Argument::Of(z) = c.args@[at] {
                        lemma_member_constant(a, b, e, c, at, z, n);
                    }
                }
            }
            let tested = grouped::test_place(name, args);
            let limit = grouped::limit_of(a, c);
            let p = if name == "percentile"@ && args == 2 {
                match c.args@[1] {
                    Argument::Of(z) => constant(grouped::member(a, Seq::empty()), z),
                    _ => None,
                }
            } else {
                None
            };
            if name == "percentile"@ && args == 2 {
                if let Argument::Of(z) = c.args@[1] {
                    lemma_member_constant(a, b, e, c, 1, z, n);
                }
            }
            let reads = name != "countif"@;
            let (xs, ps) = choose|xs: Seq<Fate<Value>>, ps: Seq<Fate<Truth>>| #[trigger]
                grouped::of_each_row(k, xs, ps) && grouped::aggregated_of(
                    a,
                    e,
                    k,
                    reads,
                    tested,
                    limit,
                    p,
                    xs,
                    ps,
                    f,
                );
            lemma_outcomes_are(a, e, k, reads, tested, limit, p, xs, ps, f);
            lemma_outcomes_are(b, e, k, reads, tested, limit, p, xs, ps, f);
            if reads {
                lemma_group_values(a, b, e, 0, xs, n);
            }
            if let Some(at) = tested {
                lemma_group_tests(a, b, e, at, ps, n);
            }
            let tests = if tested is Some {
                Some(ps)
            } else {
                None
            };
            lemma_come_alike(a, b, e, k, xs, tests, limit, p, n);
            assert(grouped::of_each_row(k, xs, ps) && grouped::aggregated_of(
                b,
                e,
                k,
                reads,
                tested,
                limit,
                p,
                xs,
                ps,
                f,
            ));
        }
    }
}

/// An aggregate comes to the same of both.
proof fn lemma_aggregate(a: Asked, b: Asked, e: Expr, n: vstd::iset::ISet<Text>)
    requires
        like_for(a, b, n),
        like_for(b, a, n),
        plain_call(e, n),
    ensures
        grouped::aggregate(a, e) == grouped::aggregate(b, e),
{
    assert forall|f: Fate<Value>| #[trigger]
        grouped::aggregate(a, e)(f) == grouped::aggregate(b, e)(f) by {
        if grouped::aggregate(a, e)(f) {
            lemma_aggregate_goes(a, b, e, n, f);
        }
        if grouped::aggregate(b, e)(f) {
            lemma_aggregate_goes(b, a, e, n, f);
        }
    }
    assert(grouped::aggregate(a, e) =~= grouped::aggregate(b, e));
}

/// A group's aggregate is the same of both tables' rows, in every order.
proof fn lemma_ordered_aggregate(
    q: Asked,
    a: Tabled,
    b: Tabled,
    e: Expr,
    n: vstd::iset::ISet<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
    v: Fate<Value>,
)
    requires
        shapes_alike(a, b, n),
        plain_call(e, n),
        paired(a.stored, n, Ok(x), Ok(y)),
        grouped::in_some_order(q, a, x, e)(v),
    ensures
        grouped::in_some_order(q, b, y, e)(v),
{
    let order = choose|order: Seq<int>| #[trigger]
        is_order(order, x.len()) && (!a.sorted || order == grouped::places(x.len())) && value(
            grouped::of_group(q, a, in_order_of(x, order)),
            e,
        )(v);
    let u = in_order_of(x, order);
    let w = in_order_of(y, order);
    assert forall|i: int| 0 <= i < u.len() implies rows_alike(#[trigger] u[i], w[i], a.stored, n)
        && rows_alike(w[i], u[i], a.stored, n) by {
        assert(0 <= order[i] < x.len());
        assert(rows_alike(x[order[i]], y[order[i]], a.stored, n));
    }
    let l = grouped::of_group(q, a, u);
    let r = grouped::of_group(q, b, w);
    assert(like_for(l, r, n));
    assert(like_for(r, l, n));
    lemma_aggregate(l, r, e, n);
    assert(value(l, e) =~= grouped::aggregate(l, e)) by {
        reveal_with_fuel(value, 3);
    }
    assert(value(r, e) =~= grouped::aggregate(r, e)) by {
        reveal_with_fuel(value, 3);
    }
    assert(is_order(order, y.len()));
}

pub(in crate::kql) proof fn lemma_summaries(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
    names: Seq<Text>,
    x: Seq<Record>,
    y: Seq<Record>,
    f: Fate<Seq<Record>>,
)
    requires
        shapes_alike(a, b, n),
        plain_summary(s, n),
        paired(a.stored, n, Ok(x), Ok(y)),
        grouped::summaries(q, a, s, names)(x)(f),
    ensures
        grouped::summaries(q, b, s, names)(y)(f),
{
    let (ks, groups, xs, vs) = choose|
        ks: Seq<Seq<Fate<Value>>>,
        groups: Seq<Seq<int>>,
        xs: Seq<Seq<Seq<Fate<Value>>>>,
        vs: Seq<Seq<Fate<Seq<Value>>>>,
    | #[trigger]
        grouped::of_as_many(x, ks, groups, xs, vs) && grouped::summary_of(
            q,
            a,
            s,
            x,
            names,
            ks,
            groups,
            xs,
            vs,
            f,
        );
    let keys = keys_of(s);
    let aggs = aggregates_of(s);
    assert(grouped::keys_at(q, b, s, y, ks)) by {
        assert forall|i: int| 0 <= i < y.len() implies (#[trigger] ks[i]).len() == keys.len()
            && forall|j: int|
            0 <= j < keys.len() ==> match keys[j].gives {
                Gives::Named(_, Some(e)) => value(on_row(q, b, y[i]), e)(#[trigger] ks[i][j]),
                Gives::Unnamed(e) => value(on_row(q, b, y[i]), e)(#[trigger] ks[i][j]),
                _ => false,
            } by {
            assert(rows_alike(x[i], y[i], a.stored, n));
            let l = on_row(q, a, x[i]);
            let r = on_row(q, b, y[i]);
            assert(like_for(l, r, n));
            assert(ks[i].len() == keys.len());
            assert forall|j: int| 0 <= j < keys.len() implies match keys[j].gives {
                Gives::Named(_, Some(e)) => value(r, e)(#[trigger] ks[i][j]),
                Gives::Unnamed(e) => value(r, e)(#[trigger] ks[i][j]),
                _ => false,
            } by {
                assert(plain_item(keys[j], n));
                match keys[j].gives {
                    Gives::Named(_, Some(e)) => {
                        lemma_value(l, r, e, n);
                        assert(value(l, e)(ks[i][j]));
                    },
                    Gives::Unnamed(e) => {
                        lemma_value(l, r, e, n);
                        assert(value(l, e)(ks[i][j]));
                    },
                    _ => {},
                }
            }
        }
    }
    if grouped::stop_of(ks.flatten()) is None {
        assert forall|g: int| 0 <= g < groups.len() implies #[trigger] vs[g].len() == aggs.len()
            && forall|k: int|
            0 <= k < aggs.len() ==> grouped::aggregate_at(
                q,
                b,
                s,
                grouped::rows_at(y, groups[g]),
                k,
                xs[g][k],
                #[trigger] vs[g][k],
            ) by {
            let u = grouped::rows_at(x, groups[g]);
            let w = grouped::rows_at(y, groups[g]);
            assert forall|i: int| 0 <= i < u.len() implies rows_alike(
                #[trigger] u[i],
                w[i],
                a.stored,
                n,
            ) by {
                if keys.len() > 0 {
                    assert(0 <= groups[g][i] < ks.len());
                } else {
                    assert(groups =~= seq![Seq::new(ks.len(), |j: int| j)]);
                }
                assert(rows_alike(x[groups[g][i]], y[groups[g][i]], a.stored, n));
            }
            assert(paired(a.stored, n, Ok(u), Ok(w)));
            assert(vs[g].len() == aggs.len());
            assert forall|k: int| 0 <= k < aggs.len() implies grouped::aggregate_at(
                q,
                b,
                s,
                w,
                k,
                xs[g][k],
                #[trigger] vs[g][k],
            ) by {
                assert(plain_aggregate(aggs[k], n));
                assert(grouped::aggregate_at(q, a, s, u, k, xs[g][k], vs[g][k]));
                let e = match aggs[k].gives {
                    Gives::Named(_, Some(e)) => e,
                    Gives::Unnamed(e) => e,
                    _ => arbitrary(),
                };
                let may = grouped::in_some_order(q, a, u, e);
                let v = choose|v: Fate<Value>| #[trigger]
                    may(v) && vs[g][k] == match v {
                        Ok(v) => Ok::<Seq<Value>, Stop>(seq![v]),
                        Err(stop) => Err::<Seq<Value>, Stop>(stop),
                    };
                assert(grouped::one_of(may, vs[g][k]));
                lemma_ordered_aggregate(q, a, b, e, n, u, w, v);
                assert(grouped::one_of(grouped::in_some_order(q, b, w, e), vs[g][k]));
            }
        }
        assert(!grouped::gives_the_row(aggs)) by {
            assert forall|k: int| 0 <= k < aggs.len() implies !grouped::gives_a_row(
                #[trigger] aggs[k],
            ) by {
                assert(plain_aggregate(aggs[k], n));
            }
        }
    }
    assert(grouped::summary_of(q, b, s, y, names, ks, groups, xs, vs, f));
    assert(grouped::of_as_many(y, ks, groups, xs, vs));
}

/// Rows that pair up do so in every order.
proof fn lemma_any_order(stored: Map<Text, Text>, n: vstd::iset::ISet<Text>, a: Rows, b: Rows)
    requires
        rows_pair(stored, n, a, b),
    ensures
        rows_pair(stored, n, in_any_order(a), in_any_order(b)),
{
    assert forall|f: Fate<Seq<Record>>| #[trigger] in_any_order(a)(f) implies exists|
        g: Fate<Seq<Record>>,
    | #[trigger]
        in_any_order(b)(g) && paired(stored, n, f, g) by {
        let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
            reorders(a, h, order, f);
        let k = choose|k: Fate<Seq<Record>>| #[trigger] b(k) && paired(stored, n, h, k);
        match (h, k) {
            (Ok(x), Ok(y)) => {
                let g = Ok::<Seq<Record>, Stop>(in_order_of(y, order));
                assert(reorders(b, k, order, g));
                assert(in_any_order(b)(g));
                let u = in_order_of(x, order);
                let w = in_order_of(y, order);
                assert forall|i: int| 0 <= i < u.len() implies rows_alike(
                    #[trigger] u[i],
                    w[i],
                    stored,
                    n,
                ) by {
                    assert(0 <= order[i] < x.len());
                    assert(rows_alike(x[order[i]], y[order[i]], stored, n));
                }
                assert(paired(stored, n, f, g));
            },
            _ => {
                assert(reorders(b, k, order, f));
                assert(in_any_order(b)(f));
            },
        }
    }
}

/// The names of such aggregates are the same of both tables.
proof fn lemma_aggregate_names(
    a: Tabled,
    b: Tabled,
    keys: Seq<Item>,
    aggs: Seq<Item>,
    n: vstd::iset::ISet<Text>,
    k: nat,
)
    requires
        forall|i: int| 0 <= i < aggs.len() ==> plain_aggregate(#[trigger] aggs[i], n),
        k <= aggs.len(),
    ensures
        grouped::aggregate_names(a, keys, aggs, k) == grouped::aggregate_names(b, keys, aggs, k),
    decreases k,
{
    if k > 0 {
        lemma_aggregate_names(a, b, keys, aggs, n, (k - 1) as nat);
        let it = aggs[k - 1];
        assert(plain_aggregate(it, n));
        if let Gives::Unnamed(e) = it.gives {
            if let Says::Call(c) = e.says {
                assert forall|i: int| 0 <= i < 2 implies #[trigger] argument_name(a.columns, c, i)
                    == argument_name(b.columns, c, i) by {
                    if i < c.args@.len() {
                        assert(c.args@[i] matches Argument::Of(x) && x.says is Name);
                        reveal_with_fuel(name_by, 2);
                    }
                }
                assert(grouped::one_name(a, c) == grouped::one_name(b, c));
            }
        }
    }
}

/// The types of its keys are the same of both tables.
proof fn lemma_key_types(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
    k: nat,
)
    requires
        shapes_alike(a, b, n),
        plain_summary(s, n),
        k <= keys_of(s).len(),
    ensures
        grouped::key_types(q, a, s, k) == grouped::key_types(q, b, s, k),
    decreases k,
{
    if k > 0 {
        lemma_key_types(q, a, b, s, n, (k - 1) as nat);
        let it = keys_of(s)[k - 1];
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

/// The type of an aggregate is the same of both tables.
proof fn lemma_types_given(
    q: Asked,
    a: Tabled,
    b: Tabled,
    keys: Seq<Item>,
    e: Expr,
    n: vstd::iset::ISet<Text>,
)
    requires
        shapes_alike(a, b, n),
        plain_call(e, n),
    ensures
        grouped::types_given(q, a, keys, e) == grouped::types_given(q, b, keys, e),
{
    reveal_with_fuel(grouped::types_given, 2);
    reveal(grouped::first_type);
    let l = grouped::of_group(q, a, Seq::empty());
    let r = grouped::of_group(q, b, Seq::empty());
    assert(rows_alike(l.row, r.row, a.stored, n));
    lemma_first_type(l, r, e, n);
}

/// The types of its aggregates are the same of both tables.
proof fn lemma_aggregate_types(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
    k: nat,
)
    requires
        shapes_alike(a, b, n),
        plain_summary(s, n),
        k <= aggregates_of(s).len(),
    ensures
        grouped::aggregate_types(q, a, s, k) == grouped::aggregate_types(q, b, s, k),
    decreases k,
{
    if k > 0 {
        lemma_aggregate_types(q, a, b, s, n, (k - 1) as nat);
        let it = aggregates_of(s)[k - 1];
        assert(plain_aggregate(it, n));
        match it.gives {
            Gives::Named(_, Some(e)) | Gives::Unnamed(e) => {
                lemma_types_given(q, a, b, keys_of(s), e, n);
                assert(super::extended::item_value(it) == e);
                super::grouped::lemma_types_go_on(q, a, s, k);
                super::grouped::lemma_types_go_on(q, b, s, k);
            },
            _ => {
                assert(false);
            },
        }
    } else {
        reveal_with_fuel(grouped::aggregate_types, 1);
    }
}

/// The columns are the same where their names and types are.
#[verifier::spinoff_prover]
proof fn lemma_columns_same(q: Asked, a: Tabled, b: Tabled, s: Stage)
    requires
        grouped::summary_names(a, s) == grouped::summary_names(b, s),
        grouped::aggregate_types(q, a, s, aggregates_of(s).len()) == grouped::aggregate_types(
            q,
            b,
            s,
            aggregates_of(s).len(),
        ),
        grouped::key_types(q, a, s, keys_of(s).len()) == grouped::key_types(
            q,
            b,
            s,
            keys_of(s).len(),
        ),
    ensures
        grouped::summary_columns(q, a, s) == grouped::summary_columns(q, b, s),
{
    hide(grouped::summary_names);
}

/// A `summarize` of the two tables has the same columns, and gives its rows the same names.
pub(in crate::kql) proof fn lemma_same_columns(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
)
    requires
        shapes_alike(a, b, n),
        plain_summary(s, n),
    ensures
        grouped::summary_names(a, s) == grouped::summary_names(b, s),
        grouped::summary_columns(q, a, s) == grouped::summary_columns(q, b, s),
{
    hide(grouped::summary_columns);
    let keys = keys_of(s);
    let aggs = aggregates_of(s);
    lemma_first_names(keys, n, a.columns, b.columns, a.columns, b.columns, keys.len());
    lemma_aggregate_names(a, b, keys, aggs, n, aggs.len());
    lemma_key_types(q, a, b, s, n, keys.len());
    lemma_aggregate_types(q, a, b, s, n, aggs.len());
    lemma_columns_same(q, a, b, s);
}

proof fn lemma_summary_stage(q: Asked, a: Tabled, b: Tabled, s: Stage, n: vstd::iset::ISet<Text>)
    requires
        tables_alike(a, b, n),
        plain_summary(s, n),
    ensures
        tables_alike(after_stage(q, a, s), after_stage(q, b, s), grown(a, s, n)),
{
    hide(grouped::summary_names);
    hide(grouped::summary_columns);
    lemma_same_columns(q, a, b, s, n);
    let keys = keys_of(s);
    assert(grouped::keyed_plainly(s)) by {
        assert forall|j: int| 0 <= j < keys.len() implies !((
        #[trigger] keys[j]).gives is Several) by {
            assert(plain_item(keys[j], n));
        }
    }
    let names = grouped::summary_names(a, s);
    let l = grouped::summaries(q, a, s, names);
    let r = grouped::summaries(q, b, s, names);
    let none = Map::<Text, Text>::empty();
    let m = grown(a, s, n);
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(none, m, l(x), r(y)) by {
        assert forall|f: Fate<Seq<Record>>| #[trigger] l(x)(f) implies exists|g: Fate<Seq<Record>>|
         #[trigger]
            r(y)(g) && paired(none, m, f, g) by {
            lemma_summaries(q, a, b, s, n, names, x, y, f);
            assert(paired(none, m, f, f));
        }
    }
    assert forall|x: Seq<Record>, y: Seq<Record>|
        paired(a.stored, n, Ok(x), Ok(y)) implies #[trigger] rows_pair(none, m, r(x), l(y)) by {
        assert forall|f: Fate<Seq<Record>>| #[trigger] r(x)(f) implies exists|g: Fate<Seq<Record>>|
         #[trigger]
            l(y)(g) && paired(none, m, f, g) by {
            lemma_summaries(q, b, a, s, n, names, x, y, f);
            assert(paired(none, m, f, f));
        }
    }
    lemma_then(a.stored, none, n, m, a.may, b.may, l, r);
    lemma_then(a.stored, none, n, m, b.may, a.may, r, l);
    lemma_any_order(none, m, then(a.may, l), then(b.may, r));
    lemma_any_order(none, m, then(b.may, r), then(a.may, l));
    super::grouped::lemma_after_is(q, a, s);
    super::grouped::lemma_after_is(q, b, s);
    let u = after_stage(q, a, s);
    let w = after_stage(q, b, s);
    reveal_with_fuel(step, 2);
    reveal_with_fuel(grouped::summarized, 2);
    assert(u.may == in_any_order(then(a.may, l)));
    assert(w.may == in_any_order(then(b.may, r)));
    assert(u.stored == none && w.stored == none);
    assert(u.given == a.given && w.given == b.given);
    assert(u.open == w.open);
}

proof fn lemma_sampled(a: Tabled, b: Tabled, k: int, n: vstd::iset::ISet<Text>)
    requires
        tables_alike(a, b, n),
    ensures
        tables_alike(sampled(a, k), sampled(b, k), n),
{
    lemma_any_order(a.stored, n, a.may, b.may);
    lemma_any_order(a.stored, n, b.may, a.may);
    lemma_cut(with_rows(a, in_any_order(a.may)), with_rows(b, in_any_order(b.may)), k, n);
}

pub(in crate::kql) proof fn lemma_stage(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    n: vstd::iset::ISet<Text>,
)
    requires
        tables_alike(a, b, n),
        plain_stage(q, a, s, n),
    ensures
        tables_alike(after_stage(q, a, s), after_stage(q, b, s), grown(a, s, n)),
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
            lemma_then(a.stored, a.stored, n, n, a.may, b.may, l, r);
            lemma_then(a.stored, a.stored, n, n, b.may, a.may, r, l);
        },
        Does::Take(word, c) => {
            assert(after(q, a) == after(q, b));
            let many = count_of(after(q, a), c)->0;
            lemma_cut(a, b, many, n);
            lemma_sampled(a, b, many, n);
        },
        Does::Sort(_) => {},
        Does::Top(c, _) => {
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
                grown(a, s, n),
                count(x),
                count(y),
            ) by {
                let u = seq![
                    set_value(Map::empty(), Seq::empty(), name@, Value::Int(x.len() as int)),
                ];
                assert(paired(Map::empty(), grown(a, s, n), Ok(u), Ok(u)));
                assert(count(y)(Ok(u)));
            }
            lemma_then(a.stored, Map::empty(), n, grown(a, s, n), a.may, b.may, count, count);
            lemma_then(a.stored, Map::empty(), n, grown(a, s, n), b.may, a.may, count, count);
        },
        Does::Project(_) => lemma_items_stage(q, a, b, s, n),
        Does::Extend(_) => lemma_items_stage(q, a, b, s, n),
        Does::Summarize(..) => lemma_summary_stage(q, a, b, s, n),
        _ => {},
    }
}

/// The names of [`grown`] after the first `k` of some stages.
pub(in crate::kql) open spec fn grown_after(
    q: Asked,
    t: Tabled,
    of: Seq<Stage>,
    n: vstd::iset::ISet<Text>,
    k: nat,
) -> vstd::iset::ISet<Text>
    decreases k,
{
    if 0 < k <= of.len() {
        let m = (k - 1) as nat;
        grown(after_stages(q, t, of, m), of[m as int], grown_after(q, t, of, n, m))
    } else {
        n
    }
}

/// The same after each of a list of such stages.
pub(in crate::kql) proof fn lemma_stages(
    q: Asked,
    a: Tabled,
    b: Tabled,
    of: Seq<Stage>,
    k: nat,
    n: vstd::iset::ISet<Text>,
)
    requires
        tables_alike(a, b, n),
        k <= of.len(),
        forall|i: int|
            0 <= i < k ==> plain_stage(
                q,
                after_stages(q, a, of, i as nat),
                #[trigger] of[i],
                grown_after(q, a, of, n, i as nat),
            ),
    ensures
        tables_alike(
            after_stages(q, a, of, k),
            after_stages(q, b, of, k),
            grown_after(q, a, of, n, k),
        ),
    decreases k,
{
    if k > 0 {
        let m = (k - 1) as nat;
        lemma_stages(q, a, b, of, m, n);
        let some = grown_after(q, a, of, n, m);
        assert(plain_stage(q, after_stages(q, a, of, m), of[m as int], some));
        lemma_stage(q, after_stages(q, a, of, m), after_stages(q, b, of, m), of[m as int], some);
    }
}

} // verus!
