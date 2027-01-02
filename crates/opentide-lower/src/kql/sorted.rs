//! `sort` and `order by` (#5243): a module has no order where nothing of its query reads one, so
//! the lowering leaves such a `sort` out, and says so.
//!
//! What the module then gives is what KQL's meaning allows, in some order: "the same rows"
//! ([`in_any_order`]). A stage after the `sort` has its rows in another order than KQL would
//! give it, so each has to make the same of them ([`turns`]): one that goes row by row does, and
//! `count`, and `distinct`, `top`, `join` and a `summarize` of counts ([`after`]). `take` does
//! not, and a query that has one keeps its `sort`, which is not covered.
//!
//! [`blends`] is said of the rows that the lowering has and those that the meaning has, and
//! [`lemma_along`] goes from each stage to the next.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop, each_row, is_order};
use opentide_semantics::meaning::said_of_one;
use opentide_semantics::value::{Key, Order, Record, Text, Value, column, key, one};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::meaning::tables::keyed::{
    keyed_at, keyed_rows, keyed_shape, plainly_kept, texts_kept, with_texts,
};
use super::meaning::tables::named::{
    gives_many, is_made, item_row, items_at, items_of, made_at, made_rows, refuses_items,
    same_but_nulls,
};
use super::meaning::tables::parsed::{
    parse_at, parse_rows, parses, parses_regex, parses_text, regex_at, regex_of_value, regex_row,
    regex_rows, sets_piece, with_pieces,
};
use super::meaning::tables::rows::{
    Rows, exactly, in_any_order, in_order_of, names_of, only_columns, picks, refused, reorders,
    row_by_row, set_value, then,
};
use super::meaning::tables::{
    Kept, as_kql_has, at_row, columns_of, comes_before, counted, dropped, first_stop,
    in_keys_order, in_sorted_order, is_left, is_null, kept_alone, key_at, keyed, listed_names,
    on_row, renamed_row, renamed_rows, sorted, sorted_of, sorts_of, step, ways_of, where_at,
    where_rows,
};
use super::meaning::values::converted;
use super::meaning::{Asked, Tabled, found, kept_as, own_function, test, type_of, value};

use super::staged::{after_stage, after_stages, covers_stage};
use super::tree::{Does, Expr, Gives, Item, Parse, Piece, Says, Sort, Stage};
use super::types::Type;
mod after;

use crate::told::orders::{
    as_often, given, lemma_each_run, lemma_run_back, lemma_run_turned, lemma_same_has,
    lemma_same_len, lemma_same_turned, lemma_turned_back, lemma_turned_same, run_on, turned,
};
use crate::told::rows::{lemma_sorted_order, lemma_stands_order, stands};

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether something of a query that names these may read the order of its rows.
pub(in crate::kql) uninterp spec fn order_is_read(names: Set<Text>) -> bool;

/// Whether a key of a sort comes to a value at a row, and to one that KQL can order.
pub(in crate::kql) open spec fn has_key(
    q: Asked,
    t: Tabled,
    s: Stage,
    row: Record,
    j: int,
) -> bool {
    exists|v: Value| #[trigger] key_at(q, t, s, row, j, Ok(v)) && (key(v) is Missing ==> is_null(v))
}

/// Whether each key of a `sort` comes to a value at each row that may come.
pub(in crate::kql) open spec fn can_sort(q: Asked, t: Tabled, s: Stage) -> bool {
    s.is matches Does::Sort(sorts) && {
        &&& forall|j: int| 0 <= j < sorts@.len() ==> (#[trigger] sorts@[j]).by is Some
        &&& forall|rows: Seq<Record>, i: int, j: int|
            #![trigger (t.may)(Ok(rows)), has_key(q, t, s, rows[i], j)]
            (t.may)(Ok(rows)) && 0 <= i < rows.len() && 0 <= j < sorts@.len() ==> has_key(
                q,
                t,
                s,
                rows[i],
                j,
            )
    }
}

/// Whether one of some stages is a `sort`.
pub(in crate::kql) open spec fn sorts(of: Seq<Stage>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).is is Sort
}

/// What a stage that goes row by row says that each row gives, of the rows before it.
pub(in crate::kql) type Each = spec_fn(Seq<Record>) -> spec_fn(int, Fate<Seq<Record>>) -> bool;

/// Whether what a row gives depends on that row alone.
pub(in crate::kql) open spec fn of_the_row(one: Each) -> bool {
    forall|a: Seq<Record>, i: int, b: Seq<Record>, k: int, g: Fate<Seq<Record>>|
        #![trigger one(a)(i, g), one(b)(k, g)]
        0 <= i < a.len() && 0 <= k < b.len() && a[i] == b[k] && one(a)(i, g) ==> one(b)(k, g)
}

/// Whether what a row gives depends on that row alone, and stops nothing but itself.
pub(in crate::kql) open spec fn alone(one: Each) -> bool {
    &&& of_the_row(one)
    &&& forall|a: Seq<Record>, i: int, g: Fate<Seq<Record>>| #[trigger]
        one(a)(i, g) && 0 <= i < a.len() ==> (g matches Err(stop) ==> stop is Row)
}

/// Whether what a row gives depends on that row alone, and stops that row or the run.
pub(in crate::kql) open spec fn alone_or_ends(one: Each) -> bool {
    &&& of_the_row(one)
    &&& forall|a: Seq<Record>, i: int, g: Fate<Seq<Record>>| #[trigger]
        one(a)(i, g) && 0 <= i < a.len() ==> (g matches Err(stop) ==> stop is Row || stop is Run)
}

/// What `where` says of each row.
pub(in crate::kql) open spec fn where_each(q: Asked, t: Tabled, e: Expr) -> Each {
    |rows: Seq<Record>| where_at(q, t, e, rows)
}

/// What a stage of items says of each row.
pub(in crate::kql) open spec fn items_each(q: Asked, t: Tabled, s: Stage) -> Each {
    |rows: Seq<Record>| made_at(q, t, s, rows)
}

/// What a `parse` says of each row.
pub(in crate::kql) open spec fn parse_each(q: Asked, t: Tabled, p: Parse, e: Expr) -> Each {
    if p.regex {
        |rows: Seq<Record>| regex_at(q, t, p, e, rows)
    } else {
        |rows: Seq<Record>| parse_at(q, t, p, e, rows)
    }
}

/// What a stage that goes row by row makes of rows.
pub(in crate::kql) open spec fn by_each(one: Each) -> spec_fn(Seq<Record>) -> Rows {
    |rows: Seq<Record>| row_by_row(rows.len(), one(rows))
}

/// Whether an expression is a column of the table, by its name: such a key comes to a value
/// at every row, so no order of the rows changes which row stops a sort first.
pub(in crate::kql) open spec fn is_column(t: Tabled, e: Expr) -> bool {
    e.says matches Says::Name(n) && found(t.columns, n.text@) is Some
}

/// Whether an item counts the rows of its group: `count()`, under any name.
pub(in crate::kql) open spec fn counts_rows(it: Item) -> bool {
    match it.gives {
        Gives::Unnamed(e) => is_count(e),
        Gives::Named(_, Some(e)) => is_count(e),
        _ => false,
    }
}

/// Whether an expression is `count()`, the aggregate of that name.
pub(in crate::kql) open spec fn is_count(e: Expr) -> bool {
    e.says matches Says::Call(c) && c.name@ == "count"@ && c.args@.len() == 0 && own_function(
        c,
    ) is None
}

/// Whether a stage makes the same of rows that come in another order.
pub(in crate::kql) open spec fn commutes(q: Asked, t: Tabled, s: Stage) -> bool {
    match s.is {
        Does::Where(Some(e)) => alone(where_each(q, t, e)),
        Does::Extend(_) | Does::Project(_) => !gives_many(s) && alone(items_each(q, t, s)),
        Does::Parse(p) => p.of matches Some(e) && alone(parse_each(q, t, p, e)),
        Does::Where(None)
        | Does::ParseKv(_)
        | Does::Fewer(..)
        | Does::Rename(_)
        | Does::Count(_)
        | Does::Sort(_)
        | Does::Serialize
        | Does::Listed(_)
        | Does::Reorder(..)
        | Does::Render => true,
        Does::As(_, number) => number is None,
        // It gives one row of each that are the same, however they come. The columns that it
        // lists are items, as `project`'s are.
        Does::Distinct(star, _) => star || (!gives_many(s) && alone(items_each(q, t, s))),
        // It sorts the rows anew: the first of them in the order of its keys, whatever order
        // they had, and of rows tied any.
        Does::Top(_, by) => by_columns(t, by@),
        // The rows that `join` or `lookup` gives have no order, and which rows match, and
        // which of the left `innerunique` may keep, asks nothing of the order of the left.
        Does::Join(_) => true,
        // Without keys there is one row, and how many rows there are says what `count()` gives.
        // Of no other aggregate, and of no key, is this said here: a list is in the order of the
        // rows, and of two values that KQL holds for one, a key and the greatest take the first.
        Does::Summarize(aggs, keys) => keys@.len() == 0 && forall|i: int|
            0 <= i < aggs@.len() ==> counts_rows(#[trigger] aggs@[i]),
        _ => false,
    }
}

/// Whether a `top` goes by columns alone.
pub(in crate::kql) open spec fn by_columns(t: Tabled, by: Seq<Sort>) -> bool {
    &&& by.len() > 0
    &&& forall|j: int|
        0 <= j < by.len() ==> ((#[trigger] by[j]).by matches Some(e) && is_column(t, e))
}

/// Whether each stage after a `sort` makes the same of rows in another order. It is said of
/// the table that the lowering has there, in which each `sort` is left out.
pub(in crate::kql) open spec fn settles(q: Asked, t: Tabled, of: Seq<Stage>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < of.len() && (#[trigger] of[i]).is is Sort ==> commutes(
            q,
            after_stages(q, t, of, j as nat),
            #[trigger] of[j],
        )
}

// ------------------------------------------------------------------ the same rows in some order
/// Whether each outcome of the first is one of the second, in some order.
pub(in crate::kql) open spec fn blends(has: Rows, may: Rows) -> bool {
    forall|f: Fate<Seq<Record>>| #[trigger] has(f) ==> in_any_order(may)(f)
}

/// The two ways to say which rows an order gives.
pub(in crate::kql) proof fn lemma_in_order(rows: Seq<Record>, order: Seq<int>)
    ensures
        in_order_of(rows, order) == turned(rows, order),
{
    assert(in_order_of(rows, order) =~= turned(rows, order));
}

/// Rows with the same elements are in some order what is allowed.
pub(in crate::kql) proof fn lemma_some_order(may: Rows, a: Seq<Record>, b: Seq<Record>)
    requires
        may(Ok(a)),
        as_often(a, b),
    ensures
        in_any_order(may)(Ok(b)),
{
    let order = lemma_same_turned(a, b);
    lemma_in_order(a, order);
    assert(reorders(may, Ok(a), order, Ok(b)));
}

/// What is allowed in some order has the elements of rows that are allowed.
pub(in crate::kql) proof fn lemma_of_some_order(may: Rows, b: Seq<Record>) -> (a: Seq<Record>)
    requires
        in_any_order(may)(Ok(b)),
    ensures
        may(Ok(a)),
        as_often(a, b),
{
    let f = Ok::<Seq<Record>, Stop>(b);
    let (g, order) = choose|g: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
        reorders(may, g, order, f);
    let a = g->Ok_0;
    lemma_in_order(a, order);
    lemma_turned_same(a, order);
    a
}

/// A stop is allowed in some order where it is allowed.
pub(in crate::kql) proof fn lemma_stop_orders(may: Rows, stop: Stop)
    ensures
        in_any_order(may)(Err(stop)) <==> may(Err(stop)),
{
    let f = Err::<Seq<Record>, Stop>(stop);
    if may(f) {
        assert(reorders(may, f, Seq::empty(), f));
    }
    if in_any_order(may)(f) {
        let (g, order) = choose|g: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
            reorders(may, g, order, f);
        assert(g == f);
    }
}

/// What is allowed is allowed in some order.
pub(in crate::kql) proof fn lemma_blends_itself(may: Rows)
    ensures
        blends(may, may),
{
    assert forall|f: Fate<Seq<Record>>| #[trigger] may(f) implies in_any_order(may)(f) by {
        match f {
            Ok(rows) => lemma_some_order(may, rows, rows),
            Err(stop) => lemma_stop_orders(may, stop),
        }
    }
}

// ------------------------------------------------------------------ a stage of rows in another order
/// Whether a step makes the same of rows in another order, in some order.
pub(in crate::kql) open spec fn turns(make: spec_fn(Seq<Record>) -> Rows) -> bool {
    forall|a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>|
        #![trigger as_often(a, b), make(b)(f)]
        as_often(a, b) && make(b)(f) ==> in_any_order(make(a))(f)
}

/// Such a step goes along.
proof fn lemma_then_along(has: Rows, may: Rows, make: spec_fn(Seq<Record>) -> Rows)
    requires
        blends(has, may),
        turns(make),
    ensures
        blends(then(has, make), then(may, make)),
{
    let made = then(may, make);
    assert forall|f: Fate<Seq<Record>>| #[trigger] then(has, make)(f) implies in_any_order(made)(
        f,
    ) by {
        let g = choose|g: Fate<Seq<Record>>| #[trigger]
            has(g) && match g {
                Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
                Ok(rows) => make(rows)(f),
            };
        assert(in_any_order(may)(g));
        match g {
            Err(stop) => {
                lemma_stop_orders(may, stop);
                assert(made(f));
                lemma_stop_orders(made, stop);
            },
            Ok(b) => {
                let a = lemma_of_some_order(may, b);
                assert(in_any_order(make(a))(f));
                let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
                    reorders(make(a), h, order, f);
                let was = Ok::<Seq<Record>, Stop>(a);
                assert(may(was) && make(a)(h));
                assert(made(h));
                assert(reorders(made, h, order, f));
            },
        }
    }
}

/// A step that makes one row of each, by what that row is.
proof fn lemma_each_turns(make: spec_fn(Seq<Record>) -> Rows, of: spec_fn(Record, Record) -> bool)
    requires
        forall|rows: Seq<Record>, f: Fate<Seq<Record>>| #[trigger]
            make(rows)(f) <==> (f matches Ok(out) && out.len() == rows.len() && forall|i: int|
                0 <= i < rows.len() ==> of(#[trigger] out[i], rows[i])),
    ensures
        turns(make),
{
    assert forall|a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>|
        #![trigger as_often(a, b), make(b)(f)]
        as_often(a, b) && make(b)(f) implies in_any_order(make(a))(f) by {
        let out = f->Ok_0;
        let order = lemma_same_turned(a, b);
        let undo = lemma_turned_back(a, order);
        lemma_same_len(a, b);
        let first = turned(out, undo);
        assert forall|i: int| 0 <= i < a.len() implies of(#[trigger] first[i], a[i]) by {
            assert(0 <= undo[i] < b.len());
            assert(turned(b, undo)[i] == a[i]);
            assert(of(out[undo[i]], b[undo[i]]));
        }
        assert(make(a)(Ok(first)));
        lemma_turned_same(out, undo);
        lemma_some_order(make(a), first, out);
    }
}

/// What each of `n` rows gives, where each gives what `pick` says.
pub(in crate::kql) open spec fn all_given(n: nat, pick: spec_fn(int) -> Fate<Seq<Record>>) -> Seq<
    Seq<Record>,
> {
    Seq::new(n, |i: int| given(pick(i)))
}

/// Where no row stops the run, rows in another order give the same rows in another order.
proof fn lemma_picks_turned(
    n: nat,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    order: Seq<int>,
    other: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        is_order(order, n),
        forall|i: int| 0 <= i < n ==> #[trigger] other(i) == pick(order[i]),
        forall|i: int| 0 <= i < n ==> ((#[trigger] pick(i)) matches Err(stop) ==> stop is Row),
    ensures
        each_row(n, pick) is Ok,
        each_row(n, other) is Ok,
        as_often(each_row(n, other)->Ok_0, each_row(n, pick)->Ok_0),
{
    assert forall|i: int| 0 <= i < n implies ((#[trigger] other(i)) matches Err(stop)
        ==> stop is Row) by {
        assert(0 <= order[i] < n);
    }
    lemma_each_run(n, pick);
    lemma_each_run(n, other);
    let (was, is) = (all_given(n, pick), all_given(n, other));
    assert(is =~= turned(was, order)) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] is[i] == turned(was, order)[i] by {
            assert(0 <= order[i] < n);
        }
    }
    lemma_turned_same(was, order);
    lemma_run_turned(was, is);
}

/// A stop of a row is of that row or of the run.
proof fn lemma_only_ends(n: nat, pick: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        forall|i: int|
            0 <= i < n ==> ((#[trigger] pick(i)) matches Err(stop) ==> stop is Row || stop is Run),
    ensures
        each_row(n, pick) matches Err(stop) ==> stop is Run,
    decreases n,
{
    if n > 0 {
        lemma_only_ends((n - 1) as nat, pick);
        assert(pick(n - 1) matches Err(stop) ==> stop is Row || stop is Run);
    }
}

/// One row that stops the run stops all, wherever it stands.
proof fn lemma_each_ends(n: nat, pick: spec_fn(int) -> Fate<Seq<Record>>, k: int)
    requires
        forall|i: int|
            0 <= i < n ==> ((#[trigger] pick(i)) matches Err(stop) ==> stop is Row || stop is Run),
        0 <= k < n,
        pick(k) == Err::<Seq<Record>, Stop>(Stop::Run),
    ensures
        each_row(n, pick) == Err::<Seq<Record>, Stop>(Stop::Run),
    decreases n,
{
    let less = (n - 1) as nat;
    if k < n - 1 {
        lemma_each_ends(less, pick, k);
    } else {
        lemma_only_ends(less, pick);
    }
}

/// What one of the picks is, one of them in another order is.
proof fn lemma_picked_turned(
    n: nat,
    pick: spec_fn(int) -> Fate<Seq<Record>>,
    order: Seq<int>,
    k: int,
) -> (j: int)
    requires
        is_order(order, n),
        0 <= k < n,
    ensures
        0 <= j < n,
        order[j] == k,
{
    let all = Seq::new(n, |i: int| i);
    let to = turned(all, order);
    lemma_turned_same(all, order);
    assert(all[k] == k);
    assert(all.contains(k));
    lemma_same_has(all, to, k);
    let j = choose|j: int| 0 <= j < to.len() && to[j] == k;
    assert(0 <= order[j] < n);
    j
}

/// Picks for some rows are picks for the same rows in another order, and give as much.
proof fn lemma_picks_turn(one: Each, a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>)
    requires
        alone_or_ends(one),
        as_often(a, b),
        by_each(one)(b)(f),
    ensures
        in_any_order(by_each(one)(a))(f),
{
    let make = by_each(one);
    let n = b.len();
    let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger] picks(n, one(b), pick, f);
    lemma_same_len(a, b);
    let order = lemma_same_turned(b, a);
    let other = |i: int| pick(order[i]);
    assert forall|i: int| 0 <= i < n implies one(a)(i, #[trigger] other(i)) by {
        assert(0 <= order[i] < n);
        assert(turned(b, order)[i] == b[order[i]]);
        assert(one(b)(order[i], pick(order[i])));
    }
    assert forall|i: int| 0 <= i < n implies ((#[trigger] pick(i)) matches Err(stop) ==> stop is Row
        || stop is Run) by {
        assert(one(b)(i, pick(i)));
    }
    let g = each_row(n, other);
    assert(picks(n, one(a), other, g));
    assert(make(a)(g));
    let ended = Err::<Seq<Record>, Stop>(Stop::Run);
    if exists|k: int| 0 <= k < n && #[trigger] pick(k) == ended {
        let k = choose|k: int| 0 <= k < n && #[trigger] pick(k) == ended;
        lemma_each_ends(n, pick, k);
        let j = lemma_picked_turned(n, pick, order, k);
        assert forall|i: int| 0 <= i < n implies ((#[trigger] other(i)) matches Err(stop)
            ==> stop is Row || stop is Run) by {
            assert(one(a)(i, other(i)));
        }
        lemma_each_ends(n, other, j);
        lemma_stop_orders(make(a), Stop::Run);
    } else {
        assert forall|i: int| 0 <= i < n implies ((#[trigger] pick(i)) matches Err(stop)
            ==> stop is Row) by {
            assert(pick(i) != ended);
        }
        lemma_picks_turned(n, pick, order, other);
        lemma_some_order(make(a), g->Ok_0, f->Ok_0);
    }
}

/// A stage that goes row by row goes along where each row is asked alone, also one where a
/// row may stop the run.
pub(in crate::kql) proof fn lemma_ends_turn(one: Each)
    requires
        alone_or_ends(one),
    ensures
        turns(by_each(one)),
{
    let make = by_each(one);
    assert forall|a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>|
        #![trigger as_often(a, b), make(b)(f)]
        as_often(a, b) && make(b)(f) implies in_any_order(make(a))(f) by {
        lemma_picks_turn(one, a, b, f);
    }
}

/// A stage that goes row by row goes along where each row is asked alone.
pub(in crate::kql) proof fn lemma_rows_turn(one: Each)
    requires
        alone(one),
    ensures
        turns(by_each(one)),
{
    lemma_ends_turn(one);
}

/// Two such steps, one after the other, are one.
proof fn lemma_turns_then(
    first: spec_fn(Seq<Record>) -> Rows,
    next: spec_fn(Seq<Record>) -> Rows,
    both: spec_fn(Seq<Record>) -> Rows,
)
    requires
        turns(first),
        turns(next),
        forall|rows: Seq<Record>| #[trigger] both(rows) == then(first(rows), next),
    ensures
        turns(both),
{
    assert forall|a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>|
        #![trigger as_often(a, b), both(b)(f)]
        as_often(a, b) && both(b)(f) implies in_any_order(both(a))(f) by {
        assert(blends(first(b), first(a)));
        lemma_then_along(first(b), first(a), next);
        assert(both(b) == then(first(b), next));
        assert(both(a) == then(first(a), next));
    }
}

// ------------------------------------------------------------------ an order by keys
/// The key of a value as a sort reads it: a null and a NaN are one.
pub(in crate::kql) open spec fn sort_key(v: Value) -> Key {
    if is_null(v) {
        Key::Missing
    } else {
        key(v)
    }
}

/// How a stage's directions are said of an order.
pub(in crate::kql) open spec fn by_ways(ways: Seq<(bool, bool)>) -> Seq<(Dir, Place)> {
    ways.map_values(
        |way: (bool, bool)|
            (
                if way.0 {
                    Dir::Asc
                } else {
                    Dir::Desc
                },
                if way.1 {
                    Place::First
                } else {
                    Place::Last
                },
            ),
    )
}

/// Where the first parts say which row comes first, all of them do.
proof fn lemma_stays_first(by: Seq<(Dir, Place)>, a: Seq<Key>, b: Seq<Key>, m: nat, n: nat)
    requires
        m <= n <= by.len(),
        stands(by, a, b, m) is Before,
    ensures
        stands(by, a, b, n) is Before,
    decreases n,
{
    if m < n {
        lemma_stays_first(by, a, b, m, (n - 1) as nat);
    }
}

/// A row that comes before another by its keys stands before it.
pub(in crate::kql) proof fn lemma_comes_stands(
    a: Seq<Value>,
    b: Seq<Value>,
    ways: Seq<(bool, bool)>,
    k: nat,
)
    requires
        a.len() == ways.len(),
        b.len() == ways.len(),
        forall|i: int| 0 <= i < a.len() ==> (key(#[trigger] a[i]) is Missing ==> is_null(a[i])),
        forall|i: int| 0 <= i < b.len() ==> (key(#[trigger] b[i]) is Missing ==> is_null(b[i])),
        k <= ways.len(),
        comes_before(a, b, ways, k),
        stands(
            by_ways(ways),
            a.map_values(|v: Value| sort_key(v)),
            b.map_values(|v: Value| sort_key(v)),
            k,
        ) is Tied,
    ensures
        stands(
            by_ways(ways),
            a.map_values(|v: Value| sort_key(v)),
            b.map_values(|v: Value| sort_key(v)),
            ways.len(),
        ) is Before,
    decreases ways.len() - k,
{
    let by = by_ways(ways);
    let (x, y) = (a.map_values(|v: Value| sort_key(v)), b.map_values(|v: Value| sort_key(v)));
    if k < ways.len() {
        let here = stands(by, x, y, k + 1);
        assert(x[k as int] == sort_key(a[k as int]));
        assert(y[k as int] == sort_key(b[k as int]));
        if here is Tied {
            lemma_comes_stands(a, b, ways, k + 1);
        } else {
            assert(here is Before);
            lemma_stays_first(by, x, y, k + 1, ways.len());
        }
    }
}

/// Rows can be put in the order of their keys.
proof fn lemma_an_order(all: Seq<Seq<Value>>, ways: Seq<(bool, bool)>) -> (order: Seq<int>)
    requires
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).len() == ways.len(),
        forall|i: int, j: int|
            0 <= i < all.len() && 0 <= j < ways.len() ==> (key(#[trigger] all[i][j]) is Missing
                ==> is_null(all[i][j])),
    ensures
        is_order(order, all.len()),
        in_sorted_order(all, order, ways),
{
    let by = by_ways(ways);
    let of = |i: int| all[i].map_values(|v: Value| sort_key(v));
    let stand = |a: int, b: int| stands(by, of(a), of(b), by.len());
    let n = all.len();
    let items = Seq::new(n, |i: int| i);
    assert forall|a: int, b: int| #[trigger]
        stand(b, a) == opentide_semantics::value::turned(stand(a, b)) by {
        lemma_stands_order(by, of(a), of(b), of(b));
    }
    assert forall|a: int, b: int, c: int|
        !(#[trigger] stand(a, b) is After) && !(#[trigger] stand(b, c) is After) implies !(stand(
        a,
        c,
    ) is After) by {
        lemma_stands_order(by, of(a), of(b), of(c));
    }
    lemma_sorted_order(items, stand, |i: int| i);
    let order = opentide_semantics::function::sorted(items, stand);
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] order[i] < n by {
        assert(items.contains(order[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < order.len() implies !comes_before(
        #[trigger] all[order[j]],
        #[trigger] all[order[i]],
        ways,
        0,
    ) by {
        let (a, b) = (order[i], order[j]);
        assert(!(stand(a, b) is After));
        assert(0 <= a < n && 0 <= b < n);
        if comes_before(all[b], all[a], ways, 0) {
            lemma_comes_stands(all[b], all[a], ways, 0);
            assert(stand(b, a) is Before);
            assert(stand(b, a) == opentide_semantics::value::turned(stand(a, b)));
        }
    }
    order
}

/// Keys that all come to a value stop nothing.
pub(in crate::kql) proof fn lemma_no_stop(fates: Seq<Seq<Fate<Value>>>, n: nat)
    requires
        n <= fates.len(),
        forall|i: int, j: int|
            0 <= i < fates.len() && 0 <= j < fates[i].len() ==> (#[trigger] fates[i][j]) is Ok,
    ensures
        first_stop(fates, n) is None,
    decreases n,
{
    if n > 0 {
        lemma_no_stop(fates, (n - 1) as nat);
    }
}

/// The values that the keys of a `sort` come to at a row.
spec fn keys_here(q: Asked, t: Tabled, s: Stage, row: Record) -> Seq<Value> {
    Seq::new(
        sorts_of(s).len(),
        |j: int|
            choose|v: Value| #[trigger]
                key_at(q, t, s, row, j, Ok(v)) && (key(v) is Missing ==> is_null(v)),
    )
}

/// A `sort` allows its rows in some order: that of its keys.
proof fn lemma_sort_gives(q: Asked, t: Tabled, s: Stage, rows: Seq<Record>) -> (out: Seq<Record>)
    requires
        s.is matches Does::Sort(of) && of@ == sorts_of(s),
        (t.may)(Ok(rows)),
        forall|j: int| 0 <= j < sorts_of(s).len() ==> (#[trigger] sorts_of(s)[j]).by is Some,
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < sorts_of(s).len() ==> #[trigger] has_key(
                q,
                t,
                s,
                rows[i],
                j,
            ),
    ensures
        (step(q, t, s).may)(Ok(out)),
        as_often(rows, out),
{
    let ways = ways_of(sorts_of(s));
    let all = rows.map_values(|row: Record| keys_here(q, t, s, row));
    let fates = all.map_values(|k: Seq<Value>| k.map_values(|v: Value| Ok::<Value, Stop>(v)));
    assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < ways.len() implies (key(
        #[trigger] all[i][j],
    ) is Missing ==> is_null(all[i][j])) && key_at(q, t, s, rows[i], j, Ok(all[i][j])) by {
        assert(has_key(q, t, s, rows[i], j));
    }
    let order = lemma_an_order(all, ways);
    let out = in_order_of(rows, order);
    let f = Ok::<Seq<Record>, Stop>(out);
    lemma_in_order(rows, order);
    lemma_turned_same(rows, order);
    assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] fates[i]).len() == sorts_of(
        s,
    ).len() && forall|j: int|
        0 <= j < sorts_of(s).len() ==> key_at(q, t, s, rows[i], j, #[trigger] fates[i][j]) by {
        assert forall|j: int| 0 <= j < sorts_of(s).len() implies key_at(
            q,
            t,
            s,
            rows[i],
            j,
            #[trigger] fates[i][j],
        ) by {
            assert(fates[i][j] == Ok::<Value, Stop>(all[i][j]));
        }
    }
    lemma_no_stop(fates, rows.len());
    let back = fates.map_values(|k: Seq<Fate<Value>>| k.map_values(|v: Fate<Value>| v->Ok_0));
    assert(back =~= all) by {
        assert forall|i: int| 0 <= i < all.len() implies back[i] == all[i] by {
            assert(back[i] =~= all[i]);
        }
    }
    let was = Ok::<Seq<Record>, Stop>(rows);
    assert(reorders(exactly(was), was, order, f));
    assert(sorted_of(sorts_of(s), keyed(q, t, s, rows), rows, fates, order, f));
    assert((t.may)(was));
    let made = in_keys_order(q, t, s);
    assert(sorted(q, t, s) == made);
    assert(step(q, t, s) == made);
    assert((made.may)(f));
    out
}

/// A `sort` that is left out: the rows are those that it allows, in some order.
proof fn lemma_sort_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        can_sort(q, has, s),
    ensures
        blends(has.may, step(q, may, s).may),
        step(q, may, s).given == has.given,
        step(q, may, s).untold == has.untold,
        step(q, may, s).beside == has.beside,
        step(q, may, s).sorted,
{
    let made = step(q, may, s).may;
    assert forall|f: Fate<Seq<Record>>| #[trigger] (has.may)(f) implies in_any_order(made)(f) by {
        assert(in_any_order(may.may)(f));
        match f {
            Err(stop) => {
                lemma_stop_orders(may.may, stop);
                assert((may.may)(f));
                assert(made(f));
                lemma_stop_orders(made, stop);
            },
            Ok(b) => {
                let a = lemma_of_some_order(may.may, b);
                assert forall|i: int, j: int|
                    0 <= i < a.len() && 0 <= j < sorts_of(s).len() implies #[trigger] has_key(
                    q,
                    may,
                    s,
                    a[i],
                    j,
                ) by {
                    assert(a.contains(a[i]));
                    lemma_same_has(a, b, a[i]);
                    let k = choose|k: int| 0 <= k < b.len() && b[k] == a[i];
                    assert(has_key(q, has, s, b[k], j));
                    assert(on_row(q, has, a[i]) == on_row(q, may, a[i]));
                    let v = choose|v: Value| #[trigger]
                        key_at(q, has, s, b[k], j, Ok(v)) && (key(v) is Missing ==> is_null(v));
                    assert(key_at(q, may, s, a[i], j, Ok(v)));
                }
                let out = lemma_sort_gives(q, may, s, a);
                assert(as_often(out, b));
                lemma_some_order(made, out, b);
            },
        }
    }
}

// ------------------------------------------------------------------ the stages after a `sort`
/// What the items come to at a row is asked of the columns of its table, and of no other row.
proof fn lemma_items_same(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    rows: Seq<Record>,
    i: int,
    vs: Seq<Fate<Value>>,
)
    requires
        a == (Tabled { may: a.may, ..b }),
    ensures
        items_at(q, a, s, rows, i, vs) ==> items_at(q, b, s, rows, i, vs),
{
    assert(at_row(q, a, rows, i) == at_row(q, b, rows, i));
    if items_at(q, a, s, rows, i, vs) {
        let items = items_of(s);
        assert forall|k: int| 0 <= k < items.len() implies match (#[trigger] items[k]).gives {
            Gives::Named(_, Some(e)) => value(at_row(q, b, rows, i), e)(vs[k]),
            Gives::Unnamed(e) => value(at_row(q, b, rows, i), e)(vs[k]),
            _ => false,
        } by {
            let v = vs[k];
            assert(match items[k].gives {
                Gives::Named(_, Some(e)) => value(at_row(q, a, rows, i), e)(v),
                Gives::Unnamed(e) => value(at_row(q, a, rows, i), e)(v),
                _ => false,
            });
        }
    }
}

/// So what the row with a number gives.
proof fn lemma_made_same(
    q: Asked,
    a: Tabled,
    b: Tabled,
    s: Stage,
    rows: Seq<Record>,
    i: int,
    g: Fate<Seq<Record>>,
)
    requires
        a == (Tabled { may: a.may, ..b }),
        made_at(q, a, s, rows)(i, g),
    ensures
        made_at(q, b, s, rows)(i, g),
{
    let vs = choose|vs: Seq<Fate<Value>>|
        items_at(q, a, s, rows, i, vs) && is_made(s, g, #[trigger] item_row(a, s, rows[i], vs));
    lemma_items_same(q, a, b, s, rows, i, vs);
    assert(item_row(a, s, rows[i], vs) == item_row(b, s, rows[i], vs));
}

/// `where` goes along where it asks each row alone.
proof fn lemma_where_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        commutes(q, has, s),
        s.is matches Does::Where(e) && e is Some,
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).beside == step(q, may, s).beside,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    lemma_blends_itself(refused());
    if let Does::Where(Some(e)) = s.is {
        let one = where_each(q, has, e);
        lemma_rows_turn(one);
        assert forall|rows: Seq<Record>| #[trigger]
            where_at(q, has, e, rows) == where_at(q, may, e, rows) by {
            assert forall|i: int| #[trigger]
                at_row(q, has, rows, i) == at_row(q, may, rows, i) by {}
            assert(where_at(q, has, e, rows) =~= where_at(q, may, e, rows));
        }
        assert(where_rows(q, has, e) =~= by_each(one));
        assert(where_rows(q, may, e) =~= by_each(one));
        lemma_then_along(has.may, may.may, by_each(one));
    }
}

/// The rows that the two make. Said alone: to read all the stages there are is what costs.
proof fn lemma_step_makes(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Extend || s.is is Project,
        !gives_many(s),
    ensures
        step(q, t, s).given == t.given,
        step(q, t, s).untold == t.untold,
        step(q, t, s).beside == t.beside,
        step(q, t, s).sorted == t.sorted,
        step(q, t, s).may == if refuses_items(t.columns, s) {
            refused()
        } else {
            then(t.may, made_rows(q, t, s))
        },
{
}

/// What items make of rows goes along where they ask each row alone.
proof fn lemma_items_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        alone(items_each(q, has, s)),
    ensures
        blends(then(has.may, made_rows(q, has, s)), then(may.may, made_rows(q, may, s))),
{
    let one = items_each(q, has, s);
    lemma_rows_turn(one);
    assert forall|rows: Seq<Record>| #[trigger]
        made_at(q, has, s, rows) == made_at(q, may, s, rows) by {
        let (x, y) = (made_at(q, has, s, rows), made_at(q, may, s, rows));
        assert forall|i: int, g: Fate<Seq<Record>>| #[trigger] x(i, g) == y(i, g) by {
            if x(i, g) {
                lemma_made_same(q, has, may, s, rows, i, g);
            }
            if y(i, g) {
                lemma_made_same(q, may, has, s, rows, i, g);
            }
        }
        assert(x =~= y);
    }
    assert(made_rows(q, has, s) =~= by_each(one));
    assert(made_rows(q, may, s) =~= by_each(one));
    lemma_then_along(has.may, may.may, by_each(one));
}

/// `extend` and `project` go along where they ask each row alone.
proof fn lemma_made_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        commutes(q, has, s),
        s.is is Extend || s.is is Project,
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    lemma_blends_itself(refused());
    lemma_items_along(q, has, may, s);
    lemma_step_makes(q, has, s);
    lemma_step_makes(q, may, s);
}

/// What a `parse` makes of a row is asked of the columns of its table, and of no other row.
proof fn lemma_parse_same(q: Asked, a: Tabled, b: Tabled, p: Parse, e: Expr, rows: Seq<Record>)
    requires
        a == (Tabled { may: a.may, ..b }),
    ensures
        parse_at(q, a, p, e, rows) == parse_at(q, b, p, e, rows),
{
    let (x, y) = (parse_at(q, a, p, e, rows), parse_at(q, b, p, e, rows));
    assert forall|i: int, g: Fate<Seq<Record>>| #[trigger] x(i, g) == y(i, g) by {
        lemma_parses_same(q, a, b, p, e, rows, i, g);
        lemma_parses_same(q, b, a, p, e, rows, i, g);
    }
    assert(x =~= y);
}

/// What the columns of a pattern make of a row is asked of how the table keeps its names.
proof fn lemma_pieces_same(
    q: Asked,
    a: Tabled,
    b: Tabled,
    parts: Seq<Piece>,
    relaxed: bool,
    row: Record,
    of: Option<Seq<Text>>,
    n: nat,
    out: Record,
)
    requires
        a.stored == b.stored,
        with_pieces(q, a, parts, relaxed, row, of, n, out),
    ensures
        with_pieces(q, b, parts, relaxed, row, of, n, out),
    decreases n,
{
    if 0 < n <= parts.len() {
        let m = (n - 1) as nat;
        if parts[n - 1] is Column {
            let was = choose|was: Record|
                with_pieces(q, a, parts, relaxed, row, of, m, was) && #[trigger] sets_piece(
                    q,
                    a,
                    parts,
                    relaxed,
                    of,
                    n,
                    was,
                    out,
                );
            lemma_pieces_same(q, a, b, parts, relaxed, row, of, m, was);
            assert(sets_piece(q, b, parts, relaxed, of, n, was, out));
        } else {
            lemma_pieces_same(q, a, b, parts, relaxed, row, of, m, out);
        }
    }
}

proof fn lemma_parses_same(
    q: Asked,
    a: Tabled,
    b: Tabled,
    p: Parse,
    e: Expr,
    rows: Seq<Record>,
    i: int,
    g: Fate<Seq<Record>>,
)
    requires
        a == (Tabled { may: a.may, ..b }),
    ensures
        parse_at(q, a, p, e, rows)(i, g) ==> parse_at(q, b, p, e, rows)(i, g),
{
    assert(on_row(q, a, rows[i]) == on_row(q, b, rows[i]));
    let parts = p.parts@;
    let here = on_row(q, a, rows[i]);
    assert forall|of: Option<Seq<Text>>, out: Record| #[trigger]
        with_pieces(here, a, parts, p.relaxed, rows[i], of, parts.len(), out) implies with_pieces(
        here,
        b,
        parts,
        p.relaxed,
        rows[i],
        of,
        parts.len(),
        out,
    ) by {
        lemma_pieces_same(here, a, b, parts, p.relaxed, rows[i], of, parts.len(), out);
    }
    if parse_at(q, a, p, e, rows)(i, g) {
        let one = on_row(q, a, rows[i]);
        let v = choose|v: Fate<Value>|
            converted(one, value(one, e), type_of(one, e), Type::Str)(v) && #[trigger] parses(
                one,
                a,
                p,
                rows[i],
                v,
                g,
            );
        if v is Ok {
            lemma_text_same(
                one,
                a,
                b,
                p,
                rows[i],
                match v->Ok_0 {
                    Value::Str(s) => s,
                    _ => Seq::empty(),
                },
                g,
            );
        }
        assert(parses(one, b, p, rows[i], v, g));
    }
}

proof fn lemma_text_same(
    q: Asked,
    a: Tabled,
    b: Tabled,
    p: Parse,
    row: Record,
    text: Text,
    g: Fate<Seq<Record>>,
)
    requires
        parses_text(q, a, p, row, text, g),
        forall|of: Option<Seq<Text>>, out: Record| #[trigger]
            with_pieces(q, a, p.parts@, p.relaxed, row, of, p.parts@.len(), out) ==> with_pieces(
                q,
                b,
                p.parts@,
                p.relaxed,
                row,
                of,
                p.parts@.len(),
                out,
            ),
    ensures
        parses_text(q, b, p, row, text, g),
{
}

/// A row of `kind=regex` is the same of tables that differ in their rows alone.
proof fn lemma_regex_row_same(
    a: Tabled,
    b: Tabled,
    parts: Seq<Piece>,
    row: Record,
    got: Seq<Value>,
    n: nat,
)
    requires
        a.stored == b.stored,
    ensures
        regex_row(a, parts, row, got, n) == regex_row(b, parts, row, got, n),
    decreases n,
{
    if 0 < n <= parts.len() {
        lemma_regex_row_same(a, b, parts, row, got, (n - 1) as nat);
    }
}

/// So is what it makes of each.
proof fn lemma_regex_same(q: Asked, a: Tabled, b: Tabled, p: Parse, e: Expr, rows: Seq<Record>)
    requires
        a == (Tabled { may: a.may, ..b }),
    ensures
        regex_at(q, a, p, e, rows) == regex_at(q, b, p, e, rows),
{
    assert forall|i: int, g: Fate<Seq<Record>>| #[trigger]
        regex_at(q, a, p, e, rows)(i, g) == regex_at(q, b, p, e, rows)(i, g) by {
        lemma_regex_one_way(q, a, b, p, e, rows, i, g);
        lemma_regex_one_way(q, b, a, p, e, rows, i, g);
    }
    assert(regex_at(q, a, p, e, rows) =~= regex_at(q, b, p, e, rows));
}

proof fn lemma_regex_one_way(
    q: Asked,
    a: Tabled,
    b: Tabled,
    p: Parse,
    e: Expr,
    rows: Seq<Record>,
    i: int,
    g: Fate<Seq<Record>>,
)
    requires
        a == (Tabled { may: a.may, ..b }),
    ensures
        regex_at(q, a, p, e, rows)(i, g) ==> regex_at(q, b, p, e, rows)(i, g),
{
    let one = on_row(q, a, rows[i]);
    assert(one == on_row(q, b, rows[i]));
    if regex_at(q, a, p, e, rows)(i, g) {
        let v = choose|v: Fate<Value>|
            converted(one, value(one, e), type_of(one, e), Type::Str)(v)
                && #[trigger] regex_of_value(one, a, p, rows[i], v, g);
        if let Ok(x) = v {
            let s = match x {
                Value::Str(s) => s,
                _ => Seq::empty(),
            };
            lemma_regex_text_same(one, a, b, p, rows[i], s, g);
        }
        assert(regex_of_value(one, b, p, rows[i], v, g));
    }
}

proof fn lemma_regex_text_same(
    q: Asked,
    a: Tabled,
    b: Tabled,
    p: Parse,
    row: Record,
    s: Text,
    g: Fate<Seq<Record>>,
)
    requires
        a.stored == b.stored,
        parses_regex(q, a, p, row, s, g),
    ensures
        parses_regex(q, b, p, row, s, g),
{
    let n = p.parts@.len();
    assert forall|got: Seq<Value>| #[trigger]
        regex_row(a, p.parts@, row, got, n) == regex_row(b, p.parts@, row, got, n) by {
        lemma_regex_row_same(a, b, p.parts@, row, got, n);
    }
}

/// `parse` goes along where it asks each row alone.
proof fn lemma_parse_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        covers_stage(q, has, s),
        commutes(q, has, s),
        s.is is Parse,
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).beside == step(q, may, s).beside,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    if let Does::Parse(p) = s.is {
        if let Some(e) = p.of {
            let one = parse_each(q, has, p, e);
            lemma_rows_turn(one);
            if p.regex {
                assert forall|rows: Seq<Record>| #[trigger]
                    regex_at(q, has, p, e, rows) == regex_at(q, may, p, e, rows) by {
                    lemma_regex_same(q, has, may, p, e, rows);
                }
                assert(regex_rows(q, has, p, e) =~= by_each(one));
                assert(regex_rows(q, may, p, e) =~= by_each(one));
            } else {
                assert forall|rows: Seq<Record>| #[trigger]
                    parse_at(q, has, p, e, rows) == parse_at(q, may, p, e, rows) by {
                    lemma_parse_same(q, has, may, p, e, rows);
                }
                assert(parse_rows(q, has, p, e) =~= by_each(one));
                assert(parse_rows(q, may, p, e) =~= by_each(one));
            }
            lemma_then_along(has.may, may.may, by_each(one));
        }
    }
}

/// The rows that `parse-kv` makes are the same of rows in another order.
proof fn lemma_keyed_turns(q: Asked, given: Seq<(Text, Type)>, kept: Seq<Kept>)
    ensures
        turns(|rows: Seq<Record>| keyed_rows(q, given, kept, rows)),
{
    let one: Each = |rows: Seq<Record>| keyed_at(q, given, rows);
    reveal(said_of_one);
    assert(alone_or_ends(one));
    lemma_ends_turn(one);
    let texts = |row: Record| as_kql_has(kept, row);
    let next = |rows: Seq<Record>| exactly(Ok(with_texts(kept, rows)));
    assert forall|rows: Seq<Record>, f: Fate<Seq<Record>>| #[trigger]
        next(rows)(f) <==> (f matches Ok(out) && out.len() == rows.len() && forall|i: int|
            0 <= i < rows.len() ==> #[trigger] out[i] == texts(rows[i])) by {
        if f is Ok && f->Ok_0.len() == rows.len() && (forall|i: int|
            0 <= i < rows.len() ==> #[trigger] f->Ok_0[i] == texts(rows[i])) {
            assert(f->Ok_0 =~= with_texts(kept, rows));
        }
    }
    lemma_each_turns(next, |out: Record, row: Record| out == texts(row));
    let both = |rows: Seq<Record>| keyed_rows(q, given, kept, rows);
    assert forall|rows: Seq<Record>| #[trigger] both(rows) == then(by_each(one)(rows), next) by {
        assert(by_each(one)(rows) == row_by_row(rows.len(), keyed_at(q, given, rows)));
    }
    lemma_turns_then(by_each(one), next, both);
}

/// `parse-kv` goes along.
proof fn lemma_keyed_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        s.is is ParseKv,
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    if let Does::ParseKv(columns) = s.is {
        let given = columns_of(columns@);
        let kept = texts_kept(q, plainly_kept(keyed_shape(may, given)));
        assert(plainly_kept(keyed_shape(has, given)).columns == plainly_kept(
            keyed_shape(may, given),
        ).columns);
        assert(texts_kept(q, plainly_kept(keyed_shape(has, given))) == kept);
        let make = |rows: Seq<Record>| keyed_rows(q, given, kept, rows);
        lemma_keyed_turns(q, given, kept);
        lemma_then_along(has.may, may.may, make);
        assert(step(q, has, s).may =~= then(has.may, make));
        assert(step(q, may, s).may =~= then(may.may, make));
    }
}

/// `where`, `extend` and `project` go along where they ask each row alone.
proof fn lemma_each_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        commutes(q, has, s),
        (s.is matches Does::Where(e) && e is Some) || s.is is Extend || s.is is Project,
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).beside == step(q, may, s).beside,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    if s.is is Where {
        lemma_where_along(q, has, may, s);
    } else {
        lemma_made_along(q, has, may, s);
    }
}

/// `project-away`, `project-keep` and `project-rename` go along.
proof fn lemma_names_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        covers_stage(q, has, s),
        s.is is Fewer || s.is is Rename,
    ensures
        blends(step(q, has, s).may, step(q, may, s).may),
        step(q, has, s).given == step(q, may, s).given,
        step(q, has, s).untold == step(q, may, s).untold,
        step(q, has, s).beside == step(q, may, s).beside,
        step(q, has, s).sorted == step(q, may, s).sorted,
{
    match s.is {
        Does::Fewer(true, of) => {
            let names = if has.open {
                listed_names(of@)
            } else {
                names_of(has.columns.filter(is_left(of@, true)))
            };
            let make = kept_alone(has.stored, names);
            lemma_each_turns(
                make,
                |out: Record, row: Record|
                    same_but_nulls(out, only_columns(has.stored, row, names)),
            );
            lemma_then_along(has.may, may.may, make);
        },
        Does::Fewer(false, of) => {
            let left = has.columns.filter(is_left(of@, false));
            let named = listed_names(of@);
            let one = |r: Record| dropped(has.stored, r, left, has.columns, named);
            let make = |rows: Seq<Record>| exactly(Ok(rows.map_values(one)));
            assert forall|rows: Seq<Record>, f: Fate<Seq<Record>>| #[trigger]
                make(rows)(f) <==> (f matches Ok(out) && out.len() == rows.len() && forall|i: int|
                    0 <= i < rows.len() ==> #[trigger] out[i] == one(rows[i])) by {
                if f is Ok && f->Ok_0.len() == rows.len() && (forall|i: int|
                    0 <= i < rows.len() ==> #[trigger] f->Ok_0[i] == one(rows[i])) {
                    assert(f->Ok_0 =~= rows.map_values(one));
                }
            }
            lemma_each_turns(make, |out: Record, row: Record| out == one(row));
            lemma_then_along(has.may, may.may, make);
            assert(step(q, has, s).may =~= then(has.may, make));
            assert(step(q, may, s).may =~= then(may.may, make));
        },
        Does::Rename(pairs) => {
            let new = step(q, has, s).stored;
            let make = renamed_rows(has.stored, new, pairs@);
            lemma_each_turns(
                make,
                |out: Record, row: Record|
                    same_but_nulls(out, renamed_row(has.stored, new, row, pairs@)),
            );
            lemma_then_along(has.may, may.may, make);
        },
        _ => {},
    }
}

/// `count` goes along: the rows are as many.
proof fn lemma_count_along(has: Tabled, may: Tabled, name: Text)
    requires
        blends(has.may, may.may),
    ensures
        blends(counted(has, name).may, counted(may, name).may),
{
    let make = |rows: Seq<Record>|
        exactly(
            Ok(seq![set_value(Map::empty(), Seq::empty(), name, Value::Int(rows.len() as int))]),
        );
    assert forall|a: Seq<Record>, b: Seq<Record>, f: Fate<Seq<Record>>|
        #![trigger as_often(a, b), make(b)(f)]
        as_often(a, b) && make(b)(f) implies in_any_order(make(a))(f) by {
        lemma_same_len(a, b);
        assert(make(a)(f));
        lemma_blends_itself(make(a));
    }
    lemma_then_along(has.may, may.may, make);
    assert(counted(has, name).may =~= then(has.may, make));
    assert(counted(may, name).may =~= then(may.may, make));
}

/// A stage of rows in another order than the meaning has them gives what that stage allows, in
/// some order.
pub(in crate::kql) proof fn lemma_along(q: Asked, has: Tabled, may: Tabled, s: Stage)
    requires
        has == (Tabled { may: has.may, ..may }),
        blends(has.may, may.may),
        covers_stage(q, has, s),
        commutes(q, has, s),
    ensures
        blends(after_stage(q, has, s).may, step(q, may, s).may),
        after_stage(q, has, s).given == step(q, may, s).given,
        after_stage(q, has, s).untold == step(q, may, s).untold,
        after_stage(q, has, s).beside == step(q, may, s).beside,
        after_stage(q, has, s).sorted == step(q, may, s).sorted,
{
    match s.is {
        Does::Where(Some(_)) | Does::Extend(_) | Does::Project(_) => {
            lemma_each_along(q, has, may, s);
        },
        Does::Parse(_) => lemma_parse_along(q, has, may, s),
        Does::ParseKv(_) => lemma_keyed_along(q, has, may, s),
        Does::Where(None) => lemma_blends_itself(refused()),
        Does::Fewer(..) | Does::Rename(_) => lemma_names_along(q, has, may, s),
        Does::Count(name) => lemma_count_along(has, may, name@),
        Does::Sort(_) => lemma_sort_along(q, has, may, s),
        Does::Distinct(..) => after::lemma_distinct_along(q, has, may, s),
        Does::Top(..) => after::lemma_top_along(q, has, may, s),
        Does::Join(_) => after::lemma_join_along(q, has, may, s),
        Does::Summarize(..) => after::lemma_counts_along(q, has, may, s),
        _ => {},
    }
}

// ------------------------------------------------------------------ examples
/// `sort by a` is covered, of a column of whole numbers, where nothing of the query reads the
/// order.
proof fn check_a_sort_is_covered(q: Asked, t: Tabled, s: Stage, by: Expr)
    requires
        s.is matches Does::Sort(of) && of@.len() == 1 && of@[0].by == Some(by),
        by.says matches Says::Name(n) && found(t.columns, n.text@) == Some(Type::Long),
        !order_is_read(q.names),
    ensures
        covers_stage(q, t, s),
{
    assert forall|row: Record| #[trigger] has_key(q, t, s, row, 0) by {
        if let Says::Name(n) = by.says {
            let held = column(Value::Map(row), kept_as(t.stored, n.text@));
            lemma_one_key(held);
            assert(key_at(q, t, s, row, 0, Ok(one(held))));
        }
    }
}

/// A list of one is read as its element, so none is left.
proof fn lemma_one_key(v: Value)
    ensures
        key(one(v)) is Missing ==> one(v) is Missing,
        !(one(v) matches Value::List(items) && items.len() == 1),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_key(items[0]);
        }
    }
}

/// `where flag` after a `sort` makes the same of rows in another order.
proof fn check_a_where_commutes(q: Asked, t: Tabled, s: Stage, e: Expr)
    requires
        s.is == Does::Where(Some(e)),
        e.says matches Says::Name(n) && found(t.columns, n.text@) == Some(Type::Bool),
    ensures
        commutes(q, t, s),
{
    let one = where_each(q, t, e);
    let may = |row: Record| test(on_row(q, t, row), e);
    assert forall|rows: Seq<Record>, i: int| 0 <= i < rows.len() implies #[trigger] test(
        at_row(q, t, rows, i),
        e,
    ) == may(rows[i]) by {
        assert(test(at_row(q, t, rows, i), e) =~= may(rows[i]));
    }
}

} // verus!
