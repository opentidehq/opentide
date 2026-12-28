//! What the plans of a `FOREACH` give: first, the column of the value, what rows and
//! lists of rows share, and the `group` that lists the values of the field.
//!
//! Only ghost code: a normal build has none of it.
use super::given::{How, May, all_in_order, given, gives_so, is_read, rows_of, setting, then};
use super::meaning::{Asked, Named, field_of, value_of};
use super::results::{self, Known, Row, Setting, asked};
use crate::form::Value as _;
use crate::made::nodes::{is_node, lemma_group_says, lemma_set};
use crate::made::{lemma_absent, lemma_there, says_plan, says_term};
use crate::told::applied::lemma_column_there;
use crate::told::gives;
use crate::told::groups::{in_a_group, is_grouped, keys_by, keys_in, lemma_group_tells};
use crate::told::rows::within;
use crate::words::{ListKey, MissingKey};
use opentide_semantics::env::{Env, Scope, Table, Tuple, as_map, is_order};
use opentide_semantics::keys::{
    Group, as_keys, choices, different_keys, lacks, lemma_ints_are_the_same_key, product, with_ints,
};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::value::{
    Record, Text, Value, column, in_order, key, lemma_one_is_settled, lemma_one_is_the_same_key,
    one, over, with,
};
use opentide_semantics::{json as formal, module as means};
use vstd::prelude::*;
use vstd::seq_lib::lemma_flatten_concat;
use vstd::set_lib::{lemma_int_range, set_int_range};

verus! {

// ---- The column of the value
/// The column that holds the value that a `FOREACH` is at.
pub open spec fn each_name() -> Text {
    "$each"@
}

/// The parameter that a `FOREACH` gives its value by.
pub open spec fn param_name() -> Text {
    "v"@
}

/// What a row has there.
pub open spec fn each_at(row: Record) -> Value {
    one(column(Value::Map(row), each_name()))
}

/// The values that some rows have there.
pub open spec fn values_of(rows: Seq<Row>) -> Seq<Value> {
    rows.map_values(|r: Row| each_at(r.row))
}

/// The row that holds a value and nothing else.
pub open spec fn alone(v: Value) -> Record {
    seq![(each_name(), v)]
}

/// Such a row has that value and no other column.
pub proof fn lemma_alone(v: Value)
    ensures
        in_order(alone(v)),
        as_map(alone(v)) == Map::<Text, Value>::empty().insert(each_name(), v),
        each_at(alone(v)) == one(v),
{
    let r = alone(v);
    assert(r.drop_last() =~= Seq::empty());
    assert(as_map(r) == as_map(r.drop_last()).insert(r.last().0, r.last().1));
    assert(as_map(r) =~= Map::<Text, Value>::empty().insert(each_name(), v));
    lemma_column_there(r, each_name());
}

/// The column of the value is one that no query can name and no result shows.
pub proof fn lemma_hidden()
    ensures
        results::hidden(each_name()),
{
    reveal_strlit("$each");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    reveal_strlit("$before");
    assert("$each"@[1] != "$time"@[1]);
    assert("$each"@[1] != "$arrived"@[1]);
    assert("$each"@[1] != "$id"@[1]);
    assert("$each"@[1] != "$source"@[1]);
}

// ---- Lists of lists of rows
/// A function of every row, before the lists are put together or after.
pub proof fn lemma_flat_map<A, B>(of: Seq<Seq<A>>, f: spec_fn(A) -> B)
    ensures
        of.flatten().map_values(f) == of.map_values(|x: Seq<A>| x.map_values(f)).flatten(),
    decreases of.len(),
{
    let g = |x: Seq<A>| x.map_values(f);
    if of.len() == 0 {
        assert(of.map_values(g) =~= Seq::<Seq<B>>::empty());
        assert(of.flatten().map_values(f) =~= Seq::<B>::empty());
    } else {
        let rest = of.drop_last();
        lemma_flat_map(rest, f);
        assert(of =~= rest.push(of.last()));
        rest.lemma_flatten_push(of.last());
        assert(of.map_values(g) =~= rest.map_values(g).push(g(of.last())));
        rest.map_values(g).lemma_flatten_push(g(of.last()));
        assert((rest.flatten() + of.last()).map_values(f) =~= rest.flatten().map_values(f) + g(
            of.last(),
        ));
    }
}

/// Where the rows of a list begin among all.
pub open spec fn offset<A>(of: Seq<Seq<A>>, n: int) -> int {
    of.take(n).flatten().len() as int
}

/// A row of one of the lists is where that list begins, and on.
pub proof fn lemma_flat_at<A>(of: Seq<Seq<A>>, n: int, i: int)
    requires
        0 <= n < of.len(),
        0 <= i < of[n].len(),
    ensures
        0 <= offset(of, n) + i < of.flatten().len(),
        of.flatten()[offset(of, n) + i] == of[n][i],
{
    let front = of.take(n);
    let back = of.skip(n + 1);
    assert(of =~= front.push(of[n]) + back);
    lemma_flatten_concat(front.push(of[n]), back);
    front.lemma_flatten_push(of[n]);
}

/// Every row of all is a row of one of the lists.
pub proof fn lemma_flat_in<A>(of: Seq<Seq<A>>, j: int) -> (at: (int, int))
    requires
        0 <= j < of.flatten().len(),
    ensures
        0 <= at.0 < of.len(),
        0 <= at.1 < of[at.0].len(),
        j == offset(of, at.0) + at.1,
        of.flatten()[j] == of[at.0][at.1],
    decreases of.len(),
{
    let rest = of.drop_last();
    assert(of =~= rest.push(of.last()));
    rest.lemma_flatten_push(of.last());
    if j < rest.flatten().len() {
        let at = lemma_flat_in(rest, j);
        assert(of.take(at.0) =~= rest.take(at.0));
        assert(rest[at.0] == of[at.0]);
        at
    } else {
        assert(of.take(of.len() - 1) =~= rest);
        (of.len() - 1, j - rest.flatten().len())
    }
}

/// Empty lists at the end add nothing.
pub proof fn lemma_flat_empty_tail<A>(of: Seq<Seq<A>>, n: int)
    requires
        0 <= n <= of.len(),
        forall|m: int| n <= m < of.len() ==> (#[trigger] of[m]).len() == 0,
    ensures
        of.flatten() == of.take(n).flatten(),
    decreases of.len(),
{
    if n == of.len() {
        assert(of.take(n) =~= of);
    } else {
        let rest = of.drop_last();
        assert(of =~= rest.push(of.last()));
        rest.lemma_flatten_push(of.last());
        assert(of[of.len() - 1].len() == 0);
        assert(rest.flatten() + of.last() =~= rest.flatten());
        assert forall|m: int| n <= m < rest.len() implies (#[trigger] rest[m]).len() == 0 by {
            assert(rest[m] == of[m]);
        }
        lemma_flat_empty_tail(rest, n);
        assert(rest.take(n) =~= of.take(n));
    }
}

/// Lists that are the same rows, one for one, are the same rows together.
pub proof fn lemma_flat_same(a: Seq<Seq<Row>>, b: Seq<Seq<Row>>)
    requires
        a.len() == b.len(),
        forall|n: int| 0 <= n < a.len() ==> results::same_rows(#[trigger] a[n], b[n]),
    ensures
        results::same_rows(a.flatten(), b.flatten()),
    decreases a.len(),
{
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|n: int| 0 <= n < x.len() implies results::same_rows(
            #[trigger] x[n],
            y[n],
        ) by {
            assert(x[n] == a[n] && y[n] == b[n]);
        }
        lemma_flat_same(x, y);
        assert(a =~= x.push(a.last()));
        assert(b =~= y.push(b.last()));
        x.lemma_flatten_push(a.last());
        y.lemma_flatten_push(b.last());
        assert(results::same_rows(a[a.len() - 1], b[a.len() - 1]));
        let (all, other) = (a.flatten(), b.flatten());
        assert forall|i: int| 0 <= i < all.len() implies results::same_row(
            #[trigger] all[i],
            other[i],
        ) by {
            if i < x.flatten().len() {
                assert(all[i] == x.flatten()[i] && other[i] == y.flatten()[i]);
            } else {
                let j = i - x.flatten().len();
                assert(all[i] == a.last()[j] && other[i] == b.last()[j]);
            }
        }
    }
}

/// Rows that are the same as rows that are the same as others are the same as those.
pub proof fn lemma_same_twice(a: Seq<Row>, b: Seq<Row>, c: Seq<Row>)
    requires
        results::same_rows(a, b),
        results::same_rows(b, c),
    ensures
        results::same_rows(a, c),
{
    assert forall|i: int| 0 <= i < a.len() implies results::same_row(#[trigger] a[i], c[i]) by {
        assert(results::same_row(a[i], b[i]));
        assert(results::same_row(b[i], c[i]));
        assert forall|name: Text| !results::hidden(name) implies #[trigger] results::same_at(
            a[i].row,
            c[i].row,
            name,
        ) by {
            assert(results::same_at(a[i].row, b[i].row, name));
            assert(results::same_at(b[i].row, c[i].row, name));
        }
    }
}

// ---- Numbers
/// The picked numbers, and after them every number below `n` that is none of them.
proof fn lemma_filled(picks: Seq<int>, n: nat) -> (order: Seq<int>)
    requires
        picks.no_duplicates(),
    ensures
        order.no_duplicates(),
        picks.len() <= order.len(),
        forall|i: int| 0 <= i < picks.len() ==> #[trigger] order[i] == picks[i],
        forall|x: int| #[trigger] order.contains(x) <==> picks.contains(x) || 0 <= x < n,
    decreases n,
{
    if n == 0 {
        picks
    } else {
        let before = lemma_filled(picks, (n - 1) as nat);
        let last = n - 1;
        if before.contains(last) {
            before
        } else {
            let order = before.push(last);
            assert forall|x: int| #[trigger]
                order.contains(x) <==> before.contains(x) || x == last by {
                if before.contains(x) {
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == x;
                    assert(order[i] == x);
                }
                if x == last {
                    assert(order[before.len() as int] == x);
                }
            }
            order
        }
    }
}

/// Numbers below `n`, each once, begin an order of all of them.
pub proof fn lemma_completed(picks: Seq<int>, n: nat) -> (order: Seq<int>)
    requires
        picks.no_duplicates(),
        forall|i: int| 0 <= i < picks.len() ==> 0 <= #[trigger] picks[i] < n,
    ensures
        is_order(order, n),
        picks.len() <= n,
        forall|i: int| 0 <= i < picks.len() ==> #[trigger] order[i] == picks[i],
        forall|x: int| 0 <= x < n ==> #[trigger] order.contains(x),
{
    let order = lemma_filled(picks, n);
    assert forall|x: int| picks.contains(x) implies 0 <= x < n by {
        let i = choose|i: int| 0 <= i < picks.len() && picks[i] == x;
        assert(0 <= picks[i] < n);
    }
    order.unique_seq_to_set();
    lemma_int_range(0, n as int);
    assert(order.to_set() =~= set_int_range(0, n as int));
    assert forall|i: int| 0 <= i < n implies 0 <= #[trigger] order[i] < n by {
        assert(order.contains(order[i]));
    }
    assert forall|x: int| 0 <= x < n implies #[trigger] order.contains(x) by {}
    order
}

// ---- The values of the field
/// What a term that reads a column gives of a row, before a list of one is that one.
pub open spec fn read_raw(e: Env, of: Named, row: Record) -> Value {
    super::column::raw(e, of, row)
}

/// Whether a term reads this column, in every world.
pub open spec fn reads_column(term: formal::Json, of: Named) -> bool {
    forall|w: World, x: means::Term, here: Scope|
        #![trigger says_term(term, x), read_raw(w.env, of, here.row)]
        says_term(term, x) ==> gives(w, x, here, read_raw(w.env, of, here.row))
}

/// The values of a field in a row are those that a key takes one of, or the same as one.
proof fn lemma_is_value(q: Asked, of: Named, v: Value)
    ensures
        results::is_value_of(q, of, v) <==> !(v is Missing) && one(v) == v && exists|n: int|
            0 <= n < choices(read_raw(q.env, of, q.row), ListKey::Each).len() && key(
                #[trigger] choices(read_raw(q.env, of, q.row), ListKey::Each)[n],
            ) == key(v),
{
    let raw = read_raw(q.env, of, q.row);
    let own = value_of(q, of);
    super::column::lemma_raw(q, of);
    assert(own == one(raw));
    let found = choices(raw, ListKey::Each);
    lemma_one_is_settled(v);
    match own {
        Value::List(items) => {
            if items.len() == 0 {
                assert(found =~= seq![Value::Missing]);
            } else {
                assert(found =~= items.map_values(|x: Value| one(x)));
                assert forall|n: int| 0 <= n < items.len() implies key(#[trigger] found[n]) == key(
                    items[n],
                ) by {
                    lemma_one_is_the_same_key(items[n]);
                }
                if results::is_value_of(q, of, v) {
                    let n = choose|n: int|
                        0 <= n < items.len() && key(#[trigger] items[n]) == key(v);
                    assert(key(found[n]) == key(v));
                }
                if exists|n: int| 0 <= n < found.len() && key(#[trigger] found[n]) == key(v) {
                    let n = choose|n: int|
                        0 <= n < found.len() && key(#[trigger] found[n]) == key(v);
                    assert(key(items[n]) == key(v));
                }
            }
        },
        _ => {
            assert(found =~= seq![own]);
            assert(found[0] == own);
        },
    }
}

/// What a key takes of a value is settled: it is no list of one.
proof fn lemma_choices_settled(raw: Value, list: ListKey)
    ensures
        forall|n: int|
            0 <= n < choices(raw, list).len() ==> one(#[trigger] choices(raw, list)[n]) == choices(
                raw,
                list,
            )[n],
{
    assert forall|n: int| 0 <= n < choices(raw, list).len() implies one(
        #[trigger] choices(raw, list)[n],
    ) == choices(raw, list)[n] by {
        lemma_one_is_settled(raw);
        lemma_one_is_settled(Value::Missing);
        assert(one(Value::Missing) == Value::Missing);
        if let Value::List(items) = one(raw) {
            if n < items.len() {
                lemma_one_is_settled(items[n]);
            }
        }
    }
}

/// The keys once each are of the given ones, and have one like each of them.
proof fn lemma_each_kept(all: Seq<Seq<Value>>)
    ensures
        forall|i: int|
            0 <= i < different_keys(all).len() ==> all.contains(#[trigger] different_keys(all)[i]),
        forall|j: int|
            #![trigger all[j]]
            0 <= j < all.len() ==> exists|i: int|
                0 <= i < different_keys(all).len() && as_keys(#[trigger] different_keys(all)[i])
                    == as_keys(all[j]),
    decreases all.len(),
{
    if all.len() > 0 {
        let rest = all.drop_last();
        lemma_each_kept(rest);
        let before = different_keys(rest);
        let now = different_keys(all);
        assert forall|i: int| 0 <= i < now.len() implies all.contains(#[trigger] now[i]) by {
            if i < before.len() {
                assert(now[i] == before[i]);
                assert(rest.contains(before[i]));
                let j = choose|j: int| 0 <= j < rest.len() && rest[j] == before[i];
                assert(all[j] == now[i]);
            } else {
                assert(all[all.len() - 1] == now[i]);
            }
        }
        assert forall|j: int| #![trigger all[j]] 0 <= j < all.len() implies exists|i: int|
            0 <= i < now.len() && as_keys(#[trigger] now[i]) == as_keys(all[j]) by {
            if j < rest.len() {
                assert(rest[j] == all[j]);
                let i = choose|i: int|
                    0 <= i < before.len() && as_keys(#[trigger] before[i]) == as_keys(rest[j]);
                assert(now[i] == before[i]);
            } else if exists|i: int|
                0 <= i < before.len() && as_keys(#[trigger] before[i]) == as_keys(all.last()) {
                let i = choose|i: int|
                    0 <= i < before.len() && as_keys(#[trigger] before[i]) == as_keys(all.last());
                assert(now[i] == before[i]);
            } else {
                assert(now[before.len() as int] == all[j]);
            }
        }
    }
}

/// Of one column, each way to take a value is one of its values.
pub proof fn lemma_one_way(of: Seq<Value>)
    ensures
        product(seq![of]) == of.map_values(|v: Value| seq![v]),
{
    let columns = seq![of];
    assert(columns.drop_last() =~= Seq::<Seq<Value>>::empty());
    let fronts = product(columns.drop_last());
    assert(fronts =~= seq![Seq::<Value>::empty()]);
    let longer = |front: Seq<Value>| of.map_values(|v: Value| front.push(v));
    let lists = fronts.map_values(longer);
    let ways = of.map_values(|v: Value| seq![v]);
    assert(longer(Seq::empty()) =~= ways);
    assert(lists =~= seq![ways]);
    lists.lemma_flatten_one_element();
    assert(product(columns) == lists.flatten());
}

/// The rows that a filter leaves are those that it holds of.
proof fn lemma_left_by<A>(of: Seq<A>, pred: spec_fn(A) -> bool)
    ensures
        forall|i: int|
            0 <= i < of.filter(pred).len() ==> pred(#[trigger] of.filter(pred)[i]) && of.contains(
                of.filter(pred)[i],
            ),
        forall|j: int|
            0 <= j < of.len() && pred(#[trigger] of[j]) ==> of.filter(pred).contains(of[j]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        lemma_left_by(rest, pred);
        let (before, now) = (rest.filter(pred), of.filter(pred));
        assert(now == if pred(of.last()) {
            before.push(of.last())
        } else {
            before
        });
        assert forall|i: int| 0 <= i < now.len() implies pred(#[trigger] now[i]) && of.contains(
            now[i],
        ) by {
            if i < before.len() {
                assert(now[i] == before[i]);
                assert(rest.contains(before[i]));
                let j = choose|j: int| 0 <= j < rest.len() && rest[j] == before[i];
                assert(of[j] == now[i]);
            } else {
                assert(of[of.len() - 1] == now[i]);
            }
        }
        assert forall|j: int| 0 <= j < of.len() && pred(#[trigger] of[j]) implies now.contains(
            of[j],
        ) by {
            if j < rest.len() {
                assert(rest[j] == of[j]);
                assert(before.contains(rest[j]));
                let i = choose|i: int| 0 <= i < before.len() && before[i] == rest[j];
                assert(now[i] == of[j]);
            } else {
                assert(now[before.len() as int] == of[j]);
            }
        }
    }
}

/// The keys of a row by one column whose lists are taken apart are those of the ways to
/// take one of its values, once each, without the one that is missing.
proof fn lemma_each_keys_are(raw: Value)
    ensures
        keys_in(MissingKey::Drop, ListKey::Each, seq![raw]) == different_keys(
            choices(raw, ListKey::Each).map_values(|v: Value| seq![v]),
        ).filter(|k: Seq<Value>| !lacks(k)),
{
    let of = choices(raw, ListKey::Each);
    let columns = seq![raw].map_values(|v: Value| choices(v, ListKey::Each));
    assert(columns =~= seq![of]);
    lemma_one_way(of);
}

/// Each of those keys is one value of the row, which is there.
proof fn lemma_each_keys(raw: Value)
    ensures
        ({
            let found = keys_in(MissingKey::Drop, ListKey::Each, seq![raw]);
            let of = choices(raw, ListKey::Each);
            forall|i: int|
                0 <= i < found.len() ==> (#[trigger] found[i]).len() == 1 && !(
                found[i][0] is Missing) && of.contains(found[i][0])
        }),
{
    let of = choices(raw, ListKey::Each);
    lemma_each_keys_are(raw);
    let ways = of.map_values(|v: Value| seq![v]);
    lemma_each_kept(ways);
    let different = different_keys(ways);
    let stays = |k: Seq<Value>| !lacks(k);
    lemma_left_by(different, stays);
    let found = different.filter(stays);
    assert forall|i: int| 0 <= i < found.len() implies (#[trigger] found[i]).len() == 1 && !(
    found[i][0] is Missing) && of.contains(found[i][0]) by {
        let one_key = found[i];
        assert(stays(one_key) && different.contains(one_key));
        let d = choose|d: int| 0 <= d < different.len() && different[d] == one_key;
        assert(ways.contains(different[d]));
        let n = choose|n: int| 0 <= n < ways.len() && ways[n] == one_key;
        assert(one_key == seq![of[n]]);
        assert(one_key[0] == of[n]);
        assert(!(one_key[0] is Missing));
    }
}

/// Every value of the row that is there has its key among them.
proof fn lemma_each_key_there(raw: Value, n: int) -> (i: int)
    requires
        0 <= n < choices(raw, ListKey::Each).len(),
        !(choices(raw, ListKey::Each)[n] is Missing),
    ensures
        0 <= i < keys_in(MissingKey::Drop, ListKey::Each, seq![raw]).len(),
        as_keys(keys_in(MissingKey::Drop, ListKey::Each, seq![raw])[i]) == as_keys(
            seq![choices(raw, ListKey::Each)[n]],
        ),
{
    let of = choices(raw, ListKey::Each);
    lemma_each_keys_are(raw);
    let ways = of.map_values(|v: Value| seq![v]);
    lemma_each_kept(ways);
    let different = different_keys(ways);
    let stays = |k: Seq<Value>| !lacks(k);
    lemma_left_by(different, stays);
    let found = different.filter(stays);
    assert(ways[n] == seq![of[n]]);
    let d = choose|d: int|
        0 <= d < different.len() && as_keys(#[trigger] different[d]) == as_keys(ways[n]);
    let k = different[d];
    assert(ways.contains(different[d]));
    let m = choose|m: int| 0 <= m < ways.len() && ways[m] == k;
    assert(k == seq![of[m]]);
    lemma_choices_settled(raw, ListKey::Each);
    lemma_same_key_there(k, of[n]);
    assert(stays(different[d]));
    assert(found.contains(different[d]));
    choose|i: int| 0 <= i < found.len() && found[i] == k
}

/// A key that is one as that of a value that is there lacks nothing.
proof fn lemma_same_key_there(k: Seq<Value>, v: Value)
    requires
        k.len() == 1,
        one(k[0]) == k[0],
        as_keys(k) == as_keys(seq![v]),
        one(v) == v,
        !(v is Missing),
    ensures
        !lacks(k),
{
    assert(as_keys(k)[0] == key(k[0]));
    assert(as_keys(seq![v])[0] == key(v));
    lemma_one_is_settled(k[0]);
    lemma_one_is_settled(v);
    assert(key(k[0]) == key(v));
    if k[0] is Missing {
        assert(key(v) == opentide_semantics::value::Key::Missing);
    }
    assert(!(k[0] is Missing));
}

/// The key of one value.
pub proof fn lemma_one_key(a: Value, b: Value)
    ensures
        as_keys(seq![a]) == as_keys(seq![b]) <==> key(a) == key(b),
{
    assert(as_keys(seq![a]) =~= seq![key(a)]);
    assert(as_keys(seq![b]) =~= seq![key(b)]);
    if as_keys(seq![a]) == as_keys(seq![b]) {
        assert(as_keys(seq![a])[0] == as_keys(seq![b])[0]);
    }
}

/// Whether these rows are a row for each value of the field in those rows, each once,
/// and each the value alone.
pub open spec fn is_listing(
    s: Setting,
    k: Known,
    field: Text,
    before: Seq<Row>,
    out: Seq<Row>,
) -> bool {
    let values = values_of(out);
    &&& forall|n: int|
        0 <= n < out.len() ==> (#[trigger] out[n]).row == alone(values[n]) && !(
        values[n] is Missing) && one(values[n]) == values[n] && results::is_value_among(
            s,
            k,
            field,
            before,
            values[n],
        )
    &&& forall|n: int, m: int|
        0 <= n < m < values.len() ==> key(#[trigger] values[n]) != key(#[trigger] values[m])
    &&& forall|v: Value| #[trigger]
        results::is_value_among(s, k, field, before, v) ==> exists|n: int|
            0 <= n < values.len() && key(#[trigger] values[n]) == key(v)
}

/// The step that lists the values.
pub open spec fn listing(k: Known, field: Text) -> spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>| is_listing(s, k, field, before, out)
}

/// What the `group` that lists the values is read as.
proof fn lemma_group_names(
    of: Seq<(Text, formal::Json)>,
    term: formal::Json,
    j: formal::Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        is_node(j, "group"@, of),
        of.len() == 5,
        of[0].0 == "input"@,
        of[1] == (
            "keys"@,
            formal::Json::List(
                seq![formal::Json::List(seq![formal::Json::Str(each_name()), term])],
            ),
        ),
        of[2] == ("missing_key"@, MissingKey::Drop.formal()),
        of[3] == ("list_key"@, ListKey::Each.formal()),
        of[4] == ("aggs"@, formal::Json::List(Seq::empty())),
    ensures
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty }
            && says_plan(of[0].1, *input) && names == seq![each_name()] && keys.terms.len() == 1
            && says_term(term, keys.terms[0]) && keys.missing == Some(
            means::Choice::Set(MissingKey::Drop),
        ) && keys.list == means::Choice::Set(ListKey::Each) && aggs.len() == 0 && max_groups is None
            && past is None && on_empty is None,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("aggs");
    reveal_strlit("max_groups");
    reveal_strlit("past");
    reveal_strlit("on_empty");
    reveal_strlit("group");
    let all = seq![("node"@, formal::Json::Str("group"@))] + of;
    assert("keys"@ != "node"@ && "keys"@ != "aggs"@ && "keys"@ != "past"@) by {
        assert("keys"@[0] != "node"@[0]);
        assert("keys"@[0] != "aggs"@[0]);
        assert("keys"@[0] != "past"@[0]);
    }
    assert("node"@ != "aggs"@ && "node"@ != "past"@ && "aggs"@ != "past"@) by {
        assert("node"@[0] != "aggs"@[0]);
        assert("node"@[0] != "past"@[0]);
        assert("aggs"@[0] != "past"@[0]);
    }
    assert("input"@ != "node"@ && "input"@ != "keys"@ && "input"@ != "aggs"@ && "input"@
        != "past"@);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_absent(all);
    assert(member_of(j, "node"@, all));
    assert(member_of(j, "input"@, all));
    assert(member_of(j, "keys"@, all));
    assert(member_of(j, "missing_key"@, all));
    assert(member_of(j, "list_key"@, all));
    assert(member_of(j, "aggs"@, all));
    assert(member_of(j, "max_groups"@, all));
    assert(member_of(j, "past"@, all));
    assert(member_of(j, "on_empty"@, all));
    lemma_group_says(j, p);
    if let means::Plan::Group { names, keys, .. } = p {
        let pairs = names.zip_with(keys.terms);
        assert(pairs.len() == names.len());
        lemma_set::<MissingKey>(MissingKey::Drop, keys.missing->0);
        lemma_set::<ListKey>(ListKey::Each, keys.list);
        assert(of[1].1->List_0[0] == formal::Json::List(
            seq![formal::Json::Str(each_name()), term],
        ));
        assert(pairs.len() == 1);
        assert(pairs[0] == (names[0], keys.terms[0]));
        assert(names =~= seq![each_name()]);
    }
}

/// Whether a value has under a name what a node with these members has there.
pub open spec fn member_of(j: formal::Json, name: Text, all: Seq<(Text, formal::Json)>) -> bool {
    opentide_semantics::canonical::get(j, name) == opentide_semantics::canonical::member(all, name)
}

/// A group by the field, which takes lists apart and drops what is missing, gives a
/// row for each value of the field.
pub proof fn lemma_listed(
    input: formal::Json,
    node: formal::Json,
    term: formal::Json,
    how: How,
    by: Seq<Named>,
    may: May,
    k: Known,
    field: Text,
    of: Named,
)
    requires
        how.each is None,
        given(input, how, by, may),
        is_node(
            node,
            "group"@,
            seq![
                ("input"@, input),
                (
                    "keys"@,
                    formal::Json::List(
                        seq![formal::Json::List(seq![formal::Json::Str(each_name()), term])],
                    ),
                ),
                ("missing_key"@, MissingKey::Drop.formal()),
                ("list_key"@, ListKey::Each.formal()),
                ("aggs"@, formal::Json::List(Seq::empty())),
            ],
        ),
        reads_column(term, of),
        forall|s: Setting, row: Record| field_of(#[trigger] asked(s, k, row), field) == of,
    ensures
        given(node, how, Seq::empty(), then(may, listing(k, field))),
{
    let after = then(may, listing(k, field));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        Seq::empty(),
        after,
    ) by {
        let members = seq![
            ("input"@, input),
            (
                "keys"@,
                formal::Json::List(
                    seq![formal::Json::List(seq![formal::Json::Str(each_name()), term])],
                ),
            ),
            ("missing_key"@, MissingKey::Drop.formal()),
            ("list_key"@, ListKey::Each.formal()),
            ("aggs"@, formal::Json::List(Seq::empty())),
        ];
        lemma_group_names(members, term, node, p);
        let q = *p->Group_input;
        let (names, keys) = (p->Group_names, p->Group_keys);
        assert(is_read(how, w, at.part(0)));
        assert(gives_so(q, how, w, at.part(0), by, may));
        let rows = table(w, q, at.part(0))->Ok_0;
        let s = setting(how, w, at);
        assert(setting(how, w, at.part(0)) == s);
        let before = rows_of(w.env, by, rows);
        assert(may(s, before));
        let values = |row: Record| seq![read_raw(w.env, of, row)];
        assert forall|here: Scope, i: int|
            within(here, at) && 0 <= i < keys.terms.len() implies #[trigger] gives(
            w,
            keys.terms[i],
            here,
            values(here.row)[i],
        ) by {
            assert(says_term(term, keys.terms[0]));
            assert(values(here.row)[i] == read_raw(w.env, of, here.row));
        }
        lemma_group_tells(w, p, at, values, Seq::empty());
        let out = table(w, p, at)->Ok_0;
        let by_keys = keys_by(w.env, keys, values);
        let groups = choose|groups: Seq<Group>|
            #![trigger groups.len()]
            {
                &&& out.len() == groups.len()
                &&& is_grouped(rows, by_keys, groups)
                &&& forall|g: int|
                    0 <= g < groups.len() ==> crate::told::groups::is_row_of(
                        w.env,
                        rows,
                        names,
                        p->Group_aggs,
                        Seq::empty(),
                        groups[g],
                        #[trigger] out[g],
                    )
            };
        let listed = rows_of(w.env, Seq::empty(), out);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] by_keys(rows[i].row)
            == keys_in(
            MissingKey::Drop,
            ListKey::Each,
            seq![read_raw(w.env, of, rows[i].row)],
        ) by {}
        assert forall|g: int| 0 <= g < groups.len() implies (#[trigger] out[g]).row == alone(
            with_ints(groups[g].values[0]),
        ) by {
            lemma_group_has_one(w.env, of, rows, by_keys, groups, g);
            assert(crate::told::groups::is_row_of(
                w.env,
                rows,
                names,
                p->Group_aggs,
                Seq::empty(),
                groups[g],
                out[g],
            ));
            lemma_row_of_value(w.env, rows, names, p->Group_aggs, groups[g], out[g]);
        }
        lemma_listing_of_groups(s, k, field, of, rows, before, by_keys, groups, out);
        let listed = rows_of(w.env, Seq::empty(), out);
        assert((listing(k, field))(s, before, listed));
        assert(after(s, listed));
    }
}

/// The row of a group by one value, with nothing said of its rows, is the value alone.
proof fn lemma_row_of_value(
    e: Env,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    group: Group,
    made: Tuple,
)
    requires
        crate::told::groups::is_row_of(e, rows, names, aggs, Seq::empty(), group, made),
        names == seq![each_name()],
        aggs.len() == 0,
        group.values.len() == 1,
    ensures
        made.row == alone(with_ints(group.values[0])),
{
    let v = with_ints(group.values[0]);
    let set = Seq::new(names.len(), |c: int| (names[c], with_ints(group.values[c])));
    assert(set =~= alone(v));
    reveal_with_fuel(over, 2);
    assert(alone(v).drop_last() =~= Seq::empty());
    assert(over(Seq::empty(), alone(v)) == with(Seq::empty(), each_name(), v));
    assert(with(Seq::empty(), each_name(), v) =~= alone(v));
}

/// A group of the values of rows has one value, which a row of it has, and it is there.
proof fn lemma_group_has_one(
    e: Env,
    of: Named,
    rows: Table,
    by_keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    g: int,
)
    requires
        is_grouped(rows, by_keys, groups),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] by_keys(rows[i].row) == keys_in(
                MissingKey::Drop,
                ListKey::Each,
                seq![read_raw(e, of, rows[i].row)],
            ),
        0 <= g < groups.len(),
    ensures
        groups[g].values.len() == 1,
        !(groups[g].values[0] is Missing),
        one(groups[g].values[0]) == groups[g].values[0],
        exists|i: int|
            0 <= i < rows.len() && choices(
                #[trigger] read_raw(e, of, rows[i].row),
                ListKey::Each,
            ).contains(groups[g].values[0]),
{
    let group = groups[g];
    assert(group.rows.len() > 0);
    let i = group.rows[0];
    assert(group.rows.contains(i));
    assert(0 <= i < rows.len());
    let raw = read_raw(e, of, rows[i].row);
    let found = by_keys(rows[i].row);
    assert(found.contains(group.values));
    let j = choose|j: int| 0 <= j < found.len() && found[j] == group.values;
    lemma_each_keys(raw);
    assert(found[j].len() == 1);
    let v = group.values[0];
    assert(choices(raw, ListKey::Each).contains(v));
    lemma_choices_settled(raw, ListKey::Each);
    let n = choose|n: int|
        0 <= n < choices(raw, ListKey::Each).len() && choices(raw, ListKey::Each)[n] == v;
    assert(one(choices(raw, ListKey::Each)[n]) == v);
}

/// The groups of the values of rows, each as its value alone, list the values.
proof fn lemma_listing_of_groups(
    s: Setting,
    k: Known,
    field: Text,
    of: Named,
    rows: Table,
    before: Seq<Row>,
    by_keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<Group>,
    out: Table,
)
    requires
        before.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] before[i]).row == rows[i].row,
        forall|s: Setting, row: Record| field_of(#[trigger] asked(s, k, row), field) == of,
        is_grouped(rows, by_keys, groups),
        forall|i: int|
            0 <= i < rows.len() ==> #[trigger] by_keys(rows[i].row) == keys_in(
                MissingKey::Drop,
                ListKey::Each,
                seq![read_raw(s.env, of, rows[i].row)],
            ),
        out.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> (#[trigger] out[g]).row == alone(
                with_ints(groups[g].values[0]),
            ),
    ensures
        is_listing(s, k, field, before, rows_of(s.env, Seq::empty(), out)),
        all_in_order(out),
{
    let listed = rows_of(s.env, Seq::empty(), out);
    let found = values_of(listed);
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] groups[g]).values =~= seq![groups[g].values[0]]
        &&& found[g] == with_ints(groups[g].values[0])
        &&& key(found[g]) == key(groups[g].values[0])
        &&& one(found[g]) == found[g]
        &&& !(found[g] is Missing)
        &&& listed[g].row == alone(found[g])
        &&& in_order(out[g].row)
    } by {
        lemma_group_has_one(s.env, of, rows, by_keys, groups, g);
        assert(listed[g].row == out[g].row);
        lemma_ints_are_the_same_key(groups[g].values[0]);
        lemma_alone(with_ints(groups[g].values[0]));
    }
    assert forall|n: int| 0 <= n < listed.len() implies (#[trigger] listed[n]).row == alone(
        found[n],
    ) && !(found[n] is Missing) && one(found[n]) == found[n] && results::is_value_among(
        s,
        k,
        field,
        before,
        found[n],
    ) by {
        lemma_group_has_one(s.env, of, rows, by_keys, groups, n);
        assert(found[n] == with_ints(groups[n].values[0]));
        let v = found[n];
        let i = choose|i: int|
            0 <= i < rows.len() && choices(
                #[trigger] read_raw(s.env, of, rows[i].row),
                ListKey::Each,
            ).contains(groups[n].values[0]);
        let q_asked = asked(s, k, before[i].row);
        assert(before[i].row == rows[i].row);
        let choose_from = choices(read_raw(s.env, of, rows[i].row), ListKey::Each);
        let m = choose|m: int|
            0 <= m < choose_from.len() && choose_from[m] == groups[n].values[0];
        assert(key(choose_from[m]) == key(v));
        lemma_is_value(q_asked, of, v);
        assert(results::is_value_of(q_asked, field_of(q_asked, field), v));
    }
    assert forall|g: int, h: int| 0 <= g < h < found.len() implies key(#[trigger] found[g]) != key(
        #[trigger] found[h],
    ) by {
        let (a, b) = (groups[g].values[0], groups[h].values[0]);
        assert(groups[g].values =~= seq![a]);
        assert(groups[h].values =~= seq![b]);
        assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        lemma_one_key(a, b);
    }
    assert forall|v: Value| #[trigger]
        results::is_value_among(s, k, field, before, v) implies exists|n: int|
        0 <= n < found.len() && key(#[trigger] found[n]) == key(v) by {
        let i = choose|i: int|
            0 <= i < before.len() && {
                let q_asked = asked(s, k, (#[trigger] before[i]).row);
                results::is_value_of(q_asked, field_of(q_asked, field), v)
            };
        let q_asked = asked(s, k, before[i].row);
        assert(before[i].row == rows[i].row);
        lemma_is_value(q_asked, of, v);
        let raw = read_raw(s.env, of, rows[i].row);
        let choose_from = choices(raw, ListKey::Each);
        let n = choose|n: int| 0 <= n < choose_from.len() && key(#[trigger] choose_from[n]) == key(v);
        lemma_one_is_settled(v);
        assert(!(choose_from[n] is Missing));
        let keys_of_row = by_keys(rows[i].row);
        let j = lemma_each_key_there(raw, n);
        assert(in_a_group(groups, keys_of_row[j]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(
                keys_of_row[j],
            );
        let a = groups[g].values[0];
        assert(groups[g].values =~= seq![a]);
        lemma_one_key(a, choose_from[n]);
        assert(key(found[g]) == key(v));
    }
    assert(listed.len() == found.len());
    assert forall|i: int| 0 <= i < out.len() implies in_order((#[trigger] out[i]).row) by {
        assert(groups[i].values =~= seq![groups[i].values[0]]);
    }
}

} // verus!
