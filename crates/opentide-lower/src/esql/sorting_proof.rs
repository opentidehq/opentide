//! `SORT`: what the terms that `Lower::sort` writes give of each row, and that the rows
//! compare by them as the query's keys say.
//!
//! [`marks`] is what the columns of the keys hold on a row, [`lemma_marks_order`] that two
//! rows compare by them as `stages::rows_order` says. That the `map` which writes them gives
//! `stages::sort_command` is in `esql/sorts_proof.rs`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Does, Key as SortKey, Step};
use opentide_semantics::env::{Env, Scope, Table};
use opentide_semantics::function::extreme;
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::records::lemma_texts;
use opentide_semantics::value::{
    Key, Order, Record, Text, Value, column, key, keys, listed, one, over, texts, value_at, with,
};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::columns_proof::{
    apart, flat, flat_row, is_remade, lemma_flat_reads, lemma_over_flat, lemma_sort_own,
    lemma_stored_kinds, named_turns, no_other, remade_tuple, remakes, tidy, tidy_row,
};
use super::compared_proof::plain_address;
use super::evaluated_proof::{lemma_gives_more, lemma_map_names, lemma_stays, plain};
use super::expr::Lower;
use super::fits::{
    cols_of, covered, fits, fits_64, gives_expr, keeps, mapping_of, proved, said_single,
    singles_hold, steady, typed, written_only,
};
use super::keyed_proof::{
    asked_way, engine_key, engine_orders, key_of, key_ready, lemma_own_key, low_of, own_key,
};
use super::meaning::{self, Columns, mapping_id, stored, type_of, value};
use super::sorted_proof::{Turns, sort_column, turn_values, turned, unsorted, ways};
use super::staged::{How, gives, is_read, then};
use super::stages::{
    Flow, Told, as_sorted, asked, compared_values, order_of, rows_order, sort_value,
};
use super::turned_proof::{
    lemma_gives_sorted, pair_keyed, row_keyed, rows_good, sort_step, turns_as, way_of,
};
use super::unsorted_proof::events_alike;
use super::value::{Ty, Val, doubled};
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, pair, says_plan, says_term};
use crate::told::rows::{lemma_map_on, set_on, stands, within};
use crate::told::{there, worth};

verus! {

// What is asked of the keys and the rows ------------------------------------------------
/// Whether a value is an address, a list of them, or none.
pub(super) open spec fn all_addresses(v: Value) -> bool {
    v is Missing || forall|i: int|
        0 <= i < listed(v).len() ==> (#[trigger] listed(v)[i]) is Ip && plain_address(listed(v)[i])
}

/// The value of a list of addresses that the query orders it by.
pub(super) open spec fn address_key(v: Value, greatest: bool) -> Value {
    extreme(listed(v).map_values(|x: Value| as_sorted(x)), greatest)
}

/// What the engine's answers for addresses have to be: they compare as the addresses do,
/// an IPv4 one as the IPv6 one it maps to. A module has no order of addresses that may be
/// lists.
pub(super) open spec fn orders_addresses(e: Env, greatest: bool) -> bool {
    forall|a: Value, b: Value|
        #![trigger engine_key(e, a, greatest), engine_key(e, b, greatest)]
        all_addresses(a) && all_addresses(b) ==> {
            &&& engine_key(e, a, greatest) is Missing <==> !there(a)
            &&& !(engine_key(e, a, greatest) is List) && !(engine_key(e, a, greatest) is Map)
            &&& there(a) && there(b) ==> keys(
                key(engine_key(e, a, greatest)),
                key(engine_key(e, b, greatest)),
            ) == keys(key(address_key(a, greatest)), key(address_key(b, greatest)))
        }
}

/// What a key has to be: an expression that is proved, no `*` nor a map; and where the
/// lowering does not know that an address is no list (`flag`), it asks the engine for its
/// place, whose answers have to order addresses.
pub(super) open spec fn key_static(t: Told, cols: Columns, k: SortKey, flag: bool) -> bool {
    &&& !written_only(k.by)
    &&& typed(cols, k.by)
    &&& proved(k.by)
    &&& type_of(cols, k.by) is Ip && !flag ==> orders_addresses(t.env, k.is_descending)
}

/// The same of each.
pub(super) open spec fn keys_static(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
) -> bool {
    forall|i: int| 0 <= i < of.len() ==> key_static(t, cols, #[trigger] of[i], flags[i])
}

/// What the value of a key has to be: a value as Elasticsearch has one (no list of one,
/// nor of lists or nulls), of its type as far as addresses go, and an answer of the
/// engine, where it is asked, that is one value where there is one.
pub(super) open spec fn key_value_ok(e: Env, ty: Ty, id: Text, v: Value, greatest: bool) -> bool {
    &&& one(v) == v
    &&& !(v is Map)
    &&& fits_64(listed(v).len() as int)
    &&& v is List ==> forall|i: int|
        0 <= i < listed(v).len() ==> !((#[trigger] listed(v)[i]) is List) && !(listed(v)[i] is Map)
            && !(listed(v)[i] is Missing)
    &&& if ty is Ip {
        all_addresses(v)
    } else if engine_orders(e, ty, id) {
        &&& engine_key(e, v, greatest) is Missing <==> !there(v)
        &&& !(engine_key(e, v, greatest) is List) && !(engine_key(e, v, greatest) is Map)
        &&& !(engine_key(e, v, greatest) is Ip)
    } else {
        forall|i: int| 0 <= i < listed(v).len() ==> !((#[trigger] listed(v)[i]) is Ip)
    }
}

/// The value of a key on a row.
pub(super) open spec fn key_value(t: Told, cols: Columns, k: SortKey, row: Record) -> Value {
    value(asked(t, cols, row), k.by)
}

/// What the lowering and the meaning agree on in a key, on a row, and that the key reads
/// nothing of the columns of an earlier `SORT`.
pub(super) open spec fn key_row_ok(t: Told, cols: Columns, k: SortKey, row: Record) -> bool {
    let q = asked(t, cols, row);
    &&& covered(q, false, k.by)
    &&& steady(q, plain(), k.by)
    &&& key_value(t, cols, k, unsorted(row)) == key_value(t, cols, k, row)
    &&& key_value_ok(
        t.env,
        type_of(cols, k.by),
        mapping_id(q, k.by),
        key_value(t, cols, k, row),
        k.is_descending,
    )
}

/// The same of each key.
pub(super) open spec fn keys_row_ok(t: Told, cols: Columns, of: Seq<SortKey>, row: Record) -> bool {
    forall|i: int| 0 <= i < of.len() ==> key_row_ok(t, cols, #[trigger] of[i], row)
}

/// A row that a `SORT` is proved for.
pub(super) open spec fn sort_good(t: Told, cols: Columns, of: Seq<SortKey>) -> spec_fn(
    Record,
) -> bool {
    |row: Record|
        tidy_row(cols, row) && singles_hold(asked(t, cols, row)) && keys_row_ok(t, cols, of, row)
}

/// What is asked of a key on a row: [`key_row_ok`] but for what the columns of an earlier
/// `SORT` could change, of which [`events_alike`] is left: what the text of a `KQL` or a
/// `QSTR` meets, the column of a `FIELD_EXTRACT`, and the whole of a key with a test of a
/// casing of a column.
pub(super) open spec fn key_row_given(t: Told, cols: Columns, k: SortKey, row: Record) -> bool {
    let q = asked(t, cols, row);
    &&& covered(q, false, k.by)
    &&& steady(q, plain(), k.by)
    &&& events_alike(q, asked(t, cols, unsorted(row)), k.by)
    &&& key_value_ok(
        t.env,
        type_of(cols, k.by),
        mapping_id(q, k.by),
        key_value(t, cols, k, row),
        k.is_descending,
    )
}

/// The same of each key.
pub(super) open spec fn keys_row_given(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    row: Record,
) -> bool {
    forall|i: int| 0 <= i < of.len() ==> key_row_given(t, cols, #[trigger] of[i], row)
}

/// The keys read nothing of the columns of an earlier `SORT`.
pub(super) proof fn lemma_keys_given(t: Told, cols: Columns, of: Seq<SortKey>, row: Record)
    requires
        apart(cols),
        tidy_row(cols, row),
        forall|i: int| 0 <= i < of.len() ==> proved((#[trigger] of[i]).by),
        keys_row_given(t, cols, of, row),
    ensures
        keys_row_ok(t, cols, of, row),
{
    hide(covered);
    hide(steady);
    hide(value);
    hide(proved);
    hide(key_value_ok);
    assert forall|i: int| 0 <= i < of.len() implies key_row_ok(t, cols, #[trigger] of[i], row) by {
        assert(key_row_given(t, cols, of[i], row));
        super::unsorted_proof::lemma_same_value(t, cols, of[i].by, row);
    }
}

/// Whether the keys agree on the rows that a plan, written as `j`, gives wherever it is
/// read.
#[verifier::opaque]
pub(super) open spec fn covers_sort(j: Json, h: How, cols: Columns, of: Seq<SortKey>) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> keys_row_given(h.t, cols, of, (#[trigger] rows[i]).row))
}

// What the columns hold -----------------------------------------------------------------
/// Whether a key takes two columns: an address that the lowering knows is no list.
pub(super) open spec fn takes_two(cols: Columns, k: SortKey, flag: bool) -> bool {
    type_of(cols, k.by) is Ip && flag
}

/// What the columns of one key hold on a row.
pub(super) open spec fn key_marks(
    t: Told,
    cols: Columns,
    k: SortKey,
    flag: bool,
    row: Record,
) -> Seq<Value> {
    let v = key_value(t, cols, k, row);
    let id = mapping_id(asked(t, cols, row), k.by);
    let last = key_of(t.env, type_of(cols, k.by), id, flag, v, k.is_descending);
    if takes_two(cols, k, flag) {
        seq![low_of(v), last]
    } else {
        seq![last]
    }
}

/// What the columns of the keys hold on a row.
pub(super) open spec fn marks(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    row: Record,
) -> Seq<Value>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        marks(t, cols, of.drop_last(), flags.drop_last(), row) + key_marks(
            t,
            cols,
            of.last(),
            flags.last(),
            row,
        )
    }
}

/// The ways of the columns of one key.
pub(super) open spec fn key_ways(cols: Columns, k: SortKey, flag: bool) -> Seq<(Dir, Place)> {
    if takes_two(cols, k, flag) {
        seq![way_of(k), way_of(k)]
    } else {
        seq![way_of(k)]
    }
}

/// The ways of the columns.
pub(super) open spec fn all_ways(cols: Columns, of: Seq<SortKey>, flags: Seq<bool>) -> Seq<
    (Dir, Place),
>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        all_ways(cols, of.drop_last(), flags.drop_last()) + key_ways(cols, of.last(), flags.last())
    }
}

// How they compare ----------------------------------------------------------------------
/// The order by the first columns reads no other.
proof fn lemma_stands_first(
    by: Seq<(Dir, Place)>,
    more: Seq<(Dir, Place)>,
    a: Seq<Key>,
    b: Seq<Key>,
    c: Seq<Key>,
    d: Seq<Key>,
    n: nat,
)
    requires
        n <= by.len(),
        a.len() == by.len(),
        b.len() == by.len(),
    ensures
        stands(by + more, a + c, b + d, n) == stands(by, a, b, n),
    decreases n,
{
    if n > 0 {
        lemma_stands_first(by, more, a, b, c, d, (n - 1) as nat);
    }
}

/// How two values of one column compare.
pub(super) open spec fn one_stands(way: (Dir, Place), a: Key, b: Key) -> Order {
    match (a is Missing, b is Missing) {
        (true, true) => Order::Tied,
        (true, false) => if way.1 is First {
            Order::Before
        } else {
            Order::After
        },
        (false, true) => if way.1 is First {
            Order::After
        } else {
            Order::Before
        },
        (false, false) => if way.0 is Desc {
            opentide_semantics::value::turned(keys(a, b))
        } else {
            keys(a, b)
        },
    }
}

/// How two rows compare by the columns of one key.
pub(super) open spec fn key_stands(
    cols: Columns,
    k: SortKey,
    flag: bool,
    a: Seq<Value>,
    b: Seq<Value>,
) -> Order {
    if takes_two(cols, k, flag) {
        opentide_semantics::value::then(
            one_stands(way_of(k), key(a[0]), key(b[0])),
            one_stands(way_of(k), key(a[1]), key(b[1])),
        )
    } else {
        one_stands(way_of(k), key(a[0]), key(b[0]))
    }
}

/// One more key is asked where those before it tie.
proof fn lemma_stands_more(
    cols: Columns,
    k: SortKey,
    flag: bool,
    by: Seq<(Dir, Place)>,
    a: Seq<Value>,
    b: Seq<Value>,
    c: Seq<Value>,
    d: Seq<Value>,
)
    requires
        a.len() == by.len(),
        b.len() == by.len(),
        c.len() == key_ways(cols, k, flag).len(),
        d.len() == c.len(),
    ensures
        stands(
            by + key_ways(cols, k, flag),
            as_keys(a + c),
            as_keys(b + d),
            (by.len() + c.len()) as nat,
        ) == opentide_semantics::value::then(
            stands(by, as_keys(a), as_keys(b), by.len()),
            key_stands(cols, k, flag, c, d),
        ),
{
    let more = key_ways(cols, k, flag);
    let all = by + more;
    let (x, y) = (as_keys(a + c), as_keys(b + d));
    assert(x =~= as_keys(a) + as_keys(c));
    assert(y =~= as_keys(b) + as_keys(d));
    let n = by.len();
    lemma_stands_first(by, more, as_keys(a), as_keys(b), as_keys(c), as_keys(d), n);
    assert(all[n as int] == more[0]);
    assert(x[n as int] == key(c[0]) && y[n as int] == key(d[0]));
    assert(stands(all, x, y, n + 1) == opentide_semantics::value::then(
        stands(all, x, y, n),
        one_stands(way_of(k), key(c[0]), key(d[0])),
    ));
    if takes_two(cols, k, flag) {
        assert(all[n + 1int] == more[1]);
        assert(x[n + 1int] == key(c[1]) && y[n + 1int] == key(d[1]));
        assert(stands(all, x, y, n + 2) == opentide_semantics::value::then(
            stands(all, x, y, n + 1),
            one_stands(way_of(k), key(c[1]), key(d[1])),
        ));
    }
}

/// What a value that no address is in is ordered by.
proof fn lemma_no_address(v: Value, greatest: bool)
    requires
        one(v) == v,
        forall|i: int| 0 <= i < listed(v).len() ==> !((#[trigger] listed(v)[i]) is Ip),
    ensures
        listed(v).map_values(|x: Value| as_sorted(x)) == listed(v),
{
    assert(listed(v).map_values(|x: Value| as_sorted(x)) =~= listed(v));
}

/// What the query orders a key by is nothing where there is no value.
proof fn lemma_found_there(v: Value, greatest: bool)
    requires
        v is List ==> forall|i: int|
            0 <= i < listed(v).len() ==> !((#[trigger] listed(v)[i]) is Missing),
    ensures
        address_key(v, greatest) is Missing <==> !there(v),
{
    let of = listed(v).map_values(|x: Value| as_sorted(x));
    if there(v) {
        assert(of.len() > 0) by {
            if let Value::List(items) = v {
                assert(items.len() == 0 ==> items =~= Seq::empty());
            }
        }
        lemma_extreme_in(of, greatest);
        let m = choose|m: int| 0 <= m < of.len() && of[m] == extreme(of, greatest);
        assert(!(listed(v)[m] is Missing));
    } else if v is Missing {
        assert(of.len() == 1 && of[0] is Missing);
    }
}

proof fn lemma_extreme_in(items: Seq<Value>, greatest: bool)
    requires
        items.len() > 0,
    ensures
        items.contains(extreme(items, greatest)),
    decreases items.len(),
{
    if items.len() == 1 {
        assert(items[0] == extreme(items, greatest));
    } else {
        lemma_extreme_in(items.drop_last(), greatest);
        let best = extreme(items.drop_last(), greatest);
        let m = choose|m: int| 0 <= m < items.len() - 1 && items.drop_last()[m] == best;
        assert(items[m] == best);
        assert(items[items.len() - 1] == items.last());
    }
}

/// Two addresses compare by whether they come before every IPv4 one, and then as a module
/// orders them, as the IPv6 ones they map to do.
proof fn lemma_two_columns(k: SortKey, a: Value, b: Value)
    requires
        a is Ip || a is Missing,
        b is Ip || b is Missing,
        plain_address(a),
        plain_address(b),
    ensures
        opentide_semantics::value::then(
            one_stands(way_of(k), key(low_of(a)), key(low_of(b))),
            one_stands(way_of(k), key(a), key(b)),
        ) == order_of(as_sorted(a), as_sorted(b), k.is_descending, k.nulls_first),
{
    let unit = opentide_semantics::value::two_to(1074) as int;
    super::keyed_proof::lemma_unit();
    assert(0 * unit == 0 && 1 * unit == unit) by (nonlinear_arith);
}

/// What the columns of one key hold of its value.
pub(super) open spec fn value_marks(
    e: Env,
    ty: Ty,
    id: Text,
    flag: bool,
    v: Value,
    greatest: bool,
) -> Seq<Value> {
    if ty is Ip && flag {
        seq![low_of(v), key_of(e, ty, id, flag, v, greatest)]
    } else {
        seq![key_of(e, ty, id, flag, v, greatest)]
    }
}

/// What the query orders a value by.
pub(super) open spec fn value_found(e: Env, ty: Ty, id: Text, v: Value, greatest: bool) -> Value {
    let found = address_key(v, greatest);
    if !(ty is Ip) && engine_orders(e, ty, id) && !(found is Missing) {
        engine_key(e, v, greatest)
    } else {
        found
    }
}

/// Values of a type that a module orders compare as their columns do.
#[verifier::spinoff_prover]
proof fn lemma_own_order(e: Env, ty: Ty, id: Text, flag: bool, k: SortKey, u: Value, v: Value)
    requires
        !(ty is Ip),
        !engine_orders(e, ty, id),
        key_value_ok(e, ty, id, u, k.is_descending),
        key_value_ok(e, ty, id, v, k.is_descending),
    ensures
        one_stands(
            way_of(k),
            key(key_of(e, ty, id, flag, u, k.is_descending)),
            key(key_of(e, ty, id, flag, v, k.is_descending)),
        ) == order_of(
            value_found(e, ty, id, u, k.is_descending),
            value_found(e, ty, id, v, k.is_descending),
            k.is_descending,
            k.nulls_first,
        ),
{
    hide(own_key);
    hide(address_key);
    let g = k.is_descending;
    lemma_found_there(u, g);
    lemma_found_there(v, g);
    lemma_no_address(u, g);
    lemma_no_address(v, g);
    lemma_plain_key(u, g);
    lemma_plain_key(v, g);
}

/// Values of a type that only the engine orders compare as their columns do.
#[verifier::spinoff_prover]
proof fn lemma_engine_order(e: Env, ty: Ty, id: Text, flag: bool, k: SortKey, u: Value, v: Value)
    requires
        !(ty is Ip),
        engine_orders(e, ty, id),
        key_value_ok(e, ty, id, u, k.is_descending),
        key_value_ok(e, ty, id, v, k.is_descending),
    ensures
        one_stands(
            way_of(k),
            key(key_of(e, ty, id, flag, u, k.is_descending)),
            key(key_of(e, ty, id, flag, v, k.is_descending)),
        ) == order_of(
            value_found(e, ty, id, u, k.is_descending),
            value_found(e, ty, id, v, k.is_descending),
            k.is_descending,
            k.nulls_first,
        ),
{
    hide(own_key);
    hide(address_key);
    hide(engine_key);
    lemma_found_there(u, k.is_descending);
    lemma_found_there(v, k.is_descending);
}

/// Addresses that may be lists compare as the engine's answers do.
#[verifier::spinoff_prover]
proof fn lemma_lists_order(e: Env, ty: Ty, id: Text, k: SortKey, u: Value, v: Value)
    requires
        ty is Ip,
        orders_addresses(e, k.is_descending),
        key_value_ok(e, ty, id, u, k.is_descending),
        key_value_ok(e, ty, id, v, k.is_descending),
    ensures
        one_stands(
            way_of(k),
            key(key_of(e, ty, id, false, u, k.is_descending)),
            key(key_of(e, ty, id, false, v, k.is_descending)),
        ) == order_of(
            value_found(e, ty, id, u, k.is_descending),
            value_found(e, ty, id, v, k.is_descending),
            k.is_descending,
            k.nulls_first,
        ),
{
    hide(own_key);
    hide(address_key);
    hide(engine_key);
    let g = k.is_descending;
    lemma_found_there(u, g);
    lemma_found_there(v, g);
    let (x, y) = (engine_key(e, u, g), engine_key(e, v, g));
    assert(engine_key(e, u, g) == x && engine_key(e, v, g) == y);
    lemma_sorted_twice(u, g);
    lemma_sorted_twice(v, g);
}

/// The columns of one key compare as the key does.
#[verifier::spinoff_prover]
proof fn lemma_key_order(t: Told, cols: Columns, k: SortKey, flag: bool, a: Record, b: Record)
    requires
        key_static(t, cols, k, flag),
        key_row_ok(t, cols, k, a),
        key_row_ok(t, cols, k, b),
        flag ==> !(key_value(t, cols, k, a) is List) && !(key_value(t, cols, k, b) is List),
    ensures
        key_stands(cols, k, flag, key_marks(t, cols, k, flag, a), key_marks(t, cols, k, flag, b))
            == order_of(
            sort_value(t, cols, unsorted(a), k.by, k.is_descending),
            sort_value(t, cols, unsorted(b), k.by, k.is_descending),
            k.is_descending,
            k.nulls_first,
        ),
{
    hide(sort_value);
    hide(value);
    hide(covered);
    hide(steady);
    hide(order_of);
    hide(address_key);
    hide(engine_key);
    hide(own_key);
    hide(one_stands);
    hide(proved);
    hide(typed);
    hide(type_of);
    hide(orders_addresses);
    let (u, v) = (key_value(t, cols, k, a), key_value(t, cols, k, b));
    let g = k.is_descending;
    let ty = type_of(cols, k.by);
    let id = mapping_id(asked(t, cols, a), k.by);
    assert(id == mapping_id(asked(t, cols, b), k.by));
    lemma_sort_value(t, cols, k, a);
    lemma_sort_value(t, cols, k, b);
    if ty is Ip {
        if flag {
            assert(listed(u) =~= seq![u] && listed(v) =~= seq![v]);
            assert(listed(u)[0] == u && listed(v)[0] == v);
            assert(u is Ip || u is Missing);
            assert(v is Ip || v is Missing);
            lemma_one_address(u, g);
            lemma_one_address(v, g);
            lemma_two_columns(k, u, v);
        } else {
            lemma_lists_order(t.env, ty, id, k, u, v);
        }
    } else if engine_orders(t.env, ty, id) {
        lemma_engine_order(t.env, ty, id, flag, k, u, v);
    } else {
        lemma_own_order(t.env, ty, id, flag, k, u, v);
    }
}

/// One address is ordered by itself.
proof fn lemma_one_address(v: Value, greatest: bool)
    requires
        v is Ip || v is Missing,
    ensures
        address_key(v, greatest) == as_sorted(v),
{
    assert(listed(v).map_values(|x: Value| as_sorted(x)) =~= seq![as_sorted(v)]);
}

/// An address as it is ordered is ordered as it is.
proof fn lemma_sorted_twice(v: Value, greatest: bool)
    ensures
        as_sorted(address_key(v, greatest)) == address_key(v, greatest),
{
    let of = listed(v).map_values(|x: Value| as_sorted(x));
    if of.len() > 0 {
        lemma_extreme_in(of, greatest);
        let m = choose|m: int| 0 <= m < of.len() && of[m] == extreme(of, greatest);
        assert(of[m] == as_sorted(listed(v)[m]));
    }
}

/// What a module orders a value by, where no address is in it, has the place of what the
/// query does.
proof fn lemma_plain_key(v: Value, greatest: bool)
    requires
        listed(v).map_values(|x: Value| as_sorted(x)) == listed(v),
        v is List ==> forall|i: int|
            0 <= i < listed(v).len() ==> !((#[trigger] listed(v)[i]) is Missing) && !(listed(
                v,
            )[i] is List),
        forall|i: int| 0 <= i < listed(v).len() ==> !((#[trigger] listed(v)[i]) is Ip),
    ensures
        key(own_key(v, greatest)) == key(as_sorted(address_key(v, greatest))),
        own_key(v, greatest) is Missing <==> !there(v),
        !(own_key(v, greatest) is List),
        !(address_key(v, greatest) is List),
{
    if there(v) {
        lemma_own_key(v, greatest);
        let m = choose|m: int| 0 <= m < listed(v).len() && listed(v)[m] == own_key(v, greatest);
        assert(listed(v)[m] == own_key(v, greatest));
        lemma_extreme_in(listed(v), greatest);
        let n = choose|n: int|
            0 <= n < listed(v).len() && listed(v)[n] == extreme(listed(v), greatest);
        assert(listed(v)[n] == extreme(listed(v), greatest));
    } else if v is Missing {
        assert(listed(v)[0] is Missing);
    }
}

/// What the query orders a row by, of the row with the columns of an earlier `SORT` too.
proof fn lemma_sort_value(t: Told, cols: Columns, k: SortKey, row: Record)
    requires
        key_row_ok(t, cols, k, row),
    ensures
        ({
            let v = key_value(t, cols, k, row);
            let ty = type_of(cols, k.by);
            let id = mapping_id(asked(t, cols, row), k.by);
            sort_value(t, cols, unsorted(row), k.by, k.is_descending) == value_found(
                t.env,
                ty,
                id,
                v,
                k.is_descending,
            )
        }),
{
    hide(value);
    hide(covered);
    hide(steady);
    hide(extreme);
    let v = key_value(t, cols, k, row);
    assert(mapping_id(asked(t, cols, row), k.by) == mapping_id(asked(t, cols, Seq::empty()), k.by));
    assert(asked_way(v, k.is_descending) =~= seq![
        v,
        Value::Str(
            if k.is_descending {
                "DESC"@
            } else {
                "ASC"@
            },
        ),
    ]);
}

/// Two rows compare by the columns as they do by the keys.
pub(super) proof fn lemma_marks_order(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    a: Record,
    b: Record,
)
    requires
        flags.len() == of.len(),
        keys_static(t, cols, of, flags),
        keys_row_ok(t, cols, of, a),
        keys_row_ok(t, cols, of, b),
        flags_hold(t, cols, of, flags, a),
        flags_hold(t, cols, of, flags, b),
    ensures
        marks(t, cols, of, flags, a).len() == all_ways(cols, of, flags).len(),
        marks(t, cols, of, flags, b).len() == all_ways(cols, of, flags).len(),
        stands(
            all_ways(cols, of, flags),
            as_keys(marks(t, cols, of, flags, a)),
            as_keys(marks(t, cols, of, flags, b)),
            all_ways(cols, of, flags).len(),
        ) == rows_order(t, cols, of, unsorted(a), unsorted(b)),
    decreases of.len(),
{
    hide(key_row_ok);
    hide(key_static);
    hide(key_value);
    hide(sort_value);
    hide(order_of);
    hide(key_stands);
    hide(key_of);
    hide(low_of);
    hide(way_of);
    if of.len() > 0 {
        let (rest, had) = (of.drop_last(), flags.drop_last());
        assert forall|i: int| 0 <= i < rest.len() implies key_row_ok(t, cols, #[trigger] rest[i], a)
            && key_row_ok(t, cols, rest[i], b) && key_static(t, cols, rest[i], had[i]) by {
            assert(rest[i] == of[i] && had[i] == flags[i]);
        }
        assert forall|i: int| #![trigger rest[i]] 0 <= i < rest.len() && had[i] implies !(key_value(
            t,
            cols,
            rest[i],
            a,
        ) is List) && !(key_value(t, cols, rest[i], b) is List) by {
            assert(rest[i] == of[i] && had[i] == flags[i]);
        }
        lemma_marks_order(t, cols, rest, had, a, b);
        let k = of.last();
        let flag = flags.last();
        assert(of[of.len() - 1] == k);
        lemma_key_order(t, cols, k, flag, a, b);
        lemma_stands_more(
            cols,
            k,
            flag,
            all_ways(cols, rest, had),
            marks(t, cols, rest, had, a),
            marks(t, cols, rest, had, b),
            key_marks(t, cols, k, flag, a),
            key_marks(t, cols, k, flag, b),
        );
    }
}

/// Whether a key that is said to hold no list holds none on a row.
pub(super) open spec fn flags_hold(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    row: Record,
) -> bool {
    forall|i: int|
        #![trigger of[i]]
        0 <= i < of.len() && flags[i] ==> !(key_value(t, cols, of[i], row) is List)
}

/// Each column of one key holds one value.
#[verifier::spinoff_prover]
proof fn lemma_key_marks_flat(t: Told, cols: Columns, k: SortKey, flag: bool, row: Record)
    requires
        key_static(t, cols, k, flag),
        key_row_ok(t, cols, k, row),
        flag ==> !(key_value(t, cols, k, row) is List),
    ensures
        forall|i: int|
            0 <= i < key_marks(t, cols, k, flag, row).len() ==> single(
                #[trigger] key_marks(t, cols, k, flag, row)[i],
            ),
{
    hide(value);
    hide(covered);
    hide(steady);
    hide(own_key);
    hide(proved);
    hide(typed);
    hide(type_of);
    let v = key_value(t, cols, k, row);
    let ty = type_of(cols, k.by);
    let id = mapping_id(asked(t, cols, row), k.by);
    let g = k.is_descending;
    assert(engine_key(t.env, v, g) == engine_key(t.env, v, g));
    if !(ty is Ip) && !engine_orders(t.env, ty, id) {
        if there(v) {
            lemma_own_key(v, g);
            let m = choose|m: int| 0 <= m < listed(v).len() && listed(v)[m] == own_key(v, g);
            assert(listed(v)[m] == own_key(v, g));
            if !(v is List) {
                assert(listed(v)[0] == v);
            }
        } else {
            reveal(own_key);
        }
    }
}

/// Neither a list nor a map.
pub(super) open spec fn single(v: Value) -> bool {
    !(v is List) && !(v is Map)
}

/// Each of the columns holds one value.
pub(super) proof fn lemma_marks_flat(
    t: Told,
    cols: Columns,
    of: Seq<SortKey>,
    flags: Seq<bool>,
    row: Record,
)
    requires
        flags.len() == of.len(),
        keys_static(t, cols, of, flags),
        keys_row_ok(t, cols, of, row),
        flags_hold(t, cols, of, flags, row),
    ensures
        forall|i: int|
            0 <= i < marks(t, cols, of, flags, row).len() ==> single(
                #[trigger] marks(t, cols, of, flags, row)[i],
            ),
    decreases of.len(),
{
    hide(key_row_ok);
    hide(key_static);
    hide(key_value);
    hide(key_marks);
    hide(single);
    if of.len() > 0 {
        let (rest, had) = (of.drop_last(), flags.drop_last());
        assert forall|i: int| 0 <= i < rest.len() implies key_row_ok(
            t,
            cols,
            #[trigger] rest[i],
            row,
        ) && key_static(t, cols, rest[i], had[i]) by {
            assert(rest[i] == of[i] && had[i] == flags[i]);
        }
        assert forall|i: int| #![trigger rest[i]] 0 <= i < rest.len() && had[i] implies !(key_value(
            t,
            cols,
            rest[i],
            row,
        ) is List) by {
            assert(rest[i] == of[i] && had[i] == flags[i]);
        }
        lemma_marks_flat(t, cols, rest, had, row);
        assert(of[of.len() - 1] == of.last());
        lemma_key_marks_flat(t, cols, of.last(), flags.last(), row);
        let first = marks(t, cols, rest, had, row);
        let last = key_marks(t, cols, of.last(), flags.last(), row);
        let all = marks(t, cols, of, flags, row);
        assert forall|i: int| 0 <= i < all.len() implies single(#[trigger] all[i]) by {
            if i < first.len() {
                assert(all[i] == first[i]);
            } else {
                assert(all[i] == last[i - first.len()]);
            }
        }
    }
}

} // verus!
