//! What a `group` gives where some of its aggregates are `first` or `last`, which read the rows
//! of a group in an order.
//!
//! What is proved ([`lemma_group_ended`]): what `told::groups` says of a `group` without such an
//! aggregate holds of its keys, its groups and each other aggregate; and a `first` or `last` that
//! skips what is missing gives the value of a row behind or before which no other stands
//! ([`is_end_of`]). It is also a value that an `any` may give ([`as_any`]), by which what is said
//! of a row with none in an order says something of it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::Item;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, turned};

#[cfg(verus_keep_ghost)]
use super::super::rows::{
    lemma_placed_slot, lemma_places_order, lemma_read_values, lemma_sorted_order, slot,
};
use super::*;

verus! {

// ---- What is said
/// Whether an aggregate is a `first` or `last` of one value of each row, in an order that is
/// written, which skips a row without a value.
pub open spec fn is_ending(e: Env, a: means::Aggregate) -> bool {
    &&& a.agg is First || a.agg is Last
    &&& a.of is Some
    &&& !a.each && a.estimate is None
    &&& taken(e, a.skip_missing)
    &&& a.order matches Some(means::Choice::Set(_))
}

/// The parts of the order that an aggregate reads in.
pub open spec fn order_of(a: means::Aggregate) -> Seq<means::OrderKey> {
    a.order->Some_0->Set_0
}

/// An aggregate that reads in an order as one that gives any of the values; another as it is.
pub open spec fn as_any(a: means::Aggregate) -> means::Aggregate {
    if a.order is Some {
        means::Aggregate { agg: means::Agg::Any, order: None, ..a }
    } else {
        a
    }
}

/// The same of each of some.
pub open spec fn all_any(aggs: Seq<means::Aggregate>) -> Seq<means::Aggregate> {
    Seq::new(aggs.len(), |k: int| as_any(aggs[k]))
}

/// Whether a scope is in another, but for the elements that it names: an order also names the
/// value itself.
pub open spec fn about(here: Scope, at: Scope) -> bool {
    here.of == at.of && here.params == at.params
}

/// What the aggregates that read in an order read in: the `k`th by these values of a row.
pub open spec fn ends_on(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    by: Seq<spec_fn(Record) -> Seq<Value>>,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& by.len() == aggs.len()
    &&& forall|k: int|
        0 <= k < aggs.len() && (#[trigger] aggs[k]).order is Some ==> is_ending(w.env, aggs[k])
            && orders_by(w, order_of(aggs[k]), at, by[k], good)
}

/// Whether the parts of an order have these values on each good row.
pub open spec fn orders_by(
    w: World,
    order: Seq<means::OrderKey>,
    at: Scope,
    by: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
) -> bool {
    &&& forall|row: Record| (#[trigger] by(row)).len() == order.len()
    &&& forall|here: Scope, j: int|
        about(here, at) && good(here.row) && 0 <= j < order.len() ==> #[trigger] gives(
            w,
            order[j].by,
            here,
            by(here.row)[j],
        )
}

/// Whether a row has a value for an aggregate.
pub open spec fn has_value(rows: Table, value: spec_fn(Record) -> Value, i: int) -> bool {
    !(one(value(rows[i].row)) is Missing)
}

/// Whether a row stands before another, or behind it, or with it.
pub open spec fn stands_out(
    order: Seq<By>,
    last: bool,
    by: spec_fn(Record) -> Seq<Value>,
    rows: Table,
    i: int,
    j: int,
) -> bool {
    let how = places(order, as_keys(by(rows[i].row)), as_keys(by(rows[j].row)), order.len());
    if last {
        !(how is Before)
    } else {
        !(how is After)
    }
}

/// Whether this is the value of a row, of those that have one, that no other stands before, or,
/// for the last, behind. Of rows that are tied it is that of any. None where no row has one.
pub open spec fn is_end_of(
    order: Seq<By>,
    last: bool,
    rows: Table,
    read: Seq<int>,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    v: Value,
) -> bool {
    if exists|i: int| read.contains(i) && #[trigger] has_value(rows, value, i) {
        exists|i: int|
            read.contains(i) && #[trigger] has_value(rows, value, i) && v == one(value(rows[i].row))
                && forall|j: int|
                read.contains(j) && #[trigger] has_value(rows, value, j) ==> stands_out(
                    order,
                    last,
                    by,
                    rows,
                    i,
                    j,
                )
    } else {
        v is Missing
    }
}

/// [`is_row_where`] where some aggregates read in an order.
pub open spec fn is_row_ended(
    w: World,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    by: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    t: Tuple,
) -> bool {
    &&& t.behind == behind(those(rows, of.rows))
    &&& exists|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && are_said(w, rows, aggs, values, by, only, of.rows, said)
            && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

/// What each aggregate says of the rows of a group.
pub open spec fn are_said(
    w: World,
    rows: Table,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    by: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    members: Seq<int>,
    said: Seq<Value>,
) -> bool {
    forall|k: int|
        0 <= k < aggs.len() ==> one_said(
            w,
            aggs[k],
            rows,
            counted(rows, members, only[k]),
            values[k],
            by[k],
            #[trigger] said[k],
        )
}

/// What one says of the rows that it reads.
pub open spec fn one_said(
    w: World,
    a: means::Aggregate,
    rows: Table,
    read: Seq<int>,
    value: Option<spec_fn(Record) -> Value>,
    by: spec_fn(Record) -> Seq<Value>,
    v: Value,
) -> bool {
    &&& is_said(w.env, as_any(a), rows, read, value, v)
    &&& a.order is Some ==> (a.agg is First || a.agg is Last) && value is Some && is_end_of(
        opentide_semantics::meaning::by(w, order_of(a)),
        a.agg is Last,
        rows,
        read,
        value->Some_0,
        by,
        v,
    )
}

// ---- Sorted items
/// Sorting loses no item.
proof fn lemma_sorted_has<T>(items: Seq<T>, by: spec_fn(T, T) -> Order, i: int)
    requires
        0 <= i < items.len(),
    ensures
        sorted(items, by).contains(items[i]),
    decreases items.len(),
{
    let front = items.drop_last();
    let x = items.last();
    let rest = sorted(front, by);
    lemma_placed_slot(rest, x, by);
    let k = slot(rest, x, by);
    let out = sorted(items, by);
    assert(out == rest.insert(k, x));
    if i == items.len() - 1 {
        assert(out[k] == x);
    } else {
        lemma_sorted_has(front, by, i);
        assert(front[i] == items[i]);
        let m = choose|m: int| 0 <= m < rest.len() && rest[m] == items[i];
        assert(out[if m < k {
            m
        } else {
            m + 1
        }] == items[i]);
    }
}

/// The first and the last of the items that a filter leaves.
proof fn lemma_kept_ends<T>(xs: Seq<T>, stays: spec_fn(T) -> bool)
    ensures
        (exists|i: int| 0 <= i < xs.len() && stays(#[trigger] xs[i])) ==> {
            let kept = xs.filter(stays);
            &&& kept.len() > 0
            &&& exists|k: int|
                0 <= k < xs.len() && stays(#[trigger] xs[k]) && kept[0] == xs[k] && forall|i: int|
                    0 <= i < k ==> !stays(#[trigger] xs[i])
            &&& exists|k: int|
                0 <= k < xs.len() && stays(#[trigger] xs[k]) && kept.last() == xs[k] && forall|
                    i: int,
                |
                    k < i < xs.len() ==> !stays(#[trigger] xs[i])
        },
        (forall|i: int| 0 <= i < xs.len() ==> !stays(#[trigger] xs[i])) ==> xs.filter(stays).len()
            == 0,
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() > 0 {
        let rest = xs.drop_last();
        let n = rest.len() as int;
        lemma_kept_ends(rest, stays);
        assert forall|i: int| 0 <= i < n implies #[trigger] rest[i] == xs[i] by {}
        let (was, kept) = (rest.filter(stays), xs.filter(stays));
        if exists|i: int| 0 <= i < rest.len() && stays(#[trigger] rest[i]) {
            let k = choose|k: int|
                0 <= k < rest.len() && stays(#[trigger] rest[k]) && was[0] == rest[k] && forall|
                    i: int,
                |
                    0 <= i < k ==> !stays(#[trigger] rest[i]);
            assert(kept[0] == was[0]);
            assert(stays(xs[k]) && kept[0] == xs[k]);
            assert forall|i: int| 0 <= i < k implies !stays(#[trigger] xs[i]) by {
                assert(rest[i] == xs[i]);
            }
            if !stays(xs[n]) {
                let m = choose|k: int|
                    0 <= k < rest.len() && stays(#[trigger] rest[k]) && was.last() == rest[k]
                        && forall|i: int| k < i < rest.len() ==> !stays(#[trigger] rest[i]);
                assert(kept == was);
                assert(stays(xs[m]) && kept.last() == xs[m]);
                assert forall|i: int| m < i < xs.len() implies !stays(#[trigger] xs[i]) by {
                    if i < n {
                        assert(rest[i] == xs[i]);
                    }
                }
            } else {
                assert(kept.last() == xs[n]);
            }
        } else {
            assert forall|i: int| 0 <= i < n implies !stays(#[trigger] xs[i]) by {
                assert(rest[i] == xs[i]);
            }
            if stays(xs[n]) {
                assert(kept.len() == 1 && kept[0] == xs[n]);
            }
        }
    }
}

// ---- One aggregate
/// What an item of a row is, and how two of them stand.
pub(crate) open spec fn item_of(
    table: Table,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    i: int,
) -> Item {
    Item { value: one(value(table[i].row)), row: i, place: as_keys(by(table[i].row)) }
}

/// What an aggregate reads of some rows that it reads in an order.
pub(crate) proof fn lemma_items_placed(
    w: World,
    a: means::Aggregate,
    table: Table,
    turn: Seq<int>,
    here: Scope,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    good: spec_fn(Record) -> bool,
)
    requires
        !a.each,
        a.order matches Some(means::Choice::Set(_)),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        orders_by(w, order_of(a), here, by, good),
        forall|k: int| 0 <= k < turn.len() ==> good(table[#[trigger] turn[k]].row),
    ensures
        items_of(opentide_semantics::meaning::agg(w, a), table, turn, here) == Ok::<
            Seq<Item>,
            Stop,
        >(turn.map_values(|i: int| item_of(table, value, by, i))),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    reveal(gives);
    reveal_with_fuel(each_row, 2);
    let made = opentide_semantics::meaning::agg(w, a);
    let keys = order_of(a);
    let order = opentide_semantics::meaning::by(w, keys);
    assert(made.order == Some(order));
    let x = a.of->Some_0;
    let n = turn.len();
    let all = turn.map_values(|i: int| item_of(table, value, by, i));
    let f = |k: int|
        {
            let there = here.on(turn[k] as nat, table[turn[k]].row);
            match made.of {
                None => Ok(Seq::empty()),
                Some(of) => match of(there.part(0)) {
                    Err(stop) => Err(stop),
                    Ok(v) => {
                        let values = if made.agg.each {
                            opentide_semantics::value::listed(v).map_values(|v: Value| one(v))
                        } else {
                            seq![one(v)]
                        };
                        each_row(
                            values.len(),
                            |j: int|
                                match made.order {
                                    None => Ok(
                                        seq![
                                            Item {
                                                value: values[j],
                                                row: turn[k],
                                                place: Seq::empty(),
                                            },
                                        ],
                                    ),
                                    Some(order) => match place_of(
                                        order,
                                        there.element(j as nat, "value"@, values[j]),
                                    ) {
                                        Err(stop) => Err(stop),
                                        Ok(place) => Ok(
                                            seq![Item { value: values[j], row: turn[k], place }],
                                        ),
                                    },
                                },
                        )
                    },
                },
            }
        };
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<Seq<Item>, Stop>(
        seq![all[k]],
    ) by {
        let there = here.on(turn[k] as nat, table[turn[k]].row);
        let row = there.row;
        assert(within(there, here));
        assert(good(table[turn[k]].row));
        assert(gives(w, x, there, value(row)));
        assert(alike(there.part(0), there));
        let v = one(value(row));
        assert(seq![v][0] == v);
        let deep = there.element(0, "value"@, v);
        let terms = order.map_values(|b: By| b.term);
        assert(by(row).len() == keys.len());
        assert forall|j: int| 0 <= j < terms.len() implies #[trigger] (terms[j])(
            deep.part(j as nat),
        ) == Ok::<Value, Stop>(by(row)[j]) by {
            let one = deep.part(j as nat);
            assert(about(one, here));
            assert(one.row == row);
            assert(gives(w, keys[j].by, one, by(one.row)[j]));
            assert(alike(one, one));
        }
        lemma_read_values(terms, deep, by(row));
        assert(place_of(order, deep) == Ok::<Seq<Key>, Stop>(as_keys(by(row))));
        assert(f(k)->Ok_0 =~= seq![all[k]]);
    }
    super::super::lemma_each_one(n, f, all);
    assert(all.take(n as int) =~= all);
    assert(items_of(made, table, turn, here) =~= each_row(n, f));
}

/// How two items stand.
pub(crate) open spec fn item_order(order: Seq<By>) -> spec_fn(Item, Item) -> Order {
    |x: Item, y: Item| places(order, x.place, y.place, order.len())
}

/// The items of some rows, sorted: one for each, and none after a later one.
pub(crate) open spec fn are_sorted(
    order: Seq<By>,
    table: Table,
    read: Seq<int>,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    out: Seq<Item>,
) -> bool {
    &&& forall|k: int|
        0 <= k < out.len() ==> #[trigger] out[k] == item_of(table, value, by, out[k].row)
            && read.contains(out[k].row)
    &&& forall|i: int| #[trigger] read.contains(i) ==> has_item(out, i)
    &&& forall|k: int, m: int|
        0 <= k < m < out.len() ==> !(places(
            order,
            (#[trigger] out[k]).place,
            (#[trigger] out[m]).place,
            order.len(),
        ) is After)
}

/// Whether one of some items is that of a row.
pub(crate) open spec fn has_item(out: Seq<Item>, i: int) -> bool {
    exists|k: int| 0 <= k < out.len() && (#[trigger] out[k]).row == i
}

/// Sorting the items of some rows gives those.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_items_sorted(
    order: Seq<By>,
    table: Table,
    read: Seq<int>,
    turn: Seq<int>,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
)
    requires
        turn.no_duplicates(),
        forall|i: int| #[trigger] turn.contains(i) <==> read.contains(i),
    ensures
        are_sorted(
            order,
            table,
            read,
            value,
            by,
            sorted(turn.map_values(|i: int| item_of(table, value, by, i)), item_order(order)),
        ),
        ({
            let out = sorted(
                turn.map_values(|i: int| item_of(table, value, by, i)),
                item_order(order),
            );
            &&& out.len() == turn.len()
            &&& forall|i: int, j: int|
                0 <= i < j < turn.len() ==> (#[trigger] out[i]).row != (#[trigger] out[j]).row
        }),
{
    hide(places);
    hide(sorted);
    let of = |i: int| item_of(table, value, by, i);
    let items = turn.map_values(of);
    let stand = item_order(order);
    let row = |x: Item| x.row;
    assert forall|a: Item, b: Item| #[trigger] stand(b, a) == turned(stand(a, b)) by {
        lemma_places_order(order, a.place, b.place, b.place, order.len());
    }
    assert forall|a: Item, b: Item, c: Item|
        !(#[trigger] stand(a, b) is After) && !(#[trigger] stand(b, c) is After) implies !(stand(
        a,
        c,
    ) is After) by {
        lemma_places_order(order, a.place, b.place, c.place, order.len());
    }
    assert forall|i: int, j: int| 0 <= i < j < items.len() implies row(#[trigger] items[i]) != row(
        #[trigger] items[j],
    ) by {
        assert(items[i].row == turn[i] && items[j].row == turn[j]);
    }
    lemma_sorted_order(items, stand, row);
    let out = sorted(items, stand);
    assert forall|i: int, j: int| 0 <= i < j < turn.len() implies (#[trigger] out[i]).row != (
    #[trigger] out[j]).row by {
        assert(row(out[i]) != row(out[j]));
    }
    assert forall|k: int| 0 <= k < out.len() implies #[trigger] out[k] == item_of(
        table,
        value,
        by,
        out[k].row,
    ) && read.contains(out[k].row) by {
        assert(items.contains(out[k]));
        let j = choose|j: int| 0 <= j < items.len() && items[j] == out[k];
        assert(items[j] == of(turn[j]));
        assert(turn.contains(turn[j]));
    }
    assert forall|i: int| #[trigger] read.contains(i) implies has_item(out, i) by {
        assert(turn.contains(i));
        let j = choose|j: int| 0 <= j < turn.len() && turn[j] == i;
        lemma_sorted_has(items, stand, j);
        let k = choose|k: int| 0 <= k < out.len() && out[k] == items[j];
        assert(out[k].row == i);
    }
    assert forall|k: int, m: int| 0 <= k < m < out.len() implies !(places(
        order,
        (#[trigger] out[k]).place,
        (#[trigger] out[m]).place,
        order.len(),
    ) is After) by {
        assert(!(stand(out[k], out[m]) is After));
    }
}

/// What a `first` or `last` gives of its rows, sorted.
#[verifier::spinoff_prover]
proof fn lemma_end_found(
    order: Seq<By>,
    last: bool,
    table: Table,
    read: Seq<int>,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    out: Seq<Item>,
    v: Value,
)
    requires
        are_sorted(order, table, read, value, by, out),
        ({
            let from = present(out.map_values(|i: Item| i.value));
            v == if from.len() == 0 {
                Value::Missing
            } else if last {
                from.last()
            } else {
                from[0]
            }
        }),
    ensures
        is_end_of(order, last, table, read, value, by, v),
{
    hide(places);
    let every = out.map_values(|i: Item| i.value);
    let stays = |v: Value| !(v is Missing);
    lemma_kept_ends(every, stays);
    let from = present(every);
    assert(from == every.filter(stays));
    assert forall|k: int| 0 <= k < out.len() implies stays(#[trigger] every[k]) == has_value(
        table,
        value,
        out[k].row,
    ) && every[k] == one(value(table[out[k].row].row)) by {
        assert(out[k] == item_of(table, value, by, out[k].row));
    }
    if exists|i: int| read.contains(i) && #[trigger] has_value(table, value, i) {
        let i = choose|i: int| read.contains(i) && #[trigger] has_value(table, value, i);
        assert(has_item(out, i));
        let some = choose|k: int| 0 <= k < out.len() && (#[trigger] out[k]).row == i;
        assert(stays(every[some]));
        let k = if last {
            choose|k: int|
                0 <= k < every.len() && stays(#[trigger] every[k]) && from.last() == every[k]
                    && forall|i: int| k < i < every.len() ==> !stays(#[trigger] every[i])
        } else {
            choose|k: int|
                0 <= k < every.len() && stays(#[trigger] every[k]) && from[0] == every[k] && forall|
                    i: int,
                |
                    0 <= i < k ==> !stays(#[trigger] every[i])
        };
        let mine = out[k].row;
        assert(out[k] == item_of(table, value, by, mine));
        assert(has_value(table, value, mine));
        assert forall|j: int|
            read.contains(j) && #[trigger] has_value(table, value, j) implies stands_out(
            order,
            last,
            by,
            table,
            mine,
            j,
        ) by {
            assert(has_item(out, j));
            let m = choose|m: int| 0 <= m < out.len() && (#[trigger] out[m]).row == j;
            assert(out[m] == item_of(table, value, by, j));
            assert(stays(every[m]));
            lemma_places_order(order, out[k].place, out[m].place, out[m].place, order.len());
            if m < k {
                assert(last);
            } else if k < m {
                assert(!last);
            }
        }
        assert(v == one(value(table[mine].row)));
    } else {
        assert forall|k: int| 0 <= k < every.len() implies !stays(#[trigger] every[k]) by {
            assert(read.contains(out[k].row));
        }
    }
}

/// The value of one row is one that `any` may give.
proof fn lemma_end_any(
    e: Env,
    a: means::Aggregate,
    order: Seq<By>,
    last: bool,
    table: Table,
    read: Seq<int>,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    v: Value,
)
    requires
        a.agg is Any,
        is_end_of(order, last, table, read, value, by, v),
    ensures
        is_said(e, a, table, read, Some(value), v),
{
    let n = read.len();
    let stays = |v: Value| !(v is Missing);
    if exists|i: int| read.contains(i) && #[trigger] has_value(table, value, i) {
        let i = choose|i: int|
            read.contains(i) && #[trigger] has_value(table, value, i) && v == one(
                value(table[i].row),
            ) && forall|j: int|
                read.contains(j) && #[trigger] has_value(table, value, j) ==> stands_out(
                    order,
                    last,
                    by,
                    table,
                    i,
                    j,
                );
        let k = choose|k: int| 0 <= k < read.len() && read[k] == i;
        let turn = Seq::new(
            n,
            |j: int|
                if j == 0 {
                    k
                } else if j == k {
                    0
                } else {
                    j
                },
        );
        assert(is_order(turn, n));
        let every = turn.map_values(|i: int| one(value(table[read[i]].row)));
        assert(every[0] == v && stays(every[0]));
        lemma_kept_ends(every, stays);
        assert(present(every) == every.filter(stays));
        assert(present(every)[0] == v);
        assert(v == aggregated(e, a, every, present(every)));
    } else {
        let turn = Seq::new(n, |j: int| j);
        assert(is_order(turn, n));
        let every = turn.map_values(|i: int| one(value(table[read[i]].row)));
        assert forall|j: int| 0 <= j < every.len() implies !stays(#[trigger] every[j]) by {
            assert(read.contains(read[j]));
            assert(!has_value(table, value, read[j]));
        }
        lemma_kept_ends(every, stays);
        assert(present(every) == every.filter(stays));
        assert(v == aggregated(e, a, every, present(every)));
    }
}

/// A `first` or `last` over some rows gives the value of the one that stands first or last.
proof fn lemma_ended(
    w: World,
    a: means::Aggregate,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
    value: spec_fn(Record) -> Value,
    by: spec_fn(Record) -> Seq<Value>,
    only: Option<spec_fn(Record) -> bool>,
    good: spec_fn(Record) -> bool,
)
    requires
        is_ending(w.env, a),
        a.condition is None <==> only is None,
        are_rows(members, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
        a.of matches Some(x) && forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> gives(w, x, there, value(there.row)),
        orders_by(w, order_of(a), here, by, good),
        a.condition matches Some(c) ==> forall|there: Scope|
            #![trigger within(there, here)]
            within(there, here) && good(there.row) ==> tells(
                w,
                c,
                there,
                (only->Some_0)(there.row),
            ),
    ensures
        aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            table,
            members,
            turn,
            here,
        ) matches Ok(v) && one_said(w, a, table, counted(table, members, only), Some(value), by, v),
{
    reveal(opentide_semantics::meaning::agg);
    reveal(opentide_semantics::meaning::says);
    reveal(opentide_semantics::meaning::ordering);
    let made = opentide_semantics::meaning::agg(w, a);
    let order = opentide_semantics::meaning::by(w, order_of(a));
    assert(a.order == Some(means::Choice::Set(order_of(a))));
    assert(opentide_semantics::meaning::ordering(w, a.order->Some_0) == order) by {
        reveal(opentide_semantics::meaning::by);
    }
    assert(made.agg == a);
    assert(made.order == Some(order));
    assert(made.of is Some);
    let own = own_scope(a, here);
    let read = counted(table, members, only);
    if a.condition is Some {
        let c = a.condition->Some_0;
        let says = made.condition->Some_0;
        let holds = only->Some_0;
        assert forall|there: Scope|
            #![trigger says(there)]
            within(there, own.part(1)) && good(there.row) implies (says(there) matches Ok(t) && (
        t is True <==> holds(there.row))) by {
            assert(within(there, here));
            assert(tells(w, c, there, holds(there.row)));
            reveal(tells);
            assert(alike(there, there));
        }
        lemma_only(says, table, members, own.part(1), holds, good);
        lemma_some_rows(members, |i: int| holds(table[i].row), table.len());
        assert(read =~= members.filter(|i: int| holds(table[i].row)));
    } else {
        assert(made.condition is None);
    }
    assert(are_rows(read, table.len()));
    let x = a.of->Some_0;
    assert forall|there: Scope|
        #![trigger within(there, own)]
        within(there, own) && good(there.row) implies gives(w, x, there, value(there.row)) by {
        assert(within(there, here));
    }
    assert(orders_by(w, order_of(a), own, by, good)) by {
        assert forall|there: Scope, j: int|
            about(there, own) && good(there.row) && 0 <= j < order_of(
                a,
            ).len() implies #[trigger] gives(w, order_of(a)[j].by, there, by(there.row)[j]) by {
            assert(about(there, here));
        }
    }
    let there = Scope { site: turn, ..here };
    let rows = in_picked_order(w.env, table, read, there);
    assert(as_ordered(picked(w.env, turn, table.len()), read) == rows);
    lemma_picked_rows(w.env, table, read, there);
    assert forall|k: int| 0 <= k < rows.len() implies good(table[#[trigger] rows[k]].row) by {
        assert(read.contains(rows[k]));
        let j = choose|j: int| 0 <= j < read.len() && read[j] == rows[k];
        assert(0 <= read[j] < table.len());
    }
    lemma_items_placed(w, a, table, rows, own, value, by, good);
    lemma_items_sorted(order, table, read, rows, value, by);
    let v = aggregate(w.env, made, table, members, turn, here)->Ok_0;
    let out = sorted(rows.map_values(|i: int| item_of(table, value, by, i)), item_order(order));
    assert(item_order(order) =~= |x: Item, y: Item| places(order, x.place, y.place, order.len()));
    lemma_end_found(order, a.agg is Last, table, read, value, by, out, v);
    assert(is_end_of(order, a.agg is Last, table, read, value, by, v));
    lemma_end_any(w.env, as_any(a), order, a.agg is Last, table, read, value, by, v);
}

// ---- A `group` as a whole
/// What the aggregates of a `group` say of some of its rows.
proof fn lemma_all_said(
    w: World,
    aggs: Seq<means::Aggregate>,
    at: Scope,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    by: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    table: Table,
    members: Seq<int>,
    turn: Site,
    here: Scope,
)
    requires
        read_on(w, all_any(aggs), at, read, only, good),
        ends_on(w, aggs, at, by, good),
        within(here, at),
        are_rows(members, table.len()),
        forall|i: int| 0 <= i < table.len() ==> good(#[trigger] table[i].row),
    ensures
        nodes::aggregates(
            w.env,
            opentide_semantics::meaning::aggs(w, aggs),
            table,
            members,
            turn,
            here,
        ) matches Ok(more) && exists|said: Seq<Value>|
            #![trigger said.len()]
            said.len() == aggs.len() && are_said(w, table, aggs, read, by, only, members, said)
                && more == Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
{
    reveal(opentide_semantics::meaning::aggs);
    reveal(opentide_semantics::meaning::agg);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let any = all_any(aggs);
    let n = aggs.len();
    let f = |i: int| aggregate(w.env, made[i], table, members, turn, here);
    assert(made.len() == n);
    assert forall|k: int| 0 <= k < n implies (#[trigger] f(k)) is Ok && one_said(
        w,
        aggs[k],
        table,
        counted(table, members, only[k]),
        read[k],
        by[k],
        f(k)->Ok_0,
    ) by {
        let a = aggs[k];
        assert(any[k] == as_any(a));
        assert(is_plain(any[k]));
        assert(made[k] == opentide_semantics::meaning::agg(w, a));
        assert(a.of is None <==> read[k] is None);
        assert(a.condition is None <==> only[k] is None);
        if a.of is Some {
            let x = a.of->Some_0;
            assert forall|there: Scope|
                #![trigger within(there, here)]
                within(there, here) && good(there.row) implies gives(
                w,
                x,
                there,
                (read[k]->Some_0)(there.row),
            ) by {
                assert(within(there, at) && any[k].of == Some(x));
            }
        }
        if a.condition is Some {
            let c = a.condition->Some_0;
            assert forall|there: Scope|
                #![trigger within(there, here)]
                within(there, here) && good(there.row) implies tells(
                w,
                c,
                there,
                (only[k]->Some_0)(there.row),
            ) by {
                assert(within(there, at) && any[k].condition == Some(c));
            }
        }
        if a.order is Some {
            assert(is_ending(w.env, a));
            assert(orders_by(w, order_of(a), here, by[k], good)) by {
                assert(orders_by(w, order_of(a), at, by[k], good));
                assert forall|there: Scope, j: int|
                    about(there, here) && good(there.row) && 0 <= j < order_of(
                        a,
                    ).len() implies #[trigger] gives(
                    w,
                    order_of(a)[j].by,
                    there,
                    (by[k])(there.row)[j],
                ) by {
                    assert(about(there, at));
                }
            }
            lemma_ended(w, a, table, members, turn, here, read[k]->Some_0, by[k], only[k], good);
        } else {
            assert(any[k] == a);
            lemma_aggregate(w, a, table, members, turn, here, read[k], only[k], good);
        }
    }
    lemma_each(n, f);
    let said = each(n, f)->Ok_0;
    assert(are_said(w, table, aggs, read, by, only, members, said)) by {
        assert forall|k: int| 0 <= k < n implies one_said(
            w,
            aggs[k],
            table,
            counted(table, members, only[k]),
            read[k],
            by[k],
            #[trigger] said[k],
        ) by {
            assert(f(k) == Ok::<Value, Stop>(said[k]));
            assert(f(k) is Ok);
        }
    }
    let more = nodes::aggregates(w.env, made, table, members, turn, here);
    assert forall|k: int| 0 <= k < n implies (#[trigger] made[k]).agg.name == aggs[k].name by {
        assert(made[k] == opentide_semantics::meaning::agg(w, aggs[k]));
    }
    assert(more->Ok_0 =~= Seq::new(n, |k: int| (aggs[k].name, said[k])));
    assert(said.len() == n);
}

/// The row of each group.
proof fn lemma_rows_ended(
    w: World,
    rows: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    top: Scope,
    at: Scope,
    groups: Seq<Group>,
)
    requires
        read_on(w, all_any(aggs), top, read, only, good),
        ends_on(w, aggs, top, placed, good),
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        within(at, top),
        forall|g: int|
            0 <= g < groups.len() ==> are_rows((#[trigger] groups[g]).rows, rows.len())
                && groups[g].values.len() == names.len(),
    ensures
        each_row(
            groups.len(),
            group_step(
                w.env,
                rows,
                names,
                by,
                opentide_semantics::meaning::aggs(w, aggs),
                at,
                groups,
            ),
        ) matches Ok(out) && out.len() == groups.len() && forall|g: int|
            0 <= g < groups.len() ==> is_row_ended(
                w,
                rows,
                names,
                aggs,
                read,
                placed,
                only,
                groups[g],
                #[trigger] out[g],
            ),
{
    hide(read_on);
    hide(ends_on);
    hide(are_said);
    hide(nodes::aggregates);
    let made = opentide_semantics::meaning::aggs(w, aggs);
    let n = groups.len();
    let f = group_step(w.env, rows, names, by, made, at, groups);
    let out = Seq::new(n, |k: int| f(k)->Ok_0[0]);
    assert forall|k: int| 0 <= k < n implies #[trigger] f(k) == Ok::<Table, Stop>(seq![out[k]])
        && is_row_ended(w, rows, names, aggs, read, placed, only, groups[k], out[k]) by {
        let g = groups[k];
        assert(are_rows(g.rows, rows.len()) && g.values.len() == names.len());
        let own = at.part(3).part(k as nat);
        assert(within(own, top));
        lemma_all_said(w, aggs, top, read, placed, only, good, rows, g.rows, at.part(3).site, own);
        assert(key_columns(names, g.values) =~= Seq::new(
            names.len(),
            |c: int| (names[c], with_ints(g.values[c])),
        ));
        assert(f(k)->Ok_0 =~= seq![out[k]]);
    }
    super::super::lemma_each_one(n, f, out);
    assert(out.take(n as int) =~= out);
}

/// Whether a row that an aggregate in an order is in is one that `any` is in: what is said of
/// that holds of it.
pub proof fn lemma_ended_where(
    w: World,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: Seq<Option<spec_fn(Record) -> Value>>,
    by: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    of: Group,
    t: Tuple,
)
    requires
        is_row_ended(w, rows, names, aggs, values, by, only, of, t),
    ensures
        is_row_where(w.env, rows, names, all_any(aggs), values, only, of, t),
{
    let any = all_any(aggs);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && are_said(w, rows, aggs, values, by, only, of.rows, said)
            && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|k: int| 0 <= k < any.len() implies is_said(
        w.env,
        any[k],
        rows,
        counted(rows, of.rows, only[k]),
        values[k],
        #[trigger] said[k],
    ) by {
        assert(one_said(
            w,
            aggs[k],
            rows,
            counted(rows, of.rows, only[k]),
            values[k],
            by[k],
            said[k],
        ));
    }
    assert(Seq::new(any.len(), |k: int| (any[k].name, said[k])) =~= Seq::new(
        aggs.len(),
        |k: int| (aggs[k].name, said[k]),
    ));
    assert(said.len() == any.len());
}

/// [`lemma_group_on`] where some aggregates are a `first` or `last` in an order: `placed` is what
/// the order of each reads of a row.
#[verifier::spinoff_prover]
pub proof fn lemma_group_ended(
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    rows: Table,
)
    requires
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, .. } && {
            &&& names.len() == keys.terms.len() && (names.len() > 0 || rows.len() > 0)
            &&& max_groups is None
            &&& !(taken(w.env, keys.list) is Every)
            &&& keys.missing matches Some(missing) ==> !(taken(w.env, missing) is Alone)
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < keys.terms.len()
                    ==> #[trigger] gives(w, keys.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len()
            &&& read_on(w, all_any(aggs), at, read, only, good)
            &&& ends_on(w, aggs, at, placed, good)
            &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(rows)
        },
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Group { names, keys, aggs, .. } && table(w, p, at) matches Ok(out)
            && exists|groups: Seq<Group>|
            #![trigger groups.len()]
            {
                &&& out.len() == groups.len()
                &&& is_grouped(rows, keys_by(w.env, keys, values), groups)
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_row_ended(
                        w,
                        rows,
                        names,
                        aggs,
                        read,
                        placed,
                        only,
                        groups[g],
                        #[trigger] out[g],
                    )
            },
{
    hide(read_on);
    hide(ends_on);
    hide(is_row_ended);
    group_is(w, p, at);
    if let means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } = p {
        let top = at.part(9);
        let by = keyed(w, keys);
        let of = keys_by(w.env, keys, values);
        let here = top.part(0);
        assert(within(top, at) && within(here, at));
        lemma_rows_keys(w, keys, here, rows, values, good);
        lemma_wide_keys(w.env, keys, values);
        lemma_all_grouped(by, rows, here, of);
        let found = grouped_by(by, rows, here, rows.len())->Ok_0;
        let groups = found.groups;
        assert forall|g: int| 0 <= g < groups.len() implies are_rows(
            (#[trigger] groups[g]).rows,
            rows.len(),
        ) && groups[g].values.len() == names.len() by {
            lemma_members(rows, of, groups, g);
            let first = groups[g].rows[0];
            assert(of(rows[first].row).contains(groups[g].values));
            assert(all_wide(of(rows[first].row), names.len()));
        }
        if names.len() == 0 {
            assert(by.terms.len() == 0) by {
                reveal(opentide_semantics::meaning::keyed);
                reveal(opentide_semantics::meaning::reads);
            }
            let there = here.on(0, rows[0].row);
            super::super::lemma_no_keys(by, there);
            assert(of(rows[0].row).map_values(|k: Seq<Value>| Some(k)).len() == 1);
            assert(in_a_group(groups, of(rows[0].row)[0]));
        }
        let made = opentide_semantics::meaning::aggs(w, aggs);
        lemma_group_steps(
            w.env,
            rows,
            names,
            by,
            made,
            taken_if(w.env, past),
            taken_if(w.env, on_empty),
            top,
            found,
            groups,
        );
        lemma_rows_ended(w, rows, names, by, aggs, read, placed, only, good, at, top, groups);
    }
}

} // verus!
