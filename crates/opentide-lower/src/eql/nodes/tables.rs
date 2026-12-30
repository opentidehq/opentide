//! The table of a step of a sequence has just the events that the step reads, each under
//! the keys it is read under.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::{Key, Sequence as Matched};
use opentide_semantics::env::Table;
use opentide_semantics::keys::{
    KeyedBy, RowKey, as_keys, choices, different_keys, keys_of, lacks, product,
};
use opentide_semantics::meaning::World;
use opentide_semantics::sequence::SequenceOf;
use opentide_semantics::value::{Key as Joined, Record, Value, key as joined_key, listed, one};
use opentide_semantics::words::{ListKey, MissingKey};
use vstd::prelude::*;

use super::super::Work;
use super::super::meaning::steps::{
    Log, field_of, has_key, has_values, is_of_step, key_value, key_values, keys_at,
};
use super::super::mirrors::{has_read, is_read_by, is_under, picked, stages};
use super::super::read::Asks;
use super::super::steps::{
    By, are_fields, are_taken_apart, has_keys, have_brackets, is_flat, is_named, needed_of,
    none_optional,
};
use crate::eql::meaning::sequences::{is_timed, row_of};
use crate::told::pending::{self, keys_at as read_keys};
use crate::told::windowed::values_of;
use crate::told::{kept, there};

verus! {

/// Whether each event of the log that a sequence may read has a time: all of them where the
/// time is `@timestamp`, and else those that have a value of the field of the time.
pub(in crate::eql) open(in crate::eql) spec fn are_timed(log: Log) -> bool {
    forall|i: int|
        0 <= i < log.events.len() && (log.timestamp == "@timestamp"@ || there(
            field_of(log, log.timestamp, row_of(log, i)),
        )) ==> #[trigger] is_timed(log, i)
}

/// Whether no event of the log has a list in a list, or a null in one, under these keys.
pub(in crate::eql) open(in crate::eql) spec fn are_all_taken_apart(
    log: Log,
    keys: Seq<Key>,
) -> bool {
    forall|i: int|
        0 <= i < log.events.len() ==> are_taken_apart(log, keys, #[trigger] row_of(log, i))
}

/// The table that the plan of a step gives has just the events that the step reads, each
/// under the keys it is read under.
pub(in crate::eql) proof fn lemma_table_read(
    work: Work,
    w: World,
    q: Matched,
    n: int,
    by: By,
    optional: bool,
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    table: Table,
    asks: Asks,
)
    requires
// The query.

        0 <= n < stages(q).len(),
        have_brackets(stages(q)),
        are_fields(q.by@, stages(q)),
        !optional ==> none_optional(q.by@, stages(q)),
        // The keys of the step.
        is_named(by.names@, keys_at(q.by@, stages(q)[n])),
        by.needed@ == needed_of(q.by@, stages(q), n),
        says.len() == keys_at(q.by@, stages(q)[n]).len(),
        forall|k: int, row: Record|
            0 <= k < says.len() ==> #[trigger] (says[k])(row) == key_value(
                work.log_of(w),
                keys_at(q.by@, stages(q)[n])[k],
                row,
            ),
        // The log.
        are_timed(work.log_of(w)),
        are_all_taken_apart(work.log_of(w), keys_at(q.by@, stages(q)[n])),
        // The node.
        says.len() > 0 ==> s.list is Each && s.missing == if optional {
            MissingKey::Same
        } else {
            MissingKey::Drop
        },
        table == kept(work.log_of(w).events, |row: Record| asks(w, row)),
        // What the events ask: no less than what the step asks by itself, and with the
        // keys just what makes an event one of the step.
        forall|row: Record| #[trigger]
            asks(w, row) ==> work.step_asks(stages(q)[n], by, optional, true)(w, row),
        forall|i: int|
            0 <= i < work.log_of(w).events.len() && is_timed(work.log_of(w), i) ==> (asks(
                w,
                #[trigger] row_of(work.log_of(w), i),
            ) && has_keys(work.log_of(w), keys_at(q.by@, stages(q)[n]), row_of(work.log_of(w), i)))
                == is_of_step(work.log_of(w), q.by@, stages(q), n, row_of(work.log_of(w), i)),
    ensures
        has_read(
            work.log_of(w),
            s,
            table,
            says,
            |i: int, key: Seq<Joined>| is_read_by(work.log_of(w), q, n, i, key),
        ),
{
    let log = work.log_of(w);
    let holds = |i: int| asks(w, row_of(log, i));
    let reads = |i: int, key: Seq<Joined>| is_read_by(log, q, n, i, key);
    lemma_picked(log.events, |row: Record| asks(w, row), holds);
    assert(table == picked(log.events, holds));
    assert forall|i: int, key: Seq<Joined>| 0 <= i < log.events.len() implies (#[trigger] reads(
        i,
        key,
    ) <==> holds(i) && is_under(s, says, row_of(log, i), key)) by {
        lemma_row_read(work, w, q, n, by, optional, s, says, asks, i, key);
    }
}

/// The same for one event and one key.
proof fn lemma_row_read(
    work: Work,
    w: World,
    q: Matched,
    n: int,
    by: By,
    optional: bool,
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    asks: Asks,
    i: int,
    key: Seq<Joined>,
)
    requires
        0 <= n < stages(q).len(),
        0 <= i < work.log_of(w).events.len(),
        have_brackets(stages(q)),
        are_fields(q.by@, stages(q)),
        !optional ==> none_optional(q.by@, stages(q)),
        is_named(by.names@, keys_at(q.by@, stages(q)[n])),
        by.needed@ == needed_of(q.by@, stages(q), n),
        says.len() == keys_at(q.by@, stages(q)[n]).len(),
        forall|k: int, row: Record|
            0 <= k < says.len() ==> #[trigger] (says[k])(row) == key_value(
                work.log_of(w),
                keys_at(q.by@, stages(q)[n])[k],
                row,
            ),
        are_timed(work.log_of(w)),
        are_all_taken_apart(work.log_of(w), keys_at(q.by@, stages(q)[n])),
        says.len() > 0 ==> s.list is Each && s.missing == if optional {
            MissingKey::Same
        } else {
            MissingKey::Drop
        },
        asks(w, row_of(work.log_of(w), i)) ==> work.step_asks(stages(q)[n], by, optional, true)(
            w,
            row_of(work.log_of(w), i),
        ),
        is_timed(work.log_of(w), i) ==> (asks(w, row_of(work.log_of(w), i)) && has_keys(
            work.log_of(w),
            keys_at(q.by@, stages(q)[n]),
            row_of(work.log_of(w), i),
        )) == is_of_step(work.log_of(w), q.by@, stages(q), n, row_of(work.log_of(w), i)),
    ensures
        is_read_by(work.log_of(w), q, n, i, key) <==> asks(w, row_of(work.log_of(w), i))
            && is_under(s, says, row_of(work.log_of(w), i), key),
{
    let log = work.log_of(w);
    let terms = stages(q);
    let keys = keys_at(q.by@, terms[n]);
    let row = row_of(log, i);
    assert(are_taken_apart(log, keys, row));
    if asks(w, row) {
        assert(work.step_asks(terms[n], by, optional, true)(w, row));
        assert(is_timed(log, i));
    }
    if has_key(log, keys, row, key) {
        lemma_has_keys(log, keys, row, key);
    }
    if asks(w, row) {
        lemma_under(work, w, q, n, by, optional, s, says, row, key);
    }
}

/// An event that has a join key has a value of each key.
pub(in crate::eql) proof fn lemma_has_keys(log: Log, keys: Seq<Key>, row: Record, key: Seq<Joined>)
    requires
        has_key(log, keys, row, key),
    ensures
        has_keys(log, keys, row),
{
    let values = choose|values: Seq<Value>| #[trigger]
        has_values(log, keys, row, values) && as_keys(values) == key;
    assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] key_values(
        log,
        keys[i],
        row,
    )).len() > 0 by {
        assert(key_values(log, keys[i], row).contains(values[i]));
    }
}

/// What the values of each key are.
spec fn columns_of(log: Log, keys: Seq<Key>, row: Record) -> Seq<Seq<Value>> {
    keys.map_values(|k: Key| key_values(log, k, row))
}

/// Under an event that the plan takes, the keys that the node reads are its join keys.
proof fn lemma_under(
    work: Work,
    w: World,
    q: Matched,
    n: int,
    by: By,
    optional: bool,
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    row: Record,
    key: Seq<Joined>,
)
    requires
        0 <= n < stages(q).len(),
        are_fields(q.by@, stages(q)),
        !optional ==> none_optional(q.by@, stages(q)),
        is_named(by.names@, keys_at(q.by@, stages(q)[n])),
        by.needed@ == needed_of(q.by@, stages(q), n),
        says.len() == keys_at(q.by@, stages(q)[n]).len(),
        forall|k: int, row: Record|
            0 <= k < says.len() ==> #[trigger] (says[k])(row) == key_value(
                work.log_of(w),
                keys_at(q.by@, stages(q)[n])[k],
                row,
            ),
        are_taken_apart(work.log_of(w), keys_at(q.by@, stages(q)[n]), row),
        says.len() > 0 ==> s.list is Each && s.missing == if optional {
            MissingKey::Same
        } else {
            MissingKey::Drop
        },
        work.step_asks(stages(q)[n], by, optional, true)(w, row),
    ensures
        is_under(s, says, row, key) <==> has_key(
            work.log_of(w),
            keys_at(q.by@, stages(q)[n]),
            row,
            key,
        ),
{
    let log = work.log_of(w);
    let keys = keys_at(q.by@, stages(q)[n]);
    assert forall|k: int| 0 <= k < keys.len() implies {
        &&& (#[trigger] keys[k]).field is Some
        &&& !optional ==> !keys[k].field->0.optional
        &&& optional && !keys[k].field->0.optional ==> there(key_value(log, keys[k], row))
    } by {
        assert(keys_at(q.by@, stages(q)[n])[k].field is Some);
        if optional && !keys[k].field->0.optional {
            lemma_needed(work, w, q, n, by, row, k);
        }
    }
    lemma_under_keys(log, keys, optional, s, says, row, key);
}

/// The keys that the node reads under a row are its join keys, where a row has a value of
/// each key that is not `?`, if a key may be missing at all.
pub(in crate::eql) proof fn lemma_under_keys(
    log: Log,
    keys: Seq<Key>,
    optional: bool,
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    row: Record,
    key: Seq<Joined>,
)
    requires
        says.len() == keys.len(),
        forall|k: int, row: Record|
            0 <= k < says.len() ==> #[trigger] (says[k])(row) == key_value(log, keys[k], row),
        forall|k: int| 0 <= k < keys.len() ==> (#[trigger] keys[k]).field is Some,
        !optional ==> forall|k: int|
            0 <= k < keys.len() ==> !(#[trigger] keys[k]).field->0.optional,
        optional ==> forall|k: int|
            0 <= k < keys.len() && !(#[trigger] keys[k]).field->0.optional ==> there(
                key_value(log, keys[k], row),
            ),
        are_taken_apart(log, keys, row),
        says.len() > 0 ==> s.list is Each && s.missing == if optional {
            MissingKey::Same
        } else {
            MissingKey::Drop
        },
    ensures
        is_under(s, says, row, key) <==> has_key(log, keys, row, key),
{
    let values = values_of(says, row);
    let columns = values.map_values(|v: Value| choices(v, s.list));
    let theirs = columns_of(log, keys, row);
    assert(values.len() == keys.len());
    assert forall|values: Seq<Value>| #[trigger]
        has_values(log, keys, row, values) == product(theirs).contains(values) by {
        lemma_product_has(theirs, values);
        if has_values(log, keys, row, values) {
            assert forall|k: int| 0 <= k < theirs.len() implies (#[trigger] theirs[k]).contains(
                values[k],
            ) by {
                assert(key_values(log, keys[k], row).contains(values[k]));
            }
        }
        if product(theirs).contains(values) {
            assert forall|k: int| 0 <= k < keys.len() implies key_values(
                log,
                keys[k],
                row,
            ).contains(#[trigger] values[k]) by {
                assert(theirs[k].contains(values[k]));
            }
        }
    }
    if keys.len() == 0 {
        lemma_no_keys(s, says, row, key);
        assert(product(theirs) =~= seq![Seq::<Value>::empty()]);
        let none = Seq::<Value>::empty();
        lemma_product_has(theirs, none);
        assert(product(theirs).contains(none));
        assert(has_values(log, keys, row, none));
        if has_key(log, keys, row, key) {
            let v = choose|v: Seq<Value>| #[trigger]
                has_values(log, keys, row, v) && as_keys(v) == key;
            assert(v =~= none);
        }
        assert(as_keys(none) == key <==> has_key(log, keys, row, key));
    } else {
        assert forall|k: int| 0 <= k < keys.len() implies {
            let column = #[trigger] columns[k];
            &&& forall|m: int| 0 <= m < column.len() ==> !((#[trigger] column[m]) is List)
            &&& optional ==> column == theirs[k]
            &&& !optional ==> forall|x: Value| #[trigger]
                theirs[k].contains(x) <==> column.contains(x) && !(x is Missing)
        } by {
            assert(values[k] == (says[k])(row));
            assert(is_flat(key_value(log, keys[k], row)));
            assert(keys[k].field is Some);
            lemma_column(log, keys[k], row);
        }
        lemma_keys_under(s, says, row, key, columns);
        if optional {
            assert(columns =~= theirs);
            if is_under(s, says, row, key) {
                let v = choose|v: Seq<Value>|
                    #![trigger product(columns).contains(v)]
                    product(columns).contains(v) && (s.missing is Drop ==> !lacks(v)) && as_keys(v)
                        == key;
                assert(has_values(log, keys, row, v));
            }
            if has_key(log, keys, row, key) {
                let v = choose|v: Seq<Value>| #[trigger]
                    has_values(log, keys, row, v) && as_keys(v) == key;
                assert(product(columns).contains(v));
            }
        } else {
            if is_under(s, says, row, key) {
                let v = choose|v: Seq<Value>|
                    #![trigger product(columns).contains(v)]
                    product(columns).contains(v) && (s.missing is Drop ==> !lacks(v)) && as_keys(v)
                        == key;
                lemma_product_has(columns, v);
                lemma_product_has(theirs, v);
                assert forall|k: int| 0 <= k < theirs.len() implies (#[trigger] theirs[k]).contains(
                    v[k],
                ) by {
                    assert(columns[k].contains(v[k]));
                    assert(!(v[k] is Missing));
                }
                assert(has_values(log, keys, row, v));
            }
            if has_key(log, keys, row, key) {
                let v = choose|v: Seq<Value>| #[trigger]
                    has_values(log, keys, row, v) && as_keys(v) == key;
                lemma_product_has(columns, v);
                lemma_product_has(theirs, v);
                assert forall|k: int| 0 <= k < columns.len() implies (
                #[trigger] columns[k]).contains(v[k]) && !(v[k] is Missing) by {
                    assert(theirs[k].contains(v[k]));
                }
                assert(!lacks(v));
                assert(product(columns).contains(v));
            }
        }
    }
}

/// A key that a step must have, and that is no `?`, has a value where the plan takes the
/// event.
pub(in crate::eql) proof fn lemma_needed(
    work: Work,
    w: World,
    q: Matched,
    n: int,
    by: By,
    row: Record,
    k: int,
)
    requires
        0 <= n < stages(q).len(),
        are_fields(q.by@, stages(q)),
        is_named(by.names@, keys_at(q.by@, stages(q)[n])),
        by.needed@ == needed_of(q.by@, stages(q), n),
        0 <= k < keys_at(q.by@, stages(q)[n]).len(),
        keys_at(q.by@, stages(q)[n])[k].field matches Some(field) && !field.optional,
        work.has_every(by)(w, row),
    ensures
        there(key_value(work.log_of(w), keys_at(q.by@, stages(q)[n])[k], row)),
{
    let terms = stages(q);
    let keys = keys_at(q.by@, terms[n]);
    assert(by.names@[k] is Some);
    assert(by.needed@[k]) by {
        if !terms[n].missing {
            assert(super::super::meaning::steps::is_required(q.by@, terms, k));
        }
    }
    assert(there(field_of(work.log_of(w), by.names@[k]->0@, row)));
}

/// The values that the node reads for a key, by those that the meaning has.
pub(in crate::eql) proof fn lemma_column(log: Log, key: Key, row: Record)
    requires
        key.field is Some,
        is_flat(key_value(log, key, row)),
    ensures
        ({
            let column = choices(key_value(log, key, row), ListKey::Each);
            let theirs = key_values(log, key, row);
            let optional = key.field->0.optional;
            &&& forall|m: int| 0 <= m < column.len() ==> !((#[trigger] column[m]) is List)
            &&& (optional || there(key_value(log, key, row))) ==> column == theirs
            &&& !optional ==> forall|x: Value| #[trigger]
                theirs.contains(x) <==> column.contains(x) && !(x is Missing)
        }),
{
    let value = key_value(log, key, row);
    let column = choices(value, ListKey::Each);
    let stays = |v: Value| there(v);
    let held = if there(value) {
        listed(one(value)).filter(stays)
    } else {
        Seq::empty()
    };
    reveal_with_fuel(one, 3);
    let empty = Seq::<Value>::empty();
    // What is held is the list of the values, and none where there is no value.
    let none = seq![Value::Missing];
    match value {
        Value::Missing => {
            assert(column =~= none);
        },
        Value::List(items) => {
            if items.len() == 0 {
                assert(items =~= empty);
                assert(column =~= none);
            } else {
                assert(value != Value::List(empty));
                if items.len() == 1 {
                    assert(!(items[0] is List) && !(items[0] is Missing));
                    assert(one(value) == items[0]);
                    let of = listed(one(value));
                    assert(of =~= seq![items[0]]);
                    lemma_all_stay(of, stays);
                    assert(column =~= seq![items[0]]);
                } else {
                    assert(one(value) == value);
                    assert forall|m: int| 0 <= m < items.len() implies stays(
                        #[trigger] items[m],
                    ) by {
                        assert(!(items[m] is List) && !(items[m] is Missing));
                    }
                    lemma_all_stay(items, stays);
                    assert(column =~= items) by {
                        assert forall|m: int| 0 <= m < items.len() implies #[trigger] column[m]
                            == items[m] by {
                            assert(!(items[m] is List));
                        }
                    }
                }
            }
        },
        _ => {
            assert(there(value));
            let of = listed(one(value));
            assert(of =~= seq![value]);
            lemma_all_stay(of, stays);
            assert(column =~= seq![value]);
        },
    }
    assert(held.len() > 0 ==> column == held);
    assert(held.len() == 0 ==> column == none);
    assert(there(value) ==> held.len() > 0);
    assert(forall|m: int|
        0 <= m < held.len() ==> !((#[trigger] held[m]) is Missing) && !(held[m] is List));
    assert forall|m: int| 0 <= m < column.len() implies !((#[trigger] column[m]) is List) by {
        if held.len() > 0 {
            assert(column[m] == held[m]);
        }
    }
    if !key.field->0.optional {
        assert(key_values(log, key, row) =~= held);
        assert forall|x: Value| #[trigger]
            held.contains(x) <==> column.contains(x) && !(x is Missing) by {
            if held.len() == 0 {
                if column.contains(x) {
                    let m = choose|m: int| 0 <= m < column.len() && column[m] == x;
                    assert(x == Value::Missing);
                }
            } else {
                if held.contains(x) {
                    let m = choose|m: int| 0 <= m < held.len() && held[m] == x;
                    assert(!(held[m] is Missing));
                }
            }
        }
    }
}

/// A filter that all pass leaves them all.
proof fn lemma_all_stay(of: Seq<Value>, stays: spec_fn(Value) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> stays(#[trigger] of[i]),
    ensures
        of.filter(stays) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies stays(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_all_stay(rest, stays);
        assert(stays(of[of.len() - 1]));
        assert(rest.push(of.last()) =~= of);
    }
}

/// A row without keys is read under the one key of no values.
proof fn lemma_no_keys(
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    row: Record,
    key: Seq<Joined>,
)
    requires
        says.len() == 0,
    ensures
        is_under(s, says, row, key) <==> as_keys(Seq::<Value>::empty()) == key,
{
    let by = KeyedBy { terms: Seq::empty(), missing: s.missing, list: s.list };
    let values = values_of(says, row);
    let none = Seq::<Value>::empty();
    let ways = product(values.map_values(|v: Value| choices(v, by.list)));
    assert(ways =~= seq![none]);
    assert(different_keys(ways) =~= seq![none]) by {
        assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
        reveal_with_fuel(different_keys, 2);
    }
    assert(!lacks(none));
    assert(seq![none].filter(|k: Seq<Value>| !lacks(k)) =~= seq![none]) by {
        reveal_with_fuel(Seq::filter, 2);
        assert(seq![none].drop_last() =~= Seq::<Seq<Value>>::empty());
    }
    let found = read_keys(s, says, row);
    assert(found =~= seq![Some(none)]);
    if as_keys(none) == key {
        assert(found[0] == Some(none));
    }
}

/// The keys that a row is read under, by the values that each term may have.
pub(in crate::eql) proof fn lemma_keys_under(
    s: SequenceOf,
    says: Seq<spec_fn(Record) -> Value>,
    row: Record,
    key: Seq<Joined>,
    columns: Seq<Seq<Value>>,
)
    requires
        columns == values_of(says, row).map_values(|v: Value| choices(v, s.list)),
        s.list is Each,
        s.missing is Same || s.missing is Drop,
        forall|k: int, m: int|
            0 <= k < columns.len() && 0 <= m < columns[k].len() ==> !((
            #[trigger] columns[k][m]) is List),
    ensures
        is_under(s, says, row, key) <==> exists|v: Seq<Value>|
            #![trigger product(columns).contains(v)]
            product(columns).contains(v) && (s.missing is Drop ==> !lacks(v)) && as_keys(v) == key,
{
    let ways = product(columns);
    let found = different_keys(ways);
    let stays = |k: Seq<Value>| !lacks(k);
    let some = |k: Seq<Value>| Some(k);
    let at = read_keys(s, says, row);
    let kept = if s.missing is Drop {
        found.filter(stays)
    } else {
        found
    };
    assert(at =~= kept.map_values(some));
    lemma_different(ways);
    if is_under(s, says, row, key) {
        let j = choose|j: int|
            0 <= j < at.len() && (#[trigger] at[j] matches Some(values) && as_keys(values) == key);
        let v = kept[j];
        assert(at[j] == Some(v));
        if s.missing is Drop {
            found.lemma_filter_pred(stays, j);
            found.lemma_filter_contains_rev(stays, v);
            assert(kept.contains(v));
        }
        assert(found.contains(v));
        let m = choose|m: int| 0 <= m < found.len() && found[m] == v;
        assert(ways.contains(found[m]));
        assert(product(columns).contains(v));
    }
    if exists|v: Seq<Value>|
        #![trigger product(columns).contains(v)]
        product(columns).contains(v) && (s.missing is Drop ==> !lacks(v)) && as_keys(v) == key {
        let v = choose|v: Seq<Value>|
            #![trigger product(columns).contains(v)]
            product(columns).contains(v) && (s.missing is Drop ==> !lacks(v)) && as_keys(v) == key;
        let a = choose|a: int| 0 <= a < ways.len() && ways[a] == v;
        assert(has_one(found, as_keys(ways[a])));
        let m = choose|m: int| 0 <= m < found.len() && as_keys(#[trigger] found[m]) == as_keys(v);
        let r = found[m];
        if s.missing is Drop {
            assert(ways.contains(found[m]));
            lemma_product_has(columns, r);
            lemma_product_has(columns, v);
            assert(!lacks(r)) by {
                if lacks(r) {
                    let i = choose|i: int| 0 <= i < r.len() && (#[trigger] r[i]) is Missing;
                    assert(columns[i].contains(r[i]));
                    assert(columns[i].contains(v[i]));
                    let a = choose|a: int| 0 <= a < columns[i].len() && columns[i][a] == v[i];
                    assert(!(columns[i][a] is List));
                    assert(as_keys(r).len() == r.len() && as_keys(v).len() == v.len());
                    assert(as_keys(r)[i] == joined_key(r[i]));
                    assert(as_keys(v)[i] == joined_key(v[i]));
                    assert(v[i] is Missing);
                }
            }
            found.lemma_filter_contains(stays, m);
            assert(kept.contains(r));
        } else {
            assert(kept[m] == r);
        }
        assert(kept.contains(r));
        let j = choose|j: int| 0 <= j < kept.len() && kept[j] == r;
        assert(at[j] == Some(r));
    }
}

/// Whether one of some keys is this one.
spec fn has_one(of: Seq<Seq<Value>>, key: Seq<Joined>) -> bool {
    exists|m: int| 0 <= m < of.len() && as_keys(#[trigger] of[m]) == key
}

/// The keys once each are of the given ones, and each given one is among them.
proof fn lemma_different(all: Seq<Seq<Value>>)
    ensures
        forall|i: int|
            0 <= i < different_keys(all).len() ==> all.contains(#[trigger] different_keys(all)[i]),
        forall|a: int|
            0 <= a < all.len() ==> has_one(different_keys(all), as_keys(#[trigger] all[a])),
    decreases all.len(),
{
    if all.len() > 0 {
        let rest = all.drop_last();
        lemma_different(rest);
        let before = different_keys(rest);
        let now = different_keys(all);
        let last = all.last();
        let seen = exists|i: int|
            0 <= i < before.len() && as_keys(#[trigger] before[i]) == as_keys(last);
        assert(now == if seen {
            before
        } else {
            before.push(last)
        });
        assert forall|i: int| 0 <= i < now.len() implies all.contains(#[trigger] now[i]) by {
            if i < before.len() {
                assert(now[i] == before[i]);
                assert(rest.contains(before[i]));
                let k = choose|k: int| 0 <= k < rest.len() && rest[k] == before[i];
                assert(all[k] == now[i]);
            } else {
                assert(all[all.len() - 1] == now[i]);
            }
        }
        assert forall|a: int| 0 <= a < all.len() implies has_one(
            now,
            as_keys(#[trigger] all[a]),
        ) by {
            if a < rest.len() {
                assert(all[a] == rest[a]);
                assert(has_one(before, as_keys(rest[a])));
                let m = choose|m: int|
                    0 <= m < before.len() && as_keys(#[trigger] before[m]) == as_keys(rest[a]);
                assert(now[m] == before[m]);
            } else if seen {
                let m = choose|m: int|
                    0 <= m < before.len() && as_keys(#[trigger] before[m]) == as_keys(last);
                assert(now[m] == before[m]);
            } else {
                assert(now[before.len() as int] == all[a]);
            }
        }
    }
}

/// What is in a list of lists is in one of them.
proof fn lemma_flatten_has(of: Seq<Seq<Seq<Value>>>, v: Seq<Value>)
    ensures
        of.flatten().contains(v) <==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).contains(v),
    decreases of.len(),
{
    if of.len() > 0 {
        let first = of.first();
        let rest = of.drop_first();
        lemma_flatten_has(rest, v);
        let flat = of.flatten();
        let tail = rest.flatten();
        assert(flat == first + tail);
        if flat.contains(v) {
            let m = choose|m: int| 0 <= m < flat.len() && flat[m] == v;
            if m < first.len() {
                assert(of[0].contains(v)) by {
                    assert(first[m] == v);
                }
            } else {
                assert(tail[m - first.len()] == v);
                assert(tail.contains(v));
                let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).contains(v);
                assert(of[i + 1] == rest[i]);
            }
        }
        if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).contains(v) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).contains(v);
            if i == 0 {
                let m = choose|m: int| 0 <= m < first.len() && first[m] == v;
                assert(flat[m] == v);
            } else {
                assert(rest[i - 1] == of[i]);
                assert(tail.contains(v));
                let m = choose|m: int| 0 <= m < tail.len() && tail[m] == v;
                assert(flat[first.len() + m] == v);
            }
        }
    }
}

/// The ways to take one value of each column are those with a value of each in its place.
proof fn lemma_product_has(columns: Seq<Seq<Value>>, v: Seq<Value>)
    ensures
        product(columns).contains(v) <==> v.len() == columns.len() && forall|i: int|
            0 <= i < columns.len() ==> (#[trigger] columns[i]).contains(v[i]),
    decreases columns.len(),
{
    if columns.len() == 0 {
        let none = Seq::<Value>::empty();
        assert(product(columns) =~= seq![none]);
        if product(columns).contains(v) {
            assert(v == none);
        }
        if v.len() == 0 {
            assert(v =~= none);
            assert(product(columns)[0] == v);
        }
    } else {
        let front = columns.drop_last();
        let last = columns.last();
        let fronts = product(front);
        let longer = |f: Seq<Value>| last.map_values(|x: Value| f.push(x));
        let lists = fronts.map_values(longer);
        assert(product(columns) == lists.flatten());
        lemma_flatten_has(lists, v);
        lemma_product_has(front, v.drop_last());
        if product(columns).contains(v) {
            let j = choose|j: int| 0 <= j < lists.len() && (#[trigger] lists[j]).contains(v);
            let of = lists[j];
            assert(of == longer(fronts[j]));
            let m = choose|m: int| 0 <= m < of.len() && of[m] == v;
            assert(v == fronts[j].push(last[m]));
            assert(v.drop_last() =~= fronts[j]);
            assert(fronts.contains(v.drop_last()));
            assert forall|i: int| 0 <= i < columns.len() implies (#[trigger] columns[i]).contains(
                v[i],
            ) by {
                if i < front.len() {
                    assert(front[i] == columns[i]);
                    assert(v.drop_last()[i] == v[i]);
                } else {
                    assert(last[m] == v[i]);
                }
            }
        }
        if v.len() == columns.len() && forall|i: int|
            0 <= i < columns.len() ==> (#[trigger] columns[i]).contains(v[i]) {
            assert forall|i: int| 0 <= i < front.len() implies (#[trigger] front[i]).contains(
                v.drop_last()[i],
            ) by {
                assert(front[i] == columns[i]);
            }
            assert(fronts.contains(v.drop_last()));
            let j = choose|j: int| 0 <= j < fronts.len() && fronts[j] == v.drop_last();
            assert(columns[columns.len() - 1].contains(v[columns.len() - 1]));
            let m = choose|m: int| 0 <= m < last.len() && last[m] == v.last();
            assert(v.drop_last().push(v.last()) =~= v);
            assert(lists[j] == longer(fronts[j]));
            assert(lists[j][m] == v);
            assert(lists[j].contains(v));
        }
    }
}

/// The rows of a table that are so are those picked at the places that are so.
pub(in crate::eql) proof fn lemma_picked(
    rows: Table,
    asks: spec_fn(Record) -> bool,
    holds: spec_fn(int) -> bool,
)
    requires
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] holds(i) == asks(rows[i].row),
    ensures
        kept(rows, asks) == picked(rows, holds),
    decreases rows.len(),
{
    reveal(Seq::filter);
    let places = Seq::new(rows.len(), |i: int| i);
    if rows.len() > 0 {
        let rest = rows.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] holds(i) == asks(
            rest[i].row,
        ) by {
            assert(rest[i] == rows[i]);
        }
        lemma_picked(rest, asks, holds);
        let before = Seq::new(rest.len(), |i: int| i);
        assert(places.drop_last() =~= before);
        let last = rows.len() - 1;
        assert(places.last() == last);
        assert(holds(last) == asks(rows[last].row));
        let found = before.filter(holds);
        assert forall|k: int| 0 <= k < found.len() implies rest[#[trigger] found[k]]
            == rows[found[k]] && 0 <= found[k] < rest.len() by {
            before.lemma_filter_contains_rev(holds, found[k]);
            assert(found.contains(found[k]));
        }
        assert(picked(rest, holds) =~= found.map_values(|i: int| rows[i]));
        assert(picked(rows, holds) =~= kept(rows, asks));
    } else {
        assert(places =~= Seq::<int>::empty());
        assert(picked(rows, holds) =~= kept(rows, asks));
    }
}

} // verus!
