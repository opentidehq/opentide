//! The four nodes of `array:append()` on an array held as fields: what each leaves of a
//! row, and that a row behind all four is the event that the stage states.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::staying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, over, own, texts, value_at, with};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_of, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, ELEMENTS};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::as_a_whole;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::parsed::but_for_array;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::array_append;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked as Rows, Event, nth, there};
#[cfg(verus_keep_ghost)]
use super::super::maps::{is_behind, last_of, lemma_then_holds, says_map, then_holds};
#[cfg(verus_keep_ghost)]
use super::appended::{at_place, lemma_appended, new_of, one_of};

verus! {

// ---- One node
/// A node that sets only columns of the module's own and drops none leaves what of a row
/// is not the module's own.
pub open spec fn keeps_visible(of: Seq<(String, Term)>, drop: Seq<Text>) -> bool {
    drop.len() == 0 && forall|k: int| 0 <= k < of.len() ==> own((#[trigger] of[k]).0@)
}

/// The rows behind a node are those before it, each with the columns that it sets and
/// drops, in the same order and number.
pub open spec fn stepped(
    before: Table,
    rows: Table,
    of: Seq<(String, Term)>,
    values: spec_fn(Record) -> Seq<Value>,
    drop: Seq<Text>,
) -> bool {
    &&& rows.len() == before.len()
    &&& forall|i: int|
        0 <= i < rows.len() ==> {
            &&& (#[trigger] rows[i]) == (Tuple { row: rows[i].row, ..before[i] })
            &&& is_behind(before[i].row, rows[i].row, of, values(before[i].row), None, drop)
            &&& keeps_visible(of, drop) ==> visible(rows[i].row) == visible(before[i].row)
        }
}

/// A `map` over a plan whose rows are `was` gives rows that are stepped from those.
pub proof fn lemma_map_step(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    of: Seq<(String, Term)>,
    drop: Seq<Text>,
    was: spec_fn(Ground, Table) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    good: spec_fn(Ground, Record) -> bool,
)
    requires
        table_of(input, names, was),
        forall|p: means::Plan| #[trigger] says_plan(j, p) ==> says_map(p, input, of, None, drop),
        forall|g: Ground, rows: Table, i: int| #[trigger]
            was(g, rows) && 0 <= i < rows.len() ==> good(g, (#[trigger] rows[i]).row),
        forall|g: Ground, row: Record| #[trigger] good(g, row) ==> values(g, row).len() == of.len(),
        forall|w: World, here: opentide_semantics::env::Scope, k: int|
            #![trigger worth(w, of[k].1, here, values(ground(w), here.row)[k])]
            has_plans(w, names) && good(ground(w), here.row) && 0 <= k < of.len() ==> worth(
                w,
                of[k].1,
                here,
                values(ground(w), here.row)[k],
            ),
    ensures
        table_of(
            j,
            names,
            |g: Ground, rows: Table|
                exists|before: Table| #[trigger]
                    was(g, before) && stepped(before, rows, of, |row: Record| values(g, row), drop),
        ),
{
    let last = |g: Ground, rows: Table|
        exists|before: Table| #[trigger]
            was(g, before) && stepped(before, rows, of, |row: Record| values(g, row), drop);
    assert forall|w: World, p: means::Plan, at: opentide_semantics::env::Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert(says_map(p, input, of, None, drop));
        if let means::Plan::Map { input: q, set, keep, drop: go } = p {
            lemma_table_of(w, input, *q, at.part(0), names, was);
            let rows = table(w, *q, at.part(0))->Ok_0;
            let now = |row: Record| values(g, row);
            let fine = |row: Record| good(g, row);
            assert forall|here: opentide_semantics::env::Scope, k: int|
                crate::told::rows::within(here, at) && fine(here.row) && 0 <= k
                    < set.len() implies #[trigger] crate::told::gives(
                w,
                set[k].1,
                here,
                now(here.row)[k],
            ) by {
                assert(worth(w, of[k].1, here, values(ground(w), here.row)[k]));
                assert(says_term(of[k].1.formal(), set[k].1));
            }
            lemma_map_on(w, p, at, now, fine);
            let to = |row: Record| set_on(row, set, keep, go, values(g, row));
            let out = rows.map_values(|x: Tuple| Tuple { row: to(x.row), ..x });
            assert(table(w, p, at)->Ok_0 =~= out);
            let columns = of.map_values(|one: (String, Term)| one.0@);
            assert forall|i: int| 0 <= i < rows.len() implies is_behind(
                rows[i].row,
                (#[trigger] out[i]).row,
                of,
                values(g, rows[i].row),
                None,
                drop,
            ) by {
                let row = rows[i].row;
                assert(good(g, row));
                assert forall|c: Text| #[trigger]
                    value_at(to(row), c) == then_holds(
                        row,
                        columns,
                        values(g, row),
                        None,
                        drop,
                        c,
                    ) by {
                    lemma_then_holds(row, set, columns, values(g, row), None, drop, c);
                }
            }
            if keeps_visible(of, drop) {
                assert forall|i: int| 0 <= i < rows.len() implies visible((#[trigger] out[i]).row)
                    == visible(rows[i].row) by {
                    let row = rows[i].row;
                    let given = Seq::new(set.len(), |k: int| (set[k].0, values(g, row)[k]));
                    assert forall|k: int| 0 <= k < given.len() implies own(
                        (#[trigger] given[k]).0,
                    ) by {
                        assert(set[k].0 == of[k].0@);
                    }
                    lemma_staying_all(row, keep, go);
                    lemma_visible_over(row, given);
                }
            }
            assert(stepped(rows, out, of, now, drop));
        }
    }
    reveal(table_of);
}

/// A `map` that drops nothing and keeps all keeps every column.
proof fn lemma_staying_all(row: Record, keep: Option<means::Naming>, drop: means::Naming)
    requires
        keep is None,
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        staying(row, keep, drop) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_staying_all(row.drop_last(), keep, drop);
        assert(!drop.names.contains(row.last().0));
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

/// Texts that tie are one.
proof fn lemma_tied(a: Text, b: Text)
    requires
        texts(a, b) is Tied,
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() > 0 && b.len() > 0 {
        assert(a[0] as int == b[0] as int);
        lemma_tied(a.skip(1), b.skip(1));
        assert(a =~= seq![a[0]] + a.skip(1));
        assert(b =~= seq![b[0]] + b.skip(1));
    } else {
        assert(a =~= b);
    }
}

/// A column of the module's own at the end of a row shows nothing.
proof fn lemma_visible_push(r: Record, name: Text, v: Value)
    requires
        own(name),
    ensures
        visible(r.push((name, v))) == visible(r),
{
    reveal(Seq::filter);
    assert(r.push((name, v)).drop_last() =~= r);
}

/// Setting a column of the module's own leaves what a row shows.
proof fn lemma_visible_with(r: Record, name: Text, v: Value)
    requires
        own(name),
    ensures
        visible(with(r, name, v)) == visible(r),
    decreases r.len(),
{
    reveal(Seq::filter);
    if r.len() == 0 {
        lemma_visible_push(r, name, v);
        assert(r.push((name, v)) =~= seq![(name, v)]);
    } else {
        let less = r.drop_last();
        assert(r =~= less.push(r.last()));
        match texts(r.last().0, name) {
            Order::Before => {
                lemma_visible_push(r, name, v);
            },
            Order::Tied => {
                lemma_tied(r.last().0, name);
                lemma_visible_push(less, name, v);
                lemma_visible_push(less, name, r.last().1);
                assert(less.push((name, r.last().1)) =~= r);
            },
            Order::After => {
                let made = with(less, name, v);
                lemma_visible_with(less, name, v);
                assert(made.push(r.last()).drop_last() =~= made);
            },
        }
    }
}

/// The same of several.
proof fn lemma_visible_over(r: Record, given: Record)
    requires
        forall|k: int| 0 <= k < given.len() ==> own((#[trigger] given[k]).0),
    ensures
        visible(over(r, given)) == visible(r),
    decreases given.len(),
{
    if given.len() > 0 {
        lemma_visible_over(r, given.drop_last());
        lemma_visible_with(over(r, given.drop_last()), given.last().0, given.last().1);
    }
}

// ---- What the first node counts
/// The first index from `from` on that the array has no element at, among those read;
/// one more than the last where there is none.
pub open spec fn first_from(x: Event, array: Text, from: nat) -> nat
    decreases 17 - from,
{
    if from > 16 {
        17
    } else if !there(x(nth(array, from))) {
        from
    } else {
        first_from(x, array, from + 1)
    }
}

/// What that says of the elements.
pub proof fn lemma_first_from(x: Event, array: Text, from: nat)
    requires
        from <= 17,
    ensures
        from <= first_from(x, array, from) <= 17,
        forall|i: nat|
            from <= i < first_from(x, array, from) ==> there(x(#[trigger] nth(array, i))),
        first_from(x, array, from) <= 16 ==> !there(x(nth(array, first_from(x, array, from)))),
    decreases 17 - from,
{
    if from <= 16 && there(x(nth(array, from))) {
        lemma_first_from(x, array, from + 1);
    }
}

// ---- What the third node sets
/// What the second node holds: LogScale's answer for an array with more elements than are
/// read, else the new values.
pub open spec fn held(n: nat, new: Seq<Value>, answer: Value) -> Value {
    if n == 17 {
        answer
    } else {
        Value::List(new)
    }
}

/// What the third node leaves at place `k`.
pub open spec fn placed(
    x: Event,
    array: Text,
    n: nat,
    new: Seq<Value>,
    answer: Value,
    k: nat,
) -> Value {
    if n == 17 {
        get(answer, Value::Int(k as int))
    } else if n <= k < n + new.len() {
        get(Value::List(new), Value::Int(k - n))
    } else {
        x(nth(array, k))
    }
}

/// An element of a list and of an answer, which is one string.
proof fn lemma_items(new: Seq<Value>, answer: Value, i: int, k: int)
    requires
        0 <= i < new.len() <= i64::MAX,
        0 <= k <= i64::MAX,
        !(answer is List),
        !(answer is Map),
    ensures
        get(Value::List(new), Value::Int(i)) == new[i],
        get(answer, Value::Int(k)) == opentide_semantics::value::one(get(answer, Value::Int(k))),
{
    reveal_with_fuel(opentide_semantics::value::one, 3);
    assert(opentide_semantics::value::one(Value::Int(i)) == Value::Int(i));
    assert(opentide_semantics::value::one(Value::Int(k)) == Value::Int(k));
    assert(opentide_semantics::value::listed(answer) =~= seq![answer]);
}

/// An event whose places are set so, and whose other fields stay, is the one that
/// `array:append()` states of it.
pub proof fn lemma_append_event(
    q: Rows,
    x: Event,
    y: Event,
    array: Text,
    values: Seq<spec_fn(Event) -> Value>,
    answer: Value,
    reach: nat,
)
    requires
        !(answer is List),
        !(answer is Map),
        ELEMENTS + values.len() <= reach <= i64::MAX,
        forall|k: nat|
            k < reach ==> y(#[trigger] nth(array, k)) == placed(
                x,
                array,
                first_from(x, array, 0),
                new_of(x, values),
                answer,
                k,
            ),
        forall|name: Text| !one_of(array, reach, name) ==> #[trigger] y(name) == x(name),
    ensures
        first_from(x, array, 0) == 17 ==> as_a_whole(x, y, array, answer) && (forall|i: nat|
            i <= ELEMENTS ==> there(x(#[trigger] nth(array, i)))),
        first_from(x, array, 0) < 17 ==> array_append(q, x, array, values, y) && !there(
            x(nth(array, first_from(x, array, 0))),
        ),
{
    let n = first_from(x, array, 0);
    let new = new_of(x, values);
    lemma_first_from(x, array, 0);
    assert(new.len() <= values.len()) by {
        values.map_values(|v: spec_fn(Event) -> Value| v(x)).lemma_filter_len(|v: Value| there(v));
    }
    if n == 17 {
        assert(but_for_array(x, y, array)) by {
            assert forall|name: Text|
                name.len() > 0 && !(exists|i: nat|
                    name == #[trigger] nth(array, i)) implies #[trigger] y(name) == x(name) by {
                assert(!one_of(array, reach, name));
            }
        }
        assert forall|k: nat| k < ELEMENTS implies y(#[trigger] nth(array, k))
            == opentide_semantics::value::one(get(answer, Value::Int(k as int))) by {
            lemma_items(seq![answer], answer, 0, k as int);
        }
    } else {
        assert forall|k: nat| k < reach implies y(#[trigger] nth(array, k)) == at_place(
            x,
            array,
            n,
            new,
            k,
        ) by {
            if n <= k < n + new.len() {
                lemma_items(new, answer, k - n, 0);
            }
        }
        assert forall|i: nat| i < n implies there(x(#[trigger] nth(array, i))) by {}
        lemma_appended(q, x, y, array, values, n, reach);
    }
}

} // verus!
