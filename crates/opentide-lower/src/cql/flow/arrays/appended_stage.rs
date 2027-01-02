//! A row behind the four nodes of `array:append()` is the event that the stage states.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, lemma_table_less, table_of};

#[cfg(verus_keep_ghost)]
use super::super::super::held::numeral;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Asked, ELEMENTS, Layout, arg_value, column_of, event_args, field, form_args, list_column,
    unsaid_value,
};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{append_does, longer_than_read};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, nth, there};
#[cfg(verus_keep_ghost)]
use super::super::columns::{
    can_set, lemma_columns_apart, lemma_field_settled, lemma_lists, lemma_own_columns, lemma_reads,
    no_dot, settled,
};
#[cfg(verus_keep_ghost)]
use super::super::layouts::{
    columns_of, lemma_fields_set, lemma_last, lemma_last_name, of_the_event, sets, sets_in,
    with_all,
};
#[cfg(verus_keep_ghost)]
use super::super::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::super::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::super::sort_nodes::same_columns;
#[cfg(verus_keep_ghost)]
use super::super::{
    May, Shape, alike, all_alike, arranged, asked, behind, changes, each_by, event_of, events, fit,
    flows, in_turn, sits, sound,
};
#[cfg(verus_keep_ghost)]
use super::appended::{lemma_places_apart, new_of, one_of};
#[cfg(verus_keep_ghost)]
use super::appended_nodes::{first_from, held, lemma_append_event, lemma_first_from, placed};

verus! {

/// The column of the first node.
pub open spec fn first_col() -> Text {
    "$first"@
}

/// The column of the second.
pub open spec fn written_col() -> Text {
    "$written"@
}

/// The event that is asked about.
pub open spec fn of_asked(q: Asked) -> Event {
    |name: Text|
        if name.len() == 0 {
            Value::Map(q.row)
        } else {
            field(q, name)
        }
}

/// What the first node sets.
pub open spec fn count_says(q: Asked, array: Text) -> Value {
    Value::Int(first_from(of_asked(q), array, 0) as int)
}

/// What the second node sets.
pub open spec fn held_says(q: Asked, new: Seq<Value>, answer: Value) -> Value {
    if value_at(q.row, first_col()) == Value::Int(17) {
        answer
    } else {
        Value::List(new)
    }
}

/// What the third node makes of the count, the values held and the element there was.
pub open spec fn set_value(first: Value, written: Value, old: Value, k: nat) -> Value {
    if first == Value::Int(17) {
        get(written, Value::Int(k as int))
    } else if first matches Value::Int(n) && n <= k && k - n < listed(written).len() {
        get(written, Value::Int(k - first->Int_0))
    } else {
        old
    }
}

/// What the third node sets a place to.
pub open spec fn place_says(q: Asked, array: Text, k: nat) -> Value {
    set_value(
        value_at(q.row, first_col()),
        value_at(q.row, written_col()),
        field(q, nth(array, k)),
        k,
    )
}

/// The values of `array:append()` that are there.
pub open spec fn new_values(q: Asked, args: Seq<Arg>, depth: nat) -> Seq<Value> {
    args.map_values(|v: Arg| arg_value(q, v, depth)).filter(|v: Value| there(v))
}

/// Whether the new values read only what the fields of a row read.
pub(in crate::cql) open spec fn same_new(
    query: Text,
    cols: Layout,
    args: Seq<Arg>,
    depth: nat,
) -> bool {
    forall|g: Ground, row: Record, new: Record|
        #![trigger new_values(asked(g, query, cols, new), args, depth), sound(g, query, cols, row)]
        sound(g, query, cols, row) && sound(g, query, cols, new) && same_columns(row, new)
            ==> new_values(asked(g, query, cols, new), args, depth) == new_values(
            asked(g, query, cols, row),
            args,
            depth,
        )
}

/// The fields that the third node sets.
pub open spec fn places(array: Text, reach: nat) -> Seq<(Text, bool)> {
    Seq::new(reach, |k: int| (nth(array, k as nat), false))
}

/// A name of an element is not empty.
proof fn lemma_named(array: Text, k: nat)
    ensures
        nth(array, k).len() > 0,
{
}

/// A column of the module's own with no dot is what stands in it.
proof fn lemma_own_reads(g: Ground, query: Text, cols: Layout, row: Record, c: Text)
    requires
        sound(g, query, cols, row) || forall|c: Text|
            !own(c) ==> super::super::flat(#[trigger] value_at(row, c)),
        c == first_col() || c == written_col(),
    ensures
        own(c),
        !of_the_event(c),
        c != "$event"@,
{
    reveal_strlit("$first");
    reveal_strlit("$written");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$event");
    assert(first_col()[1] == 'f' && written_col()[1] == 'w');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && "$event"@[1] == 'e');
}

/// A box of a row is asked the same of one that differs from it only in columns of the
/// module's own that none of the event's are.
proof fn lemma_unsaid_stays(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    at: ByteSpan,
)
    requires
        sound(g, query, cols, row),
        cols.around.len() == 0,
        visible(new) == visible(row),
        same_columns(row, new),
        value_at(new, "$event"@) == value_at(row, "$event"@),
        forall|c: Text| !own(c) ==> super::super::flat(#[trigger] value_at(new, c)),
    ensures
        unsaid_value(asked(g, query, cols, new), "array:append"@, at) == unsaid_value(
            asked(g, query, cols, row),
            "array:append"@,
            at,
        ),
{
    lemma_own_columns();
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$event");
    assert(no_dot("$event"@) && own("$event"@));
    let (q, p) = (asked(g, query, cols, row), asked(g, query, cols, new));
    lemma_reads(g, query, cols, row, "$time"@);
    lemma_reads(g, query, cols, new, "$time"@);
    lemma_reads(g, query, cols, row, "$arrived"@);
    lemma_reads(g, query, cols, new, "$arrived"@);
    lemma_reads(g, query, cols, row, "$id"@);
    lemma_reads(g, query, cols, new, "$id"@);
    lemma_reads(g, query, cols, row, "$event"@);
    lemma_reads(g, query, cols, new, "$event"@);
    assert(of_the_event("$time"@) && of_the_event("$arrived"@) && of_the_event("$id"@));
    assert(value_at(new, "$time"@) == value_at(row, "$time"@));
    assert(value_at(new, "$arrived"@) == value_at(row, "$arrived"@));
    assert(value_at(new, "$id"@) == value_at(row, "$id"@));
    assert(event_args(p) =~= event_args(q));
    assert(q.cols.around.map_values(|name: Text| field(q, name)) =~= p.cols.around.map_values(
        |name: Text| field(p, name),
    ));
    reveal(form_args);
    assert(form_args(p, at) =~= form_args(q, at));
}

/// A row that differs from one of the flow in one column of the module's own is a row of
/// it, and every field reads the same of it.
pub(in crate::cql) proof fn lemma_own_column(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    column: Text,
)
    requires
        sound(g, query, cols, row),
        column == first_col() || column == written_col(),
        forall|c: Text| c != column ==> value_at(new, c) == #[trigger] value_at(row, c),
    ensures
        same_columns(row, new),
        sound(g, query, cols, new),
        value_at(new, "$event"@) == value_at(row, "$event"@),
        forall|name: Text|
            name.len() > 0 ==> field(asked(g, query, cols, new), name) == #[trigger] field(
                asked(g, query, cols, row),
                name,
            ),
{
    lemma_own_reads(g, query, cols, row, column);
    assert(same_columns(row, new)) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c)
            == value_at(row, c) by {
            assert(c != column);
        }
    }
    let to = Seq::<(Text, bool)>::empty();
    let none = Seq::<Value>::empty();
    assert(columns_of(to) =~= Seq::<Text>::empty());
    assert(sets(row, new, to, none));
    lemma_fields_set(g, query, cols, row, new, to, none);
    assert(sets_in(cols, to) == cols);
    assert forall|name: Text| name.len() > 0 implies field(asked(g, query, cols, new), name)
        == #[trigger] field(asked(g, query, cols, row), name) by {
        let was = event_of(g, query, cols, row);
        let is = event_of(g, query, cols, new);
        assert(is(name) == with_all(was, to, none)(name));
    }
}

/// An element that is no column of a list holds one string.
proof fn lemma_place_settled(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    array: Text,
    n: nat,
    new: Seq<Value>,
    answer: Value,
    k: nat,
)
    requires
        sound(g, query, cols, row),
        forall|i: int| 0 <= i < new.len() ==> one_string(#[trigger] new[i]),
        one_string(answer),
    ensures
        ({
            let v = placed(event_of(g, query, cols, row), array, n, new, answer, k);
            settled(v) && one_string(v)
        }),
{
    lemma_named(array, k);
    lemma_field_settled(g, query, cols, row, nth(array, k));
    let q = asked(g, query, cols, row);
    assert(super::super::super::seen::sound(q));
    super::super::super::columns::lemma_field_one_string(q, nth(array, k));
    let v = placed(event_of(g, query, cols, row), array, n, new, answer, k);
    assert(one_string(v)) by {
        if n == 17 {
            assert(listed(answer) =~= seq![answer]);
            reveal_with_fuel(opentide_semantics::value::one, 2);
        } else if n <= k < n + new.len() {
            reveal_with_fuel(opentide_semantics::value::one, 2);
            if 0 <= k - n < new.len() {
                assert(one_string(new[k - n]));
            }
        }
    }
    reveal_with_fuel(opentide_semantics::value::one, 2);
}

/// A row behind the four nodes is one of the flow that the third node leaves, and its
/// event is what the stage makes of the event before.
#[verifier::spinoff_prover]
pub(in crate::cql) proof fn lemma_append_row(
    g: Ground,
    query: Text,
    cols: Layout,
    row0: Record,
    row1: Record,
    row2: Record,
    row3: Record,
    row4: Record,
    array: Text,
    args: Seq<Arg>,
    depth: nat,
    at: ByteSpan,
    reach: nat,
)
    requires
        sound(g, query, cols, row0),
        cols.around.len() == 0,
        !cols.lists.contains(list_column(array)),
        ELEMENTS + args.len() <= reach <= i64::MAX,
        forall|k: nat| k < reach ==> can_set(cols, #[trigger] nth(array, k)),
        same_new(query, cols, args, depth),
        forall|i: int|
            0 <= i < new_values(asked(g, query, cols, row0), args, depth).len() ==> one_string(
                #[trigger] new_values(asked(g, query, cols, row0), args, depth)[i],
            ),
        one_string(unsaid_value(asked(g, query, cols, row0), "array:append"@, at)),
        // The first node.
        forall|c: Text| #[trigger]
            value_at(row1, c) == if c == first_col() {
                count_says(asked(g, query, cols, row0), array)
            } else {
                value_at(row0, c)
            },
        visible(row1) == visible(row0),
        // The second.
        forall|c: Text| #[trigger]
            value_at(row2, c) == if c == written_col() {
                held_says(
                    asked(g, query, cols, row1),
                    new_values(asked(g, query, cols, row1), args, depth),
                    unsaid_value(asked(g, query, cols, row1), "array:append"@, at),
                )
            } else {
                value_at(row1, c)
            },
        // The third.
        sets(
            row2,
            row3,
            places(array, reach),
            Seq::new(reach, |k: int| place_says(asked(g, query, cols, row2), array, k as nat)),
        ),
        forall|c: Text|
            own(c) && !of_the_event(c) ==> #[trigger] value_at(row3, c) == value_at(row2, c),
        // The fourth.
        forall|c: Text| #[trigger]
            value_at(row4, c) == if c == first_col() || c == written_col() {
                Value::Missing
            } else {
                value_at(row3, c)
            },
    ensures
        sound(g, query, sets_in(cols, places(array, reach)), row4),
        exists|made: Event| #[trigger]
            append_does(query, cols, depth, array, args, at)(
                g,
                event_of(g, query, cols, row0),
                made,
            ) && alike(made, event_of(g, query, sets_in(cols, places(array, reach)), row4)),
{
    let q0 = asked(g, query, cols, row0);
    let q1 = asked(g, query, cols, row1);
    let q2 = asked(g, query, cols, row2);
    let x = event_of(g, query, cols, row0);
    let n = first_from(x, array, 0);
    let new = new_values(q0, args, depth);
    let answer = unsaid_value(q0, "array:append"@, at);
    let to = places(array, reach);
    lemma_own_reads(g, query, cols, row0, first_col());
    lemma_own_reads(g, query, cols, row0, written_col());
    lemma_first_from(x, array, 0);
    reveal_strlit("$first");
    reveal_strlit("$written");
    assert(first_col().len() != written_col().len());
    lemma_own_column(g, query, cols, row0, row1, first_col());
    lemma_own_column(g, query, cols, row1, row2, written_col());
    // What is asked of the later rows is what is asked of the first.
    assert(of_asked(q0) =~= x) by {
        assert forall|name: Text| #[trigger] of_asked(q0)(name) == x(name) by {}
    }
    assert(value_at(row1, first_col()) == Value::Int(n as int));
    assert(new_values(q1, args, depth) == new);
    lemma_unsaid_stays(g, query, cols, row0, row1, at);
    assert(value_at(row2, written_col()) == held(n, new, answer));
    assert(value_at(row2, first_col()) == Value::Int(n as int));
    let values = Seq::new(reach, |k: int| placed(x, array, n, new, answer, k as nat));
    let given = Seq::new(reach, |k: int| place_says(q2, array, k as nat));
    assert(given =~= values) by {
        assert forall|k: int| 0 <= k < reach implies #[trigger] given[k] == values[k] by {
            lemma_named(array, k as nat);
            assert(field(q2, nth(array, k as nat)) == field(q1, nth(array, k as nat)));
            assert(field(q1, nth(array, k as nat)) == field(q0, nth(array, k as nat)));
            if n != 17 {
                assert(listed(Value::List(new)) == new);
            }
        }
    }
    // The row behind the last node has the places set and nothing else of the event's changed.
    assert(sets(row0, row4, to, values)) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(row4, c) == {
            let i = last_of(columns_of(to), c);
            if i >= 0 {
                values[i]
            } else {
                value_at(row0, c)
            }
        } by {
            lemma_last(columns_of(to), c);
            assert(c != first_col() && c != written_col());
            assert(value_at(row2, c) == value_at(row1, c));
            assert(value_at(row1, c) == value_at(row0, c));
        }
    }
    assert forall|i: int| 0 <= i < to.len() implies can_set(cols, (#[trigger] to[i]).0) && settled(
        values[i],
    ) && one_string(values[i]) && (to[i].1 ==> numeral(values[i]) || values[i] is Missing) by {
        lemma_place_settled(g, query, cols, row0, array, n, new, answer, i as nat);
        assert(can_set(cols, nth(array, i as nat)));
    }
    lemma_fields_set(g, query, cols, row0, row4, to, values);
    let y = with_all(x, to, values);
    assert forall|k: nat| k < reach implies y(#[trigger] nth(array, k)) == placed(
        x,
        array,
        n,
        new,
        answer,
        k,
    ) by {
        lemma_last_name(to, nth(array, k));
        assert(to[k as int].0 == nth(array, k));
        let i = last_of(columns_of(to), column_of(nth(array, k)));
        assert(i >= 0);
        assert(to[i].0 == nth(array, i as nat));
        lemma_places_apart(array, i as nat, k);
    }
    assert forall|name: Text| !one_of(array, reach, name) implies #[trigger] y(name) == x(name) by {
        lemma_last_name(to, name);
        let i = last_of(columns_of(to), column_of(name));
        if i >= 0 {
            assert(to[i].0 == nth(array, i as nat));
        }
    }
    let of = args.map_values(|v: Arg| |e: Event| arg_value(q0, v, depth));
    assert(new_of(x, of) == new) by {
        assert(of.map_values(|v: spec_fn(Event) -> Value| v(x)) =~= args.map_values(
            |v: Arg| arg_value(q0, v, depth),
        ));
    }
    lemma_append_event(rows_asked(g), x, y, array, of, answer, reach);
    assert(longer_than_read(cols, x, array, array) <==> n == 17) by {
        if longer_than_read(cols, x, array, array) && n <= 16 {
            assert(there(x(nth(array, n))));
        }
    }
    assert(super::super::is_row(g, q0, x));
    assert(super::super::super::stages::parsed::row_asked(g, query, cols, x, q0));
    assert(append_does(query, cols, depth, array, args, at)(g, x, y));
}

/// The rows behind some nodes are those before them, one for one, each as `rel` has it.
pub open spec fn one_for_one(
    g: Ground,
    before: Table,
    rows: Table,
    rel: spec_fn(Ground, Record, Record) -> bool,
) -> bool {
    rows.len() == before.len() && forall|i: int|
        0 <= i < rows.len() ==> rel(g, before[i].row, (#[trigger] rows[i]).row)
}

/// Nodes that give one row for each row of a flow, each the event that `does` states of the
/// one before, and with the same in the columns that the order reads, are that stage.
pub proof fn lemma_rows_flow(
    j: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    does: spec_fn(Ground, Event, Event) -> bool,
    rel: spec_fn(Ground, Record, Record) -> bool,
    keys: Seq<Text>,
)
    requires
        table_of(
            j,
            names,
            |g: Ground, rows: Table|
                exists|before: Table| #[trigger]
                    sits(g, s, may, before) && one_for_one(g, before, rows, rel),
        ),
        t.by == s.by,
        t.query == s.query,
        heeds(s.by, keys),
        forall|g: Ground, a: Record, b: Record|
            #![trigger rel(g, a, b)]
            fit(g, s, a) && rel(g, a, b) ==> {
                &&& fit(g, t, b)
                &&& changes(
                    g,
                    does,
                    event_of(g, s.query, s.cols, a),
                    event_of(g, t.query, t.cols, b),
                )
                &&& forall|c: Text| #[trigger] keys.contains(c) ==> value_at(b, c) == value_at(a, c)
            },
    ensures
        flows(j, names, t, behind(may, each_by(does))),
{
    let stage = each_by(does);
    let first = |g: Ground, rows: Table|
        exists|before: Table| #[trigger]
            sits(g, s, may, before) && one_for_one(g, before, rows, rel);
    let last = |g: Ground, rows: Table| sits(g, t, behind(may, stage), rows);
    assert forall|g: Ground, out: Table| #[trigger] first(g, out) implies last(g, out) by {
        let rows = choose|before: Table| #[trigger]
            sits(g, s, may, before) && one_for_one(g, before, out, rel);
        let (old, new) = (events(g, s, rows), events(g, t, out));
        assert forall|i: int| 0 <= i < rows.len() implies {
            &&& fit(g, t, (#[trigger] out[i]).row)
            &&& changes(g, does, old[i], new[i])
            &&& forall|c: Text| #[trigger]
                keys.contains(c) ==> value_at(out[i].row, c) == value_at(rows[i].row, c)
        } by {
            assert(fit(g, s, rows[i].row));
            assert(rel(g, rows[i].row, out[i].row));
        }
        assert forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < rows.len() implies #[trigger] (t.by)(
            g,
            out[i].row,
            out[k].row,
        ) == (s.by)(g, rows[i].row, rows[k].row) by {
            assert(fit(g, t, out[i].row) && fit(g, t, out[k].row));
        }
        assert forall|order: Seq<int>| #[trigger] in_turn(g, t.by, out, order) implies behind(
            may,
            stage,
        )(g, arranged(new, order)) by {
            assert forall|i: int, k: int| 0 <= i < k < order.len() implies (s.by)(
                g,
                rows[#[trigger] order[i]].row,
                rows[#[trigger] order[k]].row,
            ) by {
                assert(0 <= order[i] < rows.len() && 0 <= order[k] < rows.len());
                assert((t.by)(g, out[order[i]].row, out[order[k]].row));
            }
            let (before, after) = (arranged(old, order), arranged(new, order));
            assert(in_turn(g, s.by, rows, order));
            assert(may(g, before));
            let made = Seq::new(
                before.len(),
                |i: int| choose|e: Event| #[trigger] does(g, before[i], e) && alike(e, after[i]),
            );
            assert forall|i: int| 0 <= i < before.len() implies does(
                g,
                before[i],
                #[trigger] made[i],
            ) && alike(made[i], after[i]) by {
                assert(0 <= order[i] < rows.len());
                assert(changes(g, does, old[order[i]], new[order[i]]));
            }
            assert(may(g, before) && stage(g, before, made) && all_alike(made, after));
        }
        let was = choose|order: Seq<int>| #[trigger] in_turn(g, s.by, rows, order);
        assert(in_turn(g, t.by, out, was)) by {
            assert forall|i: int, k: int| 0 <= i < k < was.len() implies (t.by)(
                g,
                out[#[trigger] was[i]].row,
                out[#[trigger] was[k]].row,
            ) by {
                assert(0 <= was[i] < rows.len() && 0 <= was[k] < rows.len());
            }
        }
    }
    lemma_table_less(j, names, first, last);
}

} // verus!
