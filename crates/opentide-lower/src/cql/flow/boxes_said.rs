//! What the events behind a box hold, and that a plan without the box does not meet it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Reply};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{admits, may_answer, must_agree, nowhere};
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_over;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, added, columns_of, present_rows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, holds, listed, one, over, own, place, value_at,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::BoxRows;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Layout, column_of};
#[cfg(verus_keep_ghost)]
use super::super::seen::{answering, estimates_counts, lemma_answering};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::boxes::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::boxes::{lemma_place_of, lemma_set_all, stored_as, unknown_of, unnumbered};
#[cfg(verus_keep_ghost)]
use super::columns::{can_set, lemma_own_columns};
#[cfg(verus_keep_ghost)]
use super::layouts::{array_of, lemma_seen, sets_in};
#[cfg(verus_keep_ghost)]
use super::{a_row, alike, answers_rows, event_of, logged_fields, sound, text_files, vendors};

verus! {

/// What a box made of an event it makes of one that has the same in every field.
pub proof fn lemma_says_alike(
    g: Ground,
    name: Text,
    fields: Option<Set<Text>>,
    x: Event,
    z: Event,
    y: Event,
)
    requires
        alike(z, x),
    ensures
        row_says(name, fields)(g, x, y) ==> row_says(name, fields)(g, z, y),
        kept_says(name, fields)(g, x, y) ==> kept_says(name, fields)(g, z, y),
{
    assert(but_for(x, y, fields) ==> but_for(z, y, fields)) by {
        if but_for(x, y, fields) {
            if let Some(of) = fields {
                assert forall|f: Text| f.len() > 0 && !of.contains(f) implies #[trigger] y(f) == z(
                    f,
                ) by {
                    assert(z(f) == x(f));
                }
            }
        }
    }
    assert forall|v: Value| written_from(v, fields, x, y) implies #[trigger] written_from(
        v,
        fields,
        z,
        y,
    ) by {
        if fields is None {
            assert forall|f: Text|
                plain(f) && !holds(columns_of(v), column_of(f)) implies #[trigger] y(f) == z(f) by {
                assert(z(f) == x(f));
            }
        }
    }
}

/// A row made of one row of an answer holds, in each plain field, what that has: its
/// column is read, whatever columns the pipeline has made, once the rows are no longer
/// those of the search.
pub proof fn lemma_answer_read(g: Ground, query: Text, cols: Layout, r: Value)
    requires
        a_row(columns_of(r)),
        sound(g, query, cols, columns_of(r)),
        cols.changed,
        forall|name: Text| #[trigger]
            cols.lists.contains(column_of(name)) ==> name.len() > 0 && name.last() == ']',
    ensures
        all_from(r, None, event_of(g, query, cols, columns_of(r))),
{
    let row = columns_of(r);
    let y = event_of(g, query, cols, row);
    lemma_seen(g, query, cols, row);
    assert forall|f: Text| plain(f) implies {
        ||| #[trigger] y(f) == answer_of(r, f)
        ||| f == "@timestamp"@ && y(f) is Missing
    } by {
        lemma_plain_value(row, column_of(f));
        assert(!cols.lists.contains(column_of(f)));
        if !cols.made.contains(column_of(f)) && f == "@timestamp"@ && !cols.no_time {
            lemma_no_time(row);
        }
    }
}

/// What a column of a row of LogScale's holds is one string, or nothing.
pub proof fn lemma_plain_value(r: Record, name: Text)
    requires
        a_row(r),
    ensures
        one(value_at(r, name)) == value_at(r, name),
{
    if holds(r, name) {
        lemma_place_of(r, name);
    }
}

/// A row of LogScale's has no time of the module's.
proof fn lemma_no_time(r: Record)
    requires
        a_row(r),
    ensures
        value_at(r, "$time"@) is Missing,
{
    lemma_own_columns();
    reveal_strlit("$time");
    assert(opentide_semantics::value::own("$time"@));
    if holds(r, "$time"@) {
        lemma_place_of(r, "$time"@);
    }
}

// ---- A row that is written for one event
/// A row that has what an answer has under the columns a box names holds it in those
/// fields.
pub proof fn lemma_named_written(
    g: Ground,
    query: Text,
    cols: Layout,
    after: Layout,
    row: Record,
    v: Value,
    fields: Seq<Text>,
)
    requires
        answers_rows(v),
        forall|i: int| 0 <= i < fields.len() ==> can_set(cols, #[trigger] fields[i]),
        after == sets_in(cols, unnumbered(fields)),
        sound(g, query, after, over(row, added(v, Some(stored_as(fields))))),
    ensures
        written_from(
            v,
            Some(fields.to_set()),
            event_of(g, query, cols, row),
            event_of(g, query, after, over(row, added(v, Some(stored_as(fields))))),
        ),
{
    let names = Some(stored_as(fields));
    let new = over(row, added(v, names));
    let y = event_of(g, query, after, new);
    lemma_set_all(cols, fields);
    lemma_seen(g, query, after, new);
    assert forall|f: Text| f.len() > 0 && fields.to_set().contains(f) implies #[trigger] y(f)
        == answer_of(v, f) by {
        let c = column_of(f);
        let i = choose|i: int| 0 <= i < fields.len() && fields[i] == f;
        assert(can_set(cols, fields[i]));
        assert(stored_as(fields)[i] == c);
        assert(stored_as(fields).contains(c));
        lemma_named_value(v, stored_as(fields), c);
        lemma_over(row, added(v, names), c);
        lemma_answer_value(v, c);
        assert(value_at(new, c) == answer_of(v, f));
        assert(array_of(after, f) is None);
        assert(!after.lists.contains(c));
        assert(after.made.contains(c));
    }
}

/// A row that has what an answer has, whatever its columns are, holds it in the fields
/// that are read from those, and what it held in those the answer lacks.
pub proof fn lemma_unnamed_written(
    g: Ground,
    query: Text,
    cols: Layout,
    after: Layout,
    row: Record,
    v: Value,
)
    requires
        answers_rows(v),
        after == unknown_of(cols),
        sound(g, query, cols, row),
        sound(g, query, after, over(row, added(v, None))),
        forall|name: Text| #[trigger]
            cols.lists.contains(column_of(name)) ==> name.len() > 0 && name.last() == ']',
    ensures
        written_from(
            v,
            None,
            event_of(g, query, cols, row),
            event_of(g, query, after, over(row, added(v, None))),
        ),
{
    let new = over(row, added(v, None));
    let (x, y) = (event_of(g, query, cols, row), event_of(g, query, after, new));
    lemma_seen(g, query, cols, row);
    lemma_seen(g, query, after, new);
    assert forall|f: Text|
        #![trigger y(f)]
        {
            &&& plain(f) && !holds(columns_of(v), column_of(f)) ==> y(f) == x(f)
            &&& read_as_column(f) && holds(columns_of(v), column_of(f)) ==> y(f) == answer_of(v, f)
        } by {
        let c = column_of(f);
        if plain(f) {
            assert(array_of(after, f) is None && array_of(cols, f) is None);
            assert(!cols.lists.contains(c) && !after.lists.contains(c));
            lemma_over(row, added(v, None), c);
            if !holds(columns_of(v), c) {
                assert(value_at(new, c) == value_at(row, c));
                lemma_own_kept(row, v, "$time"@);
                lemma_own_kept(row, v, "$arrived"@);
                lemma_own_kept(row, v, "$id"@);
                assert(y(f) == x(f));
            } else if read_as_column(f) {
                assert(value_at(new, c) == answer_of(v, f));
                lemma_answer_value(v, c);
                assert(y(f) == answer_of(v, f));
            }
        }
    }
}

/// What a column of an answer holds is one string, or nothing.
proof fn lemma_answer_value(v: Value, name: Text)
    requires
        answers_rows(v),
    ensures
        one(value_at(columns_of(v), name)) == value_at(columns_of(v), name),
{
    if let Value::Map(r) = one(v) {
        lemma_plain_value(r, name);
    }
}

/// An answer has no column of the module's own.
proof fn lemma_own_kept(row: Record, v: Value, name: Text)
    requires
        answers_rows(v),
        name == "$time"@ || name == "$arrived"@ || name == "$id"@,
    ensures
        value_at(over(row, added(v, None)), name) == value_at(row, name),
{
    lemma_over(row, added(v, None), name);
    lemma_own_columns();
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert(own("$time"@) && own("$arrived"@) && own("$id"@));
    if let Value::Map(r) = one(v) {
        if holds(r, name) {
            lemma_place_of(r, name);
        }
    }
}

/// What the columns that an answer is asked for hold: what the answer has under them.
proof fn lemma_named_value(v: Value, names: Seq<Text>, c: Text)
    requires
        names.contains(c),
    ensures
        holds(added(v, Some(names)), c),
        value_at(added(v, Some(names)), c) == value_at(columns_of(v), c),
{
    let found = added(v, Some(names));
    let i = choose|i: int| 0 <= i < names.len() && names[i] == c;
    assert(found[i].0 == c);
    opentide_semantics::demand::lemma_place(found, c);
    lemma_holds_at(found, i);
    lemma_place_of(found, c);
    assert(names[place(found, c)] == c);
}

proof fn lemma_holds_at(r: Record, i: int)
    requires
        0 <= i < r.len(),
    ensures
        holds(r, r[i].0),
    decreases r.len(),
{
    if i < r.len() - 1 && r.last().0 != r[i].0 {
        lemma_holds_at(r.drop_last(), i);
        assert(r.drop_last()[i] == r[i]);
    }
}

// ---- A plan without the box
/// The events of the witnesses below: one, which holds "y" in every field.
pub open spec fn one_event() -> Events {
    seq![|name: Text| Value::Str("y"@)]
}

/// An answer of one row with one column.
pub open spec fn one_answer() -> Value {
    Value::Map(seq![("a"@, Value::Str("x"@))])
}

proof fn lemma_the_column()
    ensures
        column_of("a"@) == "a"@,
        read_as_column("a"@),
        "y"@ != "x"@,
{
    reveal_strlit("a");
    reveal_strlit("y");
    reveal_strlit("x");
    reveal_strlit("@timestamp");
    reveal_strlit("@ingesttimestamp");
    reveal_strlit("@id");
    assert("y"@[0] != "x"@[0]);
    assert("a"@[0] != "@id"@[0]);
}

/// In an environment that a module admits, a box that names a field is not met by the
/// events as they were: a plan without the stage has no such contract.
pub proof fn lemma_a_named_box_is_not_nothing(m: Module) -> (w: World)
    ensures
        w.module == m,
        admits(m, w.env),
        vendors(ground(w)),
        logged_fields(ground(w)),
        text_files(ground(w)),
        forall|name: Text, rows: BoxRows, of: Set<Text>, f: Text|
            of.contains(f) && f.len() > 0 ==> !#[trigger] left_open(name, rows, Some(of))(
                ground(w),
                one_event(),
                one_event(),
            ) || !(#[trigger] of.contains(f)),
        forall|name: Text, fields: Option<Set<Text>>|
            !#[trigger] left_open(name, BoxRows::Any, fields)(ground(w), one_event(), one_event()),
{
    reveal(left_open);
    lemma_answering(m);
    let w = World { env: answering(m), ..nowhere(m) };
    let g = ground(w);
    let e = one_event();
    assert(vendors(g)) by {
        assert(listed(Value::Missing) =~= seq![Value::Missing]);
    }
    assert(text_files(g)) by {
        reveal(text_files);
    }
    assert forall|name: Text, v: Value| #[trigger]
        answered_by(g, name, v) implies v is Missing by {}
    lemma_the_column();
    assert forall|name: Text, rows: BoxRows, of: Set<Text>, f: Text|
        of.contains(f) && f.len() > 0 implies !#[trigger] left_open(name, rows, Some(of))(g, e, e)
        || !(#[trigger] of.contains(f)) by {
        assert(e[0](f) == Value::Str("y"@));
        if left_open(name, rows, Some(of))(g, e, e) {
            match rows {
                BoxRows::Each => {
                    assert(row_says(name, Some(of))(g, e[0], e[0]));
                    let v = choose|v: Value| #[trigger]
                        answered_by(g, name, v) && written_from(v, Some(of), e[0], e[0]);
                    assert(e[0](f) == answer_of(v, f));
                },
                BoxRows::Some => {
                    let some = choose|some: Events| #[trigger]
                        part_of(g, may_go(name), e, some) && super::super::stages::rows::each(
                            some,
                            |x: Event, y: Event| kept_says(name, Some(of))(g, x, y),
                            e,
                        );
                    assert(kept_says(name, Some(of))(g, some[0], e[0]));
                },
                BoxRows::Any => {
                    lemma_none_present(g, name, Some(of));
                },
            }
        }
    }
    assert forall|name: Text, fields: Option<Set<Text>>|
        !#[trigger] left_open(name, BoxRows::Any, fields)(g, e, e) by {
        lemma_none_present(g, name, fields);
    }
    w
}

/// Where every answer is nothing, a box that answers all at once gives no rows.
proof fn lemma_none_present(g: Ground, name: Text, fields: Option<Set<Text>>)
    requires
        forall|v: Value| #[trigger] answered_by(g, name, v) ==> v is Missing,
    ensures
        !left_open(name, BoxRows::Any, fields)(g, one_event(), one_event()),
{
    reveal(left_open);
    let e = one_event();
    if from_all(name, fields)(g, e, e) {
        let v = choose|v: Value| #[trigger]
            answered_by(g, name, v) && e.len() == present_rows(v).len() && exists|order: Seq<int>|
             #[trigger]
                opentide_semantics::env::is_order(order, present_rows(v).len()) && forall|i: int|
                    0 <= i < e.len() ==> all_from(
                        present_rows(v)[order[i]],
                        fields,
                        #[trigger] e[i],
                    );
        reveal_with_fuel(Seq::filter, 2);
        assert(listed(v) =~= seq![Value::Missing]);
        assert(present_rows(v).len() == 0);
    }
}

/// The environment that answers one row of one column for any rows, and otherwise as
/// [`answering`] does.
pub open spec fn one_row(m: Module) -> opentide_semantics::env::Env {
    opentide_semantics::env::Env {
        boxes: |a: Ask|
            if a.call.holds is None && a.inputs.len() > 0 {
                Reply::Gives(one_answer())
            } else {
                (answering(m).boxes)(a)
            },
        ..answering(m)
    }
}

/// In an environment that a module admits, and with what a flow takes for granted of the
/// vendor, no box at all is met by the events as they were, also one that names no columns:
/// so a flow without the stage is no flow behind it.
pub proof fn lemma_a_box_is_not_nothing(m: Module) -> (w: World)
    ensures
        w.module == m,
        admits(m, w.env),
        vendors(ground(w)),
        logged_fields(ground(w)),
        text_files(ground(w)),
        forall|name: Text, rows: BoxRows|
            !#[trigger] left_open(name, rows, None)(ground(w), one_event(), one_event()),
{
    reveal(left_open);
    lemma_answering(m);
    let w = World { env: one_row(m), ..nowhere(m) };
    let g = ground(w);
    let e = one_event();
    let row: Record = seq![("a"@, Value::Str("x"@))];
    lemma_the_column();
    assert(admits(m, w.env)) by {
        assert forall|a: Ask, b: Ask|
            #![trigger (g.env.boxes)(a), (g.env.boxes)(b)]
            must_agree(a, b) implies (g.env.boxes)(a) == (g.env.boxes)(b) by {
            assert((answering(m).boxes)(a) == (answering(m).boxes)(b));
        }
        assert forall|a: Ask| #[trigger]
            (g.env.boxes)(a) matches Reply::Gives(v) ==> may_answer(m, a.call.holds, v) by {
            assert((answering(m).boxes)(a) is Gives);
        }
    }
    assert(a_row(row)) by {
        reveal_strlit("a");
    }
    assert(vendors(g)) by {
        assert(listed(one_answer()) =~= seq![one_answer()]);
        assert(listed(Value::Missing) =~= seq![Value::Missing]);
        assert forall|ask: Ask| #[trigger] (g.env.boxes)(ask) is Gives by {
            assert((answering(m).boxes)(ask) is Gives);
        }
        assert forall|ask: Ask| #[trigger]
            (g.env.boxes)(ask) matches Reply::Gives(v) ==> (ask.inputs.len() == 0
                && ask.call.holds is None ==> super::super::seen::one_string(v)) by {
            assert((answering(m).boxes)(ask) is Gives);
        }
        assert(estimates_counts(g.env)) by {
            reveal(estimates_counts);
        }
        assert(super::super::seen::vendors(g.env));
    }
    assert(text_files(g)) by {
        reveal(text_files);
    }
    assert(holds(row, "a"@) && value_at(row, "a"@) == Value::Str("x"@)) by {
        reveal_with_fuel(opentide_semantics::value::place, 2);
    }
    assert forall|name: Text, v: Value| #[trigger] answered_by(g, name, v) implies v
        == one_answer() by {}
    assert forall|name: Text, rows: BoxRows| !#[trigger] left_open(name, rows, None)(g, e, e) by {
        let f = "a"@;
        assert(e[0](f) == Value::Str("y"@));
        assert(columns_of(one_answer()) == row);
        if left_open(name, rows, None)(g, e, e) {
            match rows {
                BoxRows::Each => {
                    assert(row_says(name, None)(g, e[0], e[0]));
                    let v = choose|v: Value| #[trigger]
                        answered_by(g, name, v) && written_from(v, None, e[0], e[0]);
                    assert(e[0](f) == answer_of(v, f));
                },
                BoxRows::Some => {
                    let some = choose|some: Events| #[trigger]
                        part_of(g, may_go(name), e, some) && super::super::stages::rows::each(
                            some,
                            |x: Event, y: Event| kept_says(name, None)(g, x, y),
                            e,
                        );
                    assert(kept_says(name, None)(g, some[0], e[0]));
                    let at = choose|at: Seq<int>| #[trigger]
                        rising(at, e.len()) && some == at.map_values(|i: int| e[i]) && forall|
                            i: int,
                        |
                            0 <= i < e.len() && !at.contains(i) ==> may_go(name)(
                                g,
                                #[trigger] e[i],
                            );
                    assert(some[0] == e[at[0]]);
                    assert(at[0] == 0);
                    let v = choose|v: Value| #[trigger]
                        answered_by(g, name, v) && !(v is Missing) && written_from(
                            v,
                            None,
                            some[0],
                            e[0],
                        );
                    assert(e[0](f) == answer_of(v, f));
                },
                BoxRows::Any => {
                    let v = choose|v: Value| #[trigger]
                        answered_by(g, name, v) && e.len() == present_rows(v).len() && exists|
                            order: Seq<int>,
                        | #[trigger]
                            opentide_semantics::env::is_order(order, present_rows(v).len())
                                && forall|i: int|
                                0 <= i < e.len() ==> all_from(
                                    present_rows(v)[order[i]],
                                    None,
                                    #[trigger] e[i],
                                );
                    reveal_with_fuel(Seq::filter, 2);
                    assert(listed(v) =~= seq![one_answer()]);
                    assert(present_rows(v) =~= seq![one_answer()]);
                    let order = choose|order: Seq<int>| #[trigger]
                        opentide_semantics::env::is_order(order, present_rows(v).len()) && forall|
                            i: int,
                        |
                            0 <= i < e.len() ==> all_from(
                                present_rows(v)[order[i]],
                                None,
                                #[trigger] e[i],
                            );
                    assert(0 <= order[0] < 1);
                    assert(all_from(present_rows(v)[order[0]], None, e[0]));
                },
            }
        }
    }
    w
}

} // verus!
