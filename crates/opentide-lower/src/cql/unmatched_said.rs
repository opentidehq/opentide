//! What the nodes of `!match()` give is what the pages say of it, over a file by
//! one key in exact mode.
//!
//! What is proved: the events that no row of the file meets, by the text of
//! their field ([`unmatched`]), are what `match_table_not` asks of the file's
//! rows (`lemma_unmatched_said`), where the cells of the key's column hold one
//! string each. So the filter by them is the negated lookup in the file, as a
//! stage (`lemma_unmatched_stage`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;

#[cfg(verus_keep_ghost)]
use super::keyed_test::cell_of;
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::joins::{
    Include, Lookup, Mode, enriched, file_row, found, match_event, match_table, match_table_not,
    preferred, row_meets,
};
#[cfg(verus_keep_ghost)]
use super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::stages::read::joins::{file_rows, looked_up};
#[cfg(verus_keep_ghost)]
use super::stages::{Asked, Event, Events, in_any_order};
#[cfg(verus_keep_ghost)]
use super::unmatched::{has_meeting, meets};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Whether no row of the file meets the event's field.
pub open spec fn unmatched(file: Seq<Record>, column: Text, field: Text, e: Event) -> bool {
    !has_meeting(file.map_values(|r: Record| stored(r)), column, e(field))
}

/// A cell of one string each is read from a row as its column is.
pub proof fn lemma_cell(r: Record, name: Text)
    requires
        name.len() > 0,
        forall|n: Text| one_string(#[trigger] value_at(stored(r), n)),
    ensures
        file_row(r)(name) == cell_of(stored(r), name),
        cell_of(stored(r), name) == value_at(stored(r), name),
{
    let row = stored(r);
    reveal_with_fuel(column, 2);
    reveal_with_fuel(opentide_semantics::value::below, 2);
    assert(file_row(r)(name) == value_at(row, name));
    if !opentide_semantics::value::holds(row, name) {
        lemma_nothing_below(row, name, name.len() as int);
    }
}

/// No cell of one string holds a column under its name.
proof fn lemma_nothing_below(row: Record, name: Text, end: int)
    requires
        forall|n: Text| one_string(#[trigger] value_at(row, n)),
        0 <= end <= name.len(),
    ensures
        opentide_semantics::value::below(Value::Map(row), name, end as nat) is Missing,
    decreases end,
{
    reveal_with_fuel(opentide_semantics::value::below, 2);
    if end > 0 {
        lemma_nothing_below(row, name, end - 1);
        assert(one_string(value_at(row, name.take(end - 1))));
    }
}

/// Keeping each event or none, one after another, is the filter.
proof fn lemma_each_or_none(before: Events, keep: spec_fn(Event) -> bool, made: Seq<Events>)
    requires
        made.len() == before.len(),
        forall|i: int|
            0 <= i < before.len() ==> #[trigger] made[i] == if keep(before[i]) {
                seq![before[i]]
            } else {
                Seq::<Event>::empty()
            },
    ensures
        made.flatten() == before.filter(keep),
    decreases before.len(),
{
    reveal_with_fuel(Seq::filter, 2);
    if before.len() == 0 {
        assert(made.flatten() =~= Seq::<Event>::empty());
        assert(before.filter(keep) =~= Seq::<Event>::empty());
    } else {
        let rest = before.drop_last();
        lemma_each_or_none(rest, keep, made.drop_last());
        assert(made =~= made.drop_last().push(made.last()));
        made.drop_last().lemma_flatten_push(made.last());
        assert(made.last() == made[before.len() - 1]);
        assert(before =~= rest + seq![before.last()]);
        Seq::filter_distributes_over_add(rest, seq![before.last()], keep);
        assert(seq![before.last()].drop_last() =~= Seq::<Event>::empty());
        assert(seq![before.last()].filter(keep) =~= made.last());
    }
}

/// Events stand in the order they stand in.
proof fn lemma_as_they_are(of: Events)
    ensures
        in_any_order(of, of),
{
    let order = Seq::new(of.len(), |i: int| i);
    assert(opentide_semantics::env::is_order(order, of.len()));
    assert(of =~= order.map_values(|i: int| of[i]));
}

/// The events without a row of the file are what `!match()` keeps.
pub proof fn lemma_unmatched_said(
    q: Asked,
    before: Events,
    file: Seq<Record>,
    t: Lookup,
    field: Text,
    name: Text,
)
    requires
        t.fields == seq![field],
        t.columns == seq![name],
        t.mode is Exact,
        !t.ignore_case,
        name.len() > 0,
        forall|i: int, n: Text|
            0 <= i < file.len() ==> one_string(#[trigger] value_at(stored(#[trigger] file[i]), n)),
    ensures
        match_table_not(
            q,
            before,
            file.map_values(|r: Record| file_row(r)),
            t,
            before.filter(|e: Event| unmatched(file, name, field, e)),
        ),
{
    let rows = file.map_values(|r: Record| file_row(r));
    let keep = |e: Event| unmatched(file, name, field, e);
    let made = Seq::new(
        before.len(),
        |i: int|
            if keep(before[i]) {
                seq![before[i]]
            } else {
                Seq::<Event>::empty()
            },
    );
    let held = file.map_values(|r: Record| stored(r));
    assert forall|e: Event|
        (exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]))
            <==> !#[trigger] keep(e) by {
        assert forall|j: int| 0 <= j < file.len() implies row_meets(q, t, e, #[trigger] rows[j])
            == meets(e(field), name, held[j]) by {
            assert forall|n: Text| one_string(#[trigger] value_at(stored(file[j]), n)) by {}
            lemma_cell(file[j], name);
            assert(t.fields[0] == field && t.columns[0] == name);
            assert(rows[j] == file_row(file[j]));
        }
        if !keep(e) {
            let k = choose|k: int| 0 <= k < held.len() && meets(e(field), name, #[trigger] held[k]);
            assert(row_meets(q, t, e, rows[k]));
        }
        if exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]) {
            let j = choose|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]);
            assert(meets(e(field), name, held[j]));
        }
    }
    lemma_each_or_none(before, keep, made);
    lemma_as_they_are(before.filter(keep));
    let makes = |e: Event, made: Events|
        made =~= if exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]) {
            Seq::empty()
        } else {
            seq![e]
        };
    assert forall|i: int| 0 <= i < before.len() implies makes(before[i], #[trigger] made[i]) by {
        let k = keep(before[i]);
    }
    assert(in_any_order(made.flatten(), before.filter(keep)));
}

/// The same as a stage: the lookup in the rows of the file `file`, negated.
pub proof fn lemma_unmatched_stage(
    g: Ground,
    before: Events,
    file: Text,
    t: Lookup,
    field: Text,
    name: Text,
    into: Text,
)
    requires
        t.fields == seq![field],
        t.columns == seq![name],
        t.mode is Exact,
        !t.ignore_case,
        name.len() > 0,
        forall|i: int, n: Text|
            0 <= i < (g.env.references)(file).len() ==> one_string(
                #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), n),
            ),
    ensures
        looked_up(file_rows(file), t, false, into, true)(
            g,
            before,
            before.filter(|e: Event| unmatched((g.env.references)(file), name, field, e)),
        ),
{
    let rows = (g.env.references)(file).map_values(|r: Record| file_row(r));
    lemma_unmatched_said(rows_asked(g), before, (g.env.references)(file), t, field, name);
    assert(file_rows(file)(g, rows));
}

} // verus!

verus! {

/// Whether a row found adds nothing: what `include=[]` asks for.
proof fn lemma_nothing_added(e: Event, row: Event, t: Lookup)
    requires
        t.include matches Include::Only(names) && names.len() == 0,
    ensures
        enriched(e, row, t) == e,
{
    assert(enriched(e, row, t) =~= e);
}

/// The last row that meets an event, where one does.
proof fn lemma_last_meeting(meets: spec_fn(int) -> bool, n: nat) -> (j: int)
    requires
        exists|k: int| 0 <= k < n && #[trigger] meets(k),
    ensures
        0 <= j < n,
        meets(j),
        forall|k: int| j < k < n ==> !#[trigger] meets(k),
    decreases n,
{
    if meets(n - 1) {
        n - 1
    } else {
        let k = choose|k: int| 0 <= k < n && #[trigger] meets(k);
        assert(0 <= k < n - 1 && meets(k));
        lemma_last_meeting(meets, (n - 1) as nat)
    }
}

/// What strict `match()` with an empty `include` makes of one event: the event itself
/// where a row of the file meets it, and else nothing.
proof fn lemma_one_filtered(q: Asked, rows: Events, t: Lookup, e: Event, found_one: bool)
    requires
        t.mode is Exact,
        t.include matches Include::Only(names) && names.len() == 0,
        t.nrows == 1,
        t.strict,
        found_one == exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]),
    ensures
        match_event(
            q,
            rows,
            t,
            e,
            if found_one {
                seq![e]
            } else {
                Seq::<Event>::empty()
            },
        ),
{
    let meets = |j: int| row_meets(q, t, e, rows[j]);
    let better = |j: int, i: int| preferred(t, rows, j, i);
    if found_one {
        let some = choose|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]);
        assert(meets(some));
        let last = lemma_last_meeting(meets, rows.len());
        let at = seq![last];
        assert forall|j: int|
            0 <= j < rows.len() && #[trigger] meets(j) && !at.contains(j) implies !better(
            j,
            last,
        ) by {
            if j > last {
                assert(!meets(j));
            }
        }
        assert(at[0] == last);
        assert(found(q, rows, t, e, at));
        let made = at.map_values(|j: int| enriched(e, rows[j], t));
        lemma_nothing_added(e, rows[last], t);
        assert(made =~= seq![e]);
    } else {
        let at = Seq::<int>::empty();
        assert forall|j: int| 0 <= j < rows.len() implies !#[trigger] meets(j) by {
            assert(!row_meets(q, t, e, rows[j]));
        }
        assert(found(q, rows, t, e, at));
        assert(at.len() == 0);
    }
}

/// The events with a row of the file are what strict `match()` with an empty `include`
/// keeps.
pub proof fn lemma_matched_stage(
    g: Ground,
    before: Events,
    file: Text,
    t: Lookup,
    field: Text,
    name: Text,
    into: Text,
)
    requires
        t.fields == seq![field],
        t.columns == seq![name],
        t.mode is Exact,
        !t.ignore_case,
        t.include matches Include::Only(names) && names.len() == 0,
        t.nrows == 1,
        t.strict,
        name.len() > 0,
        forall|i: int, n: Text|
            0 <= i < (g.env.references)(file).len() ==> one_string(
                #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), n),
            ),
    ensures
        looked_up(file_rows(file), t, false, into, false)(
            g,
            before,
            before.filter(|e: Event| !unmatched((g.env.references)(file), name, field, e)),
        ),
{
    let q = rows_asked(g);
    let file_of = (g.env.references)(file);
    let rows = file_of.map_values(|r: Record| file_row(r));
    let keep = |e: Event| !unmatched(file_of, name, field, e);
    let made = Seq::new(
        before.len(),
        |i: int|
            if keep(before[i]) {
                seq![before[i]]
            } else {
                Seq::<Event>::empty()
            },
    );
    let held = file_of.map_values(|r: Record| stored(r));
    assert forall|e: Event|
        (exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]))
            <==> #[trigger] keep(e) by {
        assert forall|j: int| 0 <= j < file_of.len() implies row_meets(q, t, e, #[trigger] rows[j])
            == meets(e(field), name, held[j]) by {
            assert forall|n: Text| one_string(#[trigger] value_at(stored(file_of[j]), n)) by {}
            lemma_cell(file_of[j], name);
            assert(t.fields[0] == field && t.columns[0] == name);
            assert(rows[j] == file_row(file_of[j]));
        }
        if keep(e) {
            let k = choose|k: int| 0 <= k < held.len() && meets(e(field), name, #[trigger] held[k]);
            assert(row_meets(q, t, e, rows[k]));
        }
        if exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]) {
            let j = choose|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]);
            assert(meets(e(field), name, held[j]));
        }
    }
    lemma_each_or_none(before, keep, made);
    lemma_as_they_are(before.filter(keep));
    let makes = |e: Event, made: Events| match_event(q, rows, t, e, made);
    assert forall|i: int| 0 <= i < before.len() implies makes(before[i], #[trigger] made[i]) by {
        let e = before[i];
        lemma_one_filtered(q, rows, t, e, keep(e));
    }
    assert(in_any_order(made.flatten(), before.filter(keep)));
    assert(file_rows(file)(g, rows));
}

} // verus!
