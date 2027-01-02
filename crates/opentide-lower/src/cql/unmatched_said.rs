//! What the nodes of `!match()` give is what the pages say of it, over a file by
//! one key or several, in exact or cidr mode.
//!
//! What is proved: the events that no row of the file meets, by the text of
//! their field ([`unmatched`]), are what `match_table_not` asks of the file's
//! rows (`lemma_unmatched_said`), where the cells of the key's column hold one
//! string each. So the filter by them is the negated lookup in the file, as a
//! stage (`lemma_unmatched_stage`).

#[cfg(verus_keep_ghost)]
use super::keyed_test::{How, exact, folding};
#[cfg(verus_keep_ghost)]
use opentide_semantics::records::{lemma_texts, lemma_texts_go_on};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, column, one, texts, value_at};

#[cfg(verus_keep_ghost)]
use super::keyed_all::meets_all;
#[cfg(verus_keep_ghost)]
use super::keyed_test::cell_of;
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::joins::meets_cell;
#[cfg(verus_keep_ghost)]
use super::stages::joins::{
    Include, Lookup, Mode, enriched, file_row, found, match_event, match_table, match_table_not,
    preferred, prefix_length, row_meets, takes,
};
#[cfg(verus_keep_ghost)]
use super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::stages::read::joins::{file_rows, looked_up};
#[cfg(verus_keep_ghost)]
use super::stages::{Asked, Event, Events, in_any_order, text_of};
#[cfg(verus_keep_ghost)]
use super::unmatched::{has_meeting, meets};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// What the event has in each field.
pub open spec fn had(fields: Seq<Text>, e: Event) -> Seq<Value> {
    fields.map_values(|f: Text| e(f))
}

/// Whether no row of the file meets the event's fields, each in its column.
pub open spec fn unmatched(
    mode: Mode,
    case: Folding,
    file: Seq<Record>,
    columns: Seq<Text>,
    fields: Seq<Text>,
    e: Event,
) -> bool {
    !has_meeting(mode, case, file.map_values(|r: Record| stored(r)), columns, had(fields, e))
}

/// A row of the file meets an event as its cells meet what the event has.
proof fn lemma_row_met(h: How, q: Asked, file: Seq<Record>, t: Lookup, e: Event, j: int)
    requires
        t.fields.len() == t.columns.len(),
        t.mode == h.mode,
        t.ignore_case == h.ignore,
        forall|k: int| 0 <= k < t.columns.len() ==> (#[trigger] t.columns[k]).len() > 0,
        forall|i: int, n: Text|
            0 <= i < file.len() ==> one_string(#[trigger] value_at(stored(#[trigger] file[i]), n)),
        0 <= j < file.len(),
    ensures
        row_meets(q, t, e, file_row(file[j])) == meets_all(
            h.mode,
            folding(h, q.env),
            had(t.fields, e),
            t.columns,
            stored(file[j]),
        ),
{
    let vs = had(t.fields, e);
    let row = file_row(file[j]);
    assert forall|n: Text| one_string(#[trigger] value_at(stored(file[j]), n)) by {}
    assert forall|k: int| 0 <= k < t.columns.len() implies row(#[trigger] t.columns[k]) == cell_of(
        stored(file[j]),
        t.columns[k],
    ) by {
        lemma_cell(file[j], t.columns[k]);
    }
    if row_meets(q, t, e, row) {
        assert forall|k: int| 0 <= k < t.columns.len() implies meets(
            h.mode,
            folding(h, q.env),
            #[trigger] vs[k],
            t.columns[k],
            stored(file[j]),
        ) by {
            let f = t.fields[k];
            assert(vs[k] == e(f));
        }
    }
    if meets_all(h.mode, folding(h, q.env), vs, t.columns, stored(file[j])) {
        assert forall|k: int| 0 <= k < t.fields.len() implies meets_cell(
            t.mode,
            folding(h, q.env),
            e(#[trigger] t.fields[k]),
            row(t.columns[k]),
        ) by {
            assert(meets(h.mode, folding(h, q.env), vs[k], t.columns[k], stored(file[j])));
        }
    }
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
    h: How,
    q: Asked,
    before: Events,
    file: Seq<Record>,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
)
    requires
        t.fields == fields,
        t.columns == columns,
        fields.len() == columns.len(),
        t.mode == h.mode,
        t.ignore_case == h.ignore,
        forall|k: int| 0 <= k < columns.len() ==> (#[trigger] columns[k]).len() > 0,
        forall|i: int, n: Text|
            0 <= i < file.len() ==> one_string(#[trigger] value_at(stored(#[trigger] file[i]), n)),
    ensures
        match_table_not(
            q,
            before,
            file.map_values(|r: Record| file_row(r)),
            t,
            before.filter(
                |e: Event| unmatched(h.mode, folding(h, q.env), file, columns, fields, e),
            ),
        ),
{
    let rows = file.map_values(|r: Record| file_row(r));
    let keep = |e: Event| unmatched(h.mode, folding(h, q.env), file, columns, fields, e);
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
            == meets_all(h.mode, folding(h, q.env), had(fields, e), columns, held[j]) by {
            assert(rows[j] == file_row(file[j]));
            lemma_row_met(h, q, file, t, e, j);
        }
        if !keep(e) {
            let k = choose|k: int|
                0 <= k < held.len() && meets_all(
                    h.mode,
                    folding(h, q.env),
                    had(fields, e),
                    columns,
                    #[trigger] held[k],
                );
            assert(row_meets(q, t, e, rows[k]));
        }
        if exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]) {
            let j = choose|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]);
            assert(meets_all(h.mode, folding(h, q.env), had(fields, e), columns, held[j]));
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
    h: How,
    g: Ground,
    before: Events,
    file: Text,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
    into: Text,
)
    requires
        t.fields == fields,
        t.columns == columns,
        fields.len() == columns.len(),
        t.mode == h.mode,
        t.ignore_case == h.ignore,
        forall|k: int| 0 <= k < columns.len() ==> (#[trigger] columns[k]).len() > 0,
        forall|i: int, n: Text|
            0 <= i < (g.env.references)(file).len() ==> one_string(
                #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), n),
            ),
    ensures
        looked_up(file_rows(file), t, false, into, true)(
            g,
            before,
            before.filter(
                |e: Event|
                    unmatched(
                        h.mode,
                        folding(h, g.env),
                        (g.env.references)(file),
                        columns,
                        fields,
                        e,
                    ),
            ),
        ),
{
    let rows = (g.env.references)(file).map_values(|r: Record| file_row(r));
    lemma_unmatched_said(h, rows_asked(g), before, (g.env.references)(file), t, fields, columns);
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

/// Of the numbers that are met, one that no other is narrower than.
proof fn lemma_narrowest(meets: spec_fn(int) -> bool, narrow: spec_fn(int) -> nat, n: nat) -> (j:
    int)
    requires
        exists|k: int| 0 <= k < n && #[trigger] meets(k),
    ensures
        0 <= j < n,
        meets(j),
        forall|k: int| 0 <= k < n && #[trigger] meets(k) ==> narrow(k) <= narrow(j),
    decreases n,
{
    if exists|k: int| 0 <= k < n - 1 && #[trigger] meets(k) {
        let before = lemma_narrowest(meets, narrow, (n - 1) as nat);
        if meets(n - 1) && narrow(n - 1) > narrow(before) {
            n - 1
        } else {
            before
        }
    } else {
        let k = choose|k: int| 0 <= k < n && #[trigger] meets(k);
        assert(meets(k));
        assert(k == n - 1);
        n - 1
    }
}

/// Of the numbers that are met, one before whose text no other one's comes.
proof fn lemma_first_text(meets: spec_fn(int) -> bool, of: spec_fn(int) -> Text, n: nat) -> (j: int)
    requires
        exists|k: int| 0 <= k < n && #[trigger] meets(k),
    ensures
        0 <= j < n,
        meets(j),
        forall|k: int| 0 <= k < n && #[trigger] meets(k) ==> !(texts(of(k), of(j)) is Before),
    decreases n,
{
    if exists|k: int| 0 <= k < n - 1 && #[trigger] meets(k) {
        let so_far = lemma_first_text(meets, of, (n - 1) as nat);
        if meets(n - 1) && texts(of(n - 1), of(so_far)) is Before {
            assert forall|k: int| 0 <= k < n && #[trigger] meets(k) implies !(texts(
                of(k),
                of(n - 1),
            ) is Before) by {
                if texts(of(k), of(n - 1)) is Before {
                    lemma_texts_go_on(of(k), of(n - 1), of(so_far));
                }
                if k == n - 1 {
                    lemma_texts(of(k), of(k));
                }
            }
            n - 1
        } else {
            so_far
        }
    } else {
        let k = choose|k: int| 0 <= k < n && #[trigger] meets(k);
        assert(meets(k));
        assert(k == n - 1);
        lemma_texts(of(k), of(k));
        n - 1
    }
}

/// What strict `match()` with an empty `include` makes of one event: the event itself
/// where a row of the file meets it, and else nothing.
proof fn lemma_one_filtered(q: Asked, rows: Events, t: Lookup, e: Event, found_one: bool)
    requires
        t.include matches Include::Only(names) && names.len() == 0,
        t.nrows == 1,
        found_one == exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]),
    ensures
        match_event(
            q,
            rows,
            t,
            e,
            if found_one || !t.strict {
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
        let column = t.columns[0];
        let narrow = |j: int| prefix_length(rows[j](column));
        let pattern = |j: int| text_of(rows[j](column));
        let last = match t.mode {
            Mode::Exact => lemma_last_meeting(meets, rows.len()),
            Mode::Cidr => lemma_narrowest(meets, narrow, rows.len()),
            Mode::Glob => lemma_first_text(meets, pattern, rows.len()),
        };
        let at = seq![last];
        assert forall|j: int|
            0 <= j < rows.len() && #[trigger] meets(j) && !at.contains(j) implies !better(
            j,
            last,
        ) by {
            if t.mode is Exact {
                if j > last {
                    assert(!meets(j));
                }
            } else if t.mode is Cidr {
                assert(narrow(j) <= narrow(last));
            } else {
                assert(meets(j));
                assert(!(texts(pattern(j), pattern(last)) is Before));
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

/// Of the rows that are met, one that `match()` prefers to none: the last by exact values,
/// the narrowest subnet, the first pattern.
proof fn lemma_best(t: Lookup, rows: Events, meets: spec_fn(int) -> bool) -> (best: int)
    requires
        exists|j: int| 0 <= j < rows.len() && #[trigger] meets(j),
    ensures
        0 <= best < rows.len(),
        meets(best),
        forall|j: int| 0 <= j < rows.len() && #[trigger] meets(j) ==> !preferred(t, rows, j, best),
{
    let column = t.columns[0];
    let narrow = |j: int| prefix_length(rows[j](column));
    let pattern = |j: int| text_of(rows[j](column));
    let best = match t.mode {
        Mode::Exact => lemma_last_meeting(meets, rows.len()),
        Mode::Cidr => lemma_narrowest(meets, narrow, rows.len()),
        Mode::Glob => lemma_first_text(meets, pattern, rows.len()),
    };
    assert forall|j: int| 0 <= j < rows.len() && #[trigger] meets(j) implies !preferred(
        t,
        rows,
        j,
        best,
    ) by {
        if t.mode is Exact {
            if j > best {
                assert(!meets(j));
            }
        } else if t.mode is Cidr {
            assert(narrow(j) <= narrow(best));
        } else {
            assert(!(texts(pattern(j), pattern(best)) is Before));
        }
    }
    best
}

/// The best of the rows that are left, after as many as one fewer than are taken, is
/// taken with them.
proof fn lemma_one_more(
    less: Seq<int>,
    n: nat,
    meets: spec_fn(int) -> bool,
    better: spec_fn(int, int) -> bool,
    most: nat,
    best: int,
)
    requires
        most > 0,
        takes(less, n, meets, better, (most - 1) as nat),
        less.len() == most - 1,
        0 <= best < n,
        meets(best),
        !less.contains(best),
        forall|j: int|
            0 <= j < n && #[trigger] meets(j) && !less.contains(j) ==> !#[trigger] better(j, best),
    ensures
        takes(less.push(best), n, meets, better, most),
{
    let at = less.push(best);
    assert forall|j: int| less.contains(j) || j == best implies #[trigger] at.contains(j) by {
        if less.contains(j) {
            let i = choose|i: int| 0 <= i < less.len() && less[i] == j;
            assert(at[i] == j);
        } else {
            assert(at[less.len() as int] == j);
        }
    }
    assert forall|i: int, j: int|
        0 <= i < at.len() && 0 <= j < n && meets(j) && !at.contains(j) implies !#[trigger] better(
        j,
        at[i],
    ) by {
        assert(!less.contains(j));
        if i < less.len() {
            assert(at[i] == less[i]);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < at.len() implies #[trigger] at[i]
        != #[trigger] at[j] by {
        assert(at[i] == less[i]);
        if j == less.len() {
            assert(less.contains(less[i]));
        } else {
            assert(at[j] == less[j]);
        }
    }
}

/// The rows an event is matched with, of any `nrows`: there are such, as many as are met
/// and `nrows` at most.
proof fn lemma_rows_taken(t: Lookup, rows: Events, meets: spec_fn(int) -> bool, most: nat) -> (at:
    Seq<int>)
    ensures
        takes(at, rows.len(), meets, |j: int, i: int| preferred(t, rows, j, i), most),
    decreases most,
{
    if most == 0 {
        return Seq::empty();
    }
    let better = |j: int, i: int| preferred(t, rows, j, i);
    let less = lemma_rows_taken(t, rows, meets, (most - 1) as nat);
    let left = |j: int| meets(j) && !less.contains(j);
    if exists|j: int| 0 <= j < rows.len() && #[trigger] left(j) {
        let best = lemma_best(t, rows, left);
        // Where a row was left, the ones before were as many as could be.
        assert(less.len() == most - 1) by {
            let some = choose|j: int| 0 <= j < rows.len() && #[trigger] left(j);
            assert(meets(some) && !less.contains(some));
        }
        assert forall|j: int|
            0 <= j < rows.len() && #[trigger] meets(j) && !less.contains(
                j,
            ) implies !#[trigger] better(j, best) by {
            assert(left(j));
        }
        lemma_one_more(less, rows.len(), meets, better, most, best);
        less.push(best)
    } else {
        assert forall|j: int| 0 <= j < rows.len() && #[trigger] meets(j) implies less.contains(
            j,
        ) by {
            assert(!left(j));
        }
        less
    }
}

/// With an empty `include` an event comes once for each row it is matched with, of any
/// `nrows`: where none is, once without `strict`, and else not at all.
pub proof fn lemma_copies(q: Asked, rows: Events, t: Lookup, e: Event) -> (at: Seq<int>)
    requires
        t.include matches Include::Only(names) && names.len() == 0,
    ensures
        takes(
            at,
            rows.len(),
            |j: int| row_meets(q, t, e, rows[j]),
            |j: int, i: int| preferred(t, rows, j, i),
            t.nrows,
        ),
        match_event(
            q,
            rows,
            t,
            e,
            if at.len() > 0 {
                Seq::new(at.len(), |i: int| e)
            } else if t.strict {
                Seq::empty()
            } else {
                seq![e]
            },
        ),
{
    let meets = |j: int| row_meets(q, t, e, rows[j]);
    let at = lemma_rows_taken(t, rows, meets, t.nrows);
    assert(found(q, rows, t, e, at));
    if at.len() > 0 {
        let made = at.map_values(|j: int| enriched(e, rows[j], t));
        assert forall|i: int| 0 <= i < at.len() implies #[trigger] made[i] == e by {
            lemma_nothing_added(e, rows[at[i]], t);
        }
        assert(made =~= Seq::new(at.len(), |i: int| e));
    }
    at
}

/// The numbers of the rows that are met.
pub open spec fn met_rows(n: nat, meets: spec_fn(int) -> bool) -> Set<int> {
    set_int_range(0, n as int).filter(meets)
}

/// How often an event comes with an empty `include`: once for each row that is met and
/// `nrows` at most, and once without `strict` where none is.
pub open spec fn times_taken(q: Asked, rows: Events, t: Lookup, e: Event) -> nat {
    let met = met_rows(rows.len(), |j: int| row_meets(q, t, e, rows[j])).len();
    let taken = if met < t.nrows {
        met
    } else {
        t.nrows
    };
    if taken == 0 && !t.strict {
        1
    } else {
        taken
    }
}

/// As many are taken as are met, and `most` at most.
proof fn lemma_taken_len(
    at: Seq<int>,
    n: nat,
    meets: spec_fn(int) -> bool,
    better: spec_fn(int, int) -> bool,
    most: nat,
)
    requires
        takes(at, n, meets, better, most),
    ensures
        at.len() == if met_rows(n, meets).len() < most {
            met_rows(n, meets).len()
        } else {
            most
        },
{
    let met = met_rows(n, meets);
    lemma_int_range(0, n as int);
    assert(at.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < at.len() && 0 <= j < at.len() && i != j implies at[i]
            != at[j] by {
            if i < j {
                assert(at[i] != at[j]);
            } else {
                assert(at[j] != at[i]);
            }
        }
    }
    at.unique_seq_to_set();
    assert(at.to_set().subset_of(met)) by {
        assert forall|j: int|
            #![trigger met.contains(j)]
            at.to_set().contains(j) implies met.contains(j) by {
            let i = choose|i: int| 0 <= i < at.len() && at[i] == j;
            assert(0 <= at[i] < n && meets(at[i]));
        }
    }
    lemma_len_subset(at.to_set(), met);
    if at.len() < most {
        assert(met.subset_of(at.to_set())) by {
            assert forall|j: int|
                #![trigger met.contains(j)]
                met.contains(j) implies at.to_set().contains(j) by {
                assert(0 <= j < n && meets(j));
                assert(at.contains(j));
            }
        }
        lemma_len_subset(met, at.to_set());
    }
}

/// A filter keeps as many as there are numbers whose element it keeps.
proof fn lemma_filter_count<A>(of: Seq<A>, keeps: spec_fn(A) -> bool)
    ensures
        of.filter(keeps).len() == met_rows(of.len(), |j: int| keeps(of[j])).len(),
    decreases of.len(),
{
    let met = met_rows(of.len(), |j: int| keeps(of[j]));
    lemma_int_range(0, of.len() as int);
    reveal_with_fuel(Seq::filter, 2);
    if of.len() == 0 {
        assert(met =~= Set::<int>::empty());
    } else {
        let rest = of.drop_last();
        let last = of.len() - 1;
        lemma_filter_count(rest, keeps);
        let less = met_rows(rest.len(), |j: int| keeps(rest[j]));
        lemma_int_range(0, last);
        assert(!less.contains(last));
        if keeps(of.last()) {
            assert(met =~= less.insert(last));
        } else {
            assert(met =~= less);
        }
    }
}

/// As many rows of a file hold an event's values as `match()` meets of it.
pub proof fn lemma_met_count(
    h: How,
    g: Ground,
    file: Text,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
    e: Event,
)
    requires
        t.fields == fields,
        t.columns == columns,
        fields.len() == columns.len(),
        t.mode == h.mode,
        t.ignore_case == h.ignore,
        forall|k: int| 0 <= k < columns.len() ==> (#[trigger] columns[k]).len() > 0,
        forall|i: int, n: Text|
            0 <= i < (g.env.references)(file).len() ==> one_string(
                #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), n),
            ),
    ensures
        (g.env.references)(file).map_values(|r: Record| stored(r)).filter(
            |r: Record| meets_all(h.mode, folding(h, g.env), had(fields, e), columns, r),
        ).len() == met_rows(
            (g.env.references)(file).map_values(|r: Record| file_row(r)).len(),
            |j: int|
                row_meets(
                    rows_asked(g),
                    t,
                    e,
                    (g.env.references)(file).map_values(|r: Record| file_row(r))[j],
                ),
        ).len(),
{
    let q = rows_asked(g);
    let file_of = (g.env.references)(file);
    let rows = file_of.map_values(|r: Record| file_row(r));
    let held = file_of.map_values(|r: Record| stored(r));
    let keeps = |r: Record| meets_all(h.mode, folding(h, g.env), had(fields, e), columns, r);
    lemma_filter_count(held, keeps);
    assert forall|j: int| 0 <= j < file_of.len() implies #[trigger] keeps(held[j]) == row_meets(
        q,
        t,
        e,
        rows[j],
    ) by {
        assert(rows[j] == file_row(file_of[j]));
        lemma_row_met(h, q, file_of, t, e, j);
    }
    assert(met_rows(held.len(), |j: int| keeps(held[j])) =~= met_rows(
        rows.len(),
        |j: int| row_meets(q, t, e, rows[j]),
    )) by {
        lemma_int_range(0, file_of.len() as int);
    }
}

/// With an empty `include`, `match()` of any `nrows` makes of an event that many copies.
pub proof fn lemma_copies_counted(q: Asked, rows: Events, t: Lookup, e: Event)
    requires
        t.include matches Include::Only(names) && names.len() == 0,
        t.nrows > 0,
    ensures
        match_event(q, rows, t, e, Seq::new(times_taken(q, rows, t, e), |i: int| e)),
{
    let at = lemma_copies(q, rows, t, e);
    let meets = |j: int| row_meets(q, t, e, rows[j]);
    lemma_taken_len(at, rows.len(), meets, |j: int, i: int| preferred(t, rows, j, i), t.nrows);
    let made = Seq::new(times_taken(q, rows, t, e), |i: int| e);
    if at.len() > 0 {
        assert(made =~= Seq::new(at.len(), |i: int| e));
    } else if t.strict {
        assert(made =~= Seq::<Event>::empty());
    } else {
        assert(made =~= seq![e]);
    }
}

/// The events with a row of the file are what strict `match()` with an empty `include`
/// keeps.
pub proof fn lemma_matched_stage(
    h: How,
    g: Ground,
    before: Events,
    file: Text,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
    into: Text,
)
    requires
        t.fields == fields,
        t.columns == columns,
        fields.len() == columns.len(),
        t.mode == h.mode,
        t.ignore_case == h.ignore,
        t.include matches Include::Only(names) && names.len() == 0,
        t.nrows == 1,
        forall|k: int| 0 <= k < columns.len() ==> (#[trigger] columns[k]).len() > 0,
        forall|i: int, n: Text|
            0 <= i < (g.env.references)(file).len() ==> one_string(
                #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), n),
            ),
    ensures
        looked_up(file_rows(file), t, false, into, false)(
            g,
            before,
            before.filter(
                |e: Event|
                    !t.strict || !unmatched(
                        h.mode,
                        folding(h, g.env),
                        (g.env.references)(file),
                        columns,
                        fields,
                        e,
                    ),
            ),
        ),
{
    let q = rows_asked(g);
    let file_of = (g.env.references)(file);
    let rows = file_of.map_values(|r: Record| file_row(r));
    let keep = |e: Event|
        !t.strict || !unmatched(h.mode, folding(h, g.env), file_of, columns, fields, e);
    let has = |e: Event| !unmatched(h.mode, folding(h, g.env), file_of, columns, fields, e);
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
            <==> #[trigger] has(e) by {
        assert forall|j: int| 0 <= j < file_of.len() implies row_meets(q, t, e, #[trigger] rows[j])
            == meets_all(h.mode, folding(h, g.env), had(fields, e), columns, held[j]) by {
            assert(rows[j] == file_row(file_of[j]));
            lemma_row_met(h, q, file_of, t, e, j);
        }
        if has(e) {
            let k = choose|k: int|
                0 <= k < held.len() && meets_all(
                    h.mode,
                    folding(h, g.env),
                    had(fields, e),
                    columns,
                    #[trigger] held[k],
                );
            assert(row_meets(q, t, e, rows[k]));
        }
        if exists|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]) {
            let j = choose|j: int| 0 <= j < rows.len() && row_meets(q, t, e, #[trigger] rows[j]);
            assert(meets_all(h.mode, folding(h, g.env), had(fields, e), columns, held[j]));
        }
    }
    lemma_each_or_none(before, keep, made);
    lemma_as_they_are(before.filter(keep));
    let makes = |e: Event, made: Events| match_event(q, rows, t, e, made);
    assert forall|i: int| 0 <= i < before.len() implies makes(before[i], #[trigger] made[i]) by {
        let e = before[i];
        assert(keep(e) == (has(e) || !t.strict));
        lemma_one_filtered(q, rows, t, e, has(e));
    }
    assert(in_any_order(made.flatten(), before.filter(keep)));
    assert(file_rows(file)(g, rows));
}

} // verus!
