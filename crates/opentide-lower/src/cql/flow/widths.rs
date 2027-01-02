//! `parseFixedWidth()`: a column for each width, one after another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans};

#[cfg(verus_keep_ghost)]
use super::super::meaning::{Asked, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::fields::*;
#[cfg(verus_keep_ghost)]
use super::super::stages::rows::{assign_all, fewer};
#[cfg(verus_keep_ghost)]
use super::super::stages::{Event, text_of, there};
#[cfg(verus_keep_ghost)]
use super::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::fields_set::{each_of, lemma_with_named};
#[cfg(verus_keep_ghost)]
use super::flags::lemma_assign_apart;
#[cfg(verus_keep_ghost)]
use super::layouts::{columns_of, with_all};
#[cfg(verus_keep_ghost)]
use super::maps::last_of;
#[cfg(verus_keep_ghost)]
use super::puts::sets_as;
#[cfg(verus_keep_ghost)]
use super::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::{Says, Shape, alike, asked, changes, event_of, fit};

verus! {

/// What the column that begins at a place gets from the value of the field.
pub open spec fn part_says(number: Text, start: int, width: int, trim: bool) -> Says {
    |q: Asked|
        {
            let v = field(q, number);
            let unit = if crate::told::second(q.env, "cql:fixed_width_unit"@) {
                opentide_semantics::words::TextUnit::Utf16
            } else {
                opentide_semantics::words::TextUnit::Char
            };
            let size = opentide_semantics::function::length(text_of(v), unit) as int;
            if there(v) && opentide_semantics::text::fits(size) && size > start {
                Value::Str(cut(text_of(v), unit, start, width, trim))
            } else {
                Value::Missing
            }
        }
}

/// The columns with their parts, one after another.
pub open spec fn column_values(columns: Seq<Text>, parts: Seq<Text>, exclude_empty: bool) -> Seq<
    (Text, Value),
> {
    Seq::new(
        fewer(columns.len(), parts.len()),
        |i: int|
            (
                columns[i],
                if exclude_empty && parts[i].len() == 0 {
                    Value::Missing
                } else {
                    Value::Str(parts[i])
                },
            ),
    )
}

/// Setting columns from parts is setting these values one after another.
pub proof fn lemma_columns_set(e: Event, columns: Seq<Text>, parts: Seq<Text>, exclude_empty: bool)
    ensures
        super::super::stages::rows::columns_set(e, columns, parts, exclude_empty) == assign_all(
            e,
            column_values(columns, parts, exclude_empty),
        ),
{
    assert(column_values(columns, parts, exclude_empty) =~= Seq::new(
        fewer(columns.len(), parts.len()),
        |i: int|
            (
                columns[i],
                if exclude_empty && parts[i].len() == 0 {
                    Value::Missing
                } else {
                    Value::Str(parts[i])
                },
            ),
    ));
}

/// Columns further on begin no earlier.
proof fn lemma_starts_rise(widths: Seq<int>, i: int, k: int)
    requires
        0 <= i <= k <= widths.len(),
        forall|n: int| 0 <= n < widths.len() ==> #[trigger] widths[n] > 0,
    ensures
        start_of(widths, i) <= start_of(widths, k),
    decreases k - i,
{
    if i < k {
        lemma_starts_rise(widths, i, k - 1);
        assert(widths[k - 1] > 0);
    }
}

/// A text reaches a column exactly where it is longer than the place it begins at.
proof fn lemma_reached(
    s: Text,
    unit: opentide_semantics::words::TextUnit,
    widths: Seq<int>,
    from: int,
)
    requires
        0 <= from <= widths.len(),
        forall|n: int| 0 <= n < widths.len() ==> #[trigger] widths[n] > 0,
        forall|i: int|
            0 <= i < from ==> opentide_semantics::function::length(s, unit) > #[trigger] start_of(
                widths,
                i,
            ),
    ensures
        from <= reached(s, unit, widths, from) <= widths.len(),
        forall|i: int|
            0 <= i < widths.len() ==> (i < reached(s, unit, widths, from)
                <==> opentide_semantics::function::length(s, unit) > #[trigger] start_of(
                widths,
                i,
            )),
    decreases widths.len() - from,
{
    if from < widths.len() && opentide_semantics::function::length(s, unit) > start_of(
        widths,
        from,
    ) {
        lemma_reached(s, unit, widths, from + 1);
    } else {
        assert forall|i: int|
            0 <= i < widths.len() && opentide_semantics::function::length(s, unit)
                > #[trigger] start_of(widths, i) implies i < from by {
            if i >= from {
                lemma_starts_rise(widths, from, i);
            }
        }
    }
}

/// Columns that get their parts are what `parseFixedWidth()` says.
pub proof fn lemma_widths_sets(
    names: Names,
    s: Shape,
    number: Text,
    columns: Seq<Text>,
    widths: Seq<int>,
    trim: bool,
    says: spec_fn(int) -> Says,
)
    requires
        number.len() > 0,
        columns.len() == widths.len(),
        columns.no_duplicates(),
        forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).len() > 0,
        forall|n: int| 0 <= n < widths.len() ==> #[trigger] widths[n] > 0,
        forall|k: int|
            #![trigger says(k)]
            0 <= k < columns.len() ==> says(k) == (|q: Asked|
                or_else(
                    part_says(number, start_of(widths, k), widths[k], trim)(q),
                    field(q, columns[k]),
                )),
    ensures
        sets_as(
            names,
            s,
            unnumbered(columns),
            each_of(says, columns.len()),
            fixed_done(number, columns, widths, trim),
        ),
{
    let to = unnumbered(columns);
    let values = each_of(says, columns.len());
    let does = fixed_done(number, columns, widths, trim);
    assert forall|w: World, row: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row)]
        has_plans(w, names) && fit(ground(w), s, row) implies {
        let was = event_of(ground(w), s.query, s.cols, row);
        changes(
            ground(w),
            does,
            was,
            with_all(was, to, values(asked(ground(w), s.query, s.cols, row))),
        )
    } by {
        let g = ground(w);
        let q = asked(g, s.query, s.cols, row);
        let was = event_of(g, s.query, s.cols, row);
        assert(g.env == q.env);
        lemma_widths_row(g, q, was, number, columns, widths, trim, says);
    }
}

/// The same of one row.
proof fn lemma_widths_row(
    g: Ground,
    q: Asked,
    was: Event,
    number: Text,
    columns: Seq<Text>,
    widths: Seq<int>,
    trim: bool,
    says: spec_fn(int) -> Says,
)
    requires
        g.env == q.env,
        number.len() > 0,
        forall|name: Text| name.len() > 0 ==> #[trigger] was(name) == field(q, name),
        columns.len() == widths.len(),
        columns.no_duplicates(),
        forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).len() > 0,
        forall|n: int| 0 <= n < widths.len() ==> #[trigger] widths[n] > 0,
        forall|k: int|
            #![trigger says(k)]
            0 <= k < columns.len() ==> says(k) == (|q: Asked|
                or_else(
                    part_says(number, start_of(widths, k), widths[k], trim)(q),
                    field(q, columns[k]),
                )),
    ensures
        changes(
            g,
            fixed_done(number, columns, widths, trim),
            was,
            with_all(was, unnumbered(columns), each_of(says, columns.len())(q)),
        ),
{
    let to = unnumbered(columns);
    let values = each_of(says, columns.len())(q);
    let new = with_all(was, to, values);
    let v = was(number);
    assert(v == field(q, number));
    let (text, unit) = (text_of(v), width_unit(g));
    let parts = parts_of(g, v, widths, trim);
    lemma_reached(text, unit, widths, 0);
    assert(parts.len() <= columns.len());
    let written = column_values(columns, parts, false);
    lemma_columns_set(was, columns, parts, false);
    let made = assign_all(was, written);
    assert(made == super::super::stages::rows::parse_fixed_width(
        super::super::stages::read::columns::rows_asked(g),
        was,
        columns,
        parts,
    ));
    assert forall|i: int, j: int|
        #![trigger written[i], written[j]]
        0 <= i < written.len() && 0 <= j < written.len() && written[i].0 == written[j].0 implies i
        == j by {
        assert(columns[i] == columns[j]);
    }
    assert forall|n: Text| n.len() > 0 implies #[trigger] made(n) == new(n) by {
        lemma_assign_apart(was, written, n);
        lemma_with_named(was, to, values, n);
        let k = last_of(columns_of(to), column_of(n));
        if columns.contains(n) {
            let i = columns.index_of(n);
            assert(to[i].0 == n);
            assert(k >= 0);
            assert(columns[k] == n);
            assert(k == i);
            assert(says(i) == (|q: Asked|
                or_else(
                    part_says(number, start_of(widths, i), widths[i], trim)(q),
                    field(q, columns[i]),
                )));
            assert(columns[i].len() > 0);
            assert(was(n) == field(q, n));
            if i < parts.len() {
                assert(written[i].0 == n);
                assert(opentide_semantics::function::length(text, unit) > start_of(widths, i));
            } else {
                assert forall|m: int| 0 <= m < written.len() implies (#[trigger] written[m]).0
                    != n by {
                    assert(columns[m] != columns[i]);
                }
                if there(v) && opentide_semantics::text::fits(
                    opentide_semantics::function::length(text, unit) as int,
                ) {
                    assert(!(opentide_semantics::function::length(text, unit) > start_of(
                        widths,
                        i,
                    )));
                }
            }
        } else {
            if k >= 0 {
                assert(columns[k] == n);
            }
            assert forall|m: int| 0 <= m < written.len() implies (#[trigger] written[m]).0 != n by {
                assert(columns[m] != n);
            }
        }
    }
    assert(fixed_done(number, columns, widths, trim)(g, was, made));
    assert(alike(made, new));
}

} // verus!
