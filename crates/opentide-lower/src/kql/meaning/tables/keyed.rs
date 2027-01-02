//! What `parse-kv` makes of a table.
//!
//! Which texts it reads for which key no page here says, so that is a box's to answer, row by
//! row. What holds whatever it answers is here. Measured (Kusto emulator, 2027-01-01):
//!
//! - It gives a row for each, in their order. The box may fail, and then the form of a module
//!   says what goes: that row, or the run.
//! - A column that the table has is replaced, in its place, and each other is added after them.
//! - A `string` is never null: one whose key the text lacks is `""`. Any other is null.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::rows::box_of_row;
#[allow(
    clippy::wildcard_imports,
    reason = "the parts of one meaning, each of which reads the others"
)]
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Ask;
#[cfg(verus_keep_ghost)]
use vstd::set::Set;

verus! {

/// The names of some columns, in their order.
pub(in crate::kql) open spec fn keys_of(given: Seq<(Text, Type)>) -> Seq<Text> {
    given.map_values(|c: (Text, Type)| c.0)
}

/// Whether `g` is what the box makes of the row with this number: it writes the columns that
/// the stage declares, and no other.
pub(in crate::kql) open spec fn keyed_at(
    q: Asked,
    given: Seq<(Text, Type)>,
    before: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool {
    |i: int, g: Fate<Seq<Record>>|
        exists|ask: Ask, behind: Set<Text>| #[trigger]
            box_of_row(q, "parse-kv"@, before[i], ask, Some(keys_of(given)), behind, g)
}

/// The columns whose text is `""` where a row has none.
pub(in crate::kql) open spec fn texts_kept(q: Asked, t: Tabled) -> Seq<Kept> {
    joined::texts_among(q.names, t.columns, t.columns.len())
}

/// Each row with its texts.
pub(in crate::kql) open spec fn with_texts(kept: Seq<Kept>, rows: Seq<Record>) -> Seq<Record> {
    rows.map_values(|row: Record| as_kql_has(kept, row))
}

/// The rows that the box gives, each with its texts.
pub(in crate::kql) open spec fn keyed_rows(
    q: Asked,
    given: Seq<(Text, Type)>,
    kept: Seq<Kept>,
    before: Seq<Record>,
) -> Rows {
    then(
        row_by_row(before.len(), keyed_at(q, given, before)),
        |rows: Seq<Record>| exactly(Ok(with_texts(kept, rows))),
    )
}

/// The table with the columns that the stage declares.
pub(in crate::kql) open spec fn keyed_shape(before: Tabled, given: Seq<(Text, Type)>) -> Tabled {
    Tabled {
        columns: shapes::set_columns(before.columns, given, given.len()),
        // A column that replaces one of an event is no longer kept under that one's name.
        stored: before.stored.remove_keys(keys_of(given).to_set()),
        ..before
    }
}

/// The columns of the table whose texts the stage may have to set: those that are kept under
/// their own names.
pub(in crate::kql) open spec fn plainly_kept(t: Tabled) -> Tabled {
    Tabled { columns: t.columns.filter(|c: (Text, Type)| !t.stored.dom().contains(c.0)), ..t }
}

/// What `parse-kv` makes of a table. Whether it may have a name twice is not covered.
pub(in crate::kql) open spec fn keyed(
    q: Asked,
    before: Tabled,
    given: Seq<(Text, Type)>,
) -> Tabled {
    let after = keyed_shape(before, given);
    let kept = texts_kept(q, plainly_kept(after));
    Tabled { may: then(before.may, |rows: Seq<Record>| keyed_rows(q, given, kept, rows)), ..after }
}

} // verus!
