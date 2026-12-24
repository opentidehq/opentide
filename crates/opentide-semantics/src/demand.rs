//! **Lineage** (specs/mir.md, "Three readings"), from its other end: which
//! columns of a row a part asks for. Two rows that have the same in those are
//! one to the part, whatever else they hold.

use vstd::prelude::*;

use crate::module::*;
use crate::part::{Part, Way};
#[cfg(verus_keep_ghost)]
use crate::part::{part_at, parts};
use crate::value::*;

verus! {

/// Columns, by name.
pub type Columns = ISet<Text>;

/// Whether a name may be read from a column: "the longest existing column that
/// is a prefix of it, then key by key".
pub open spec fn read_from(name: Text, column: Text) -> bool {
    ||| column == name
    ||| 0 < column.len() < name.len() && name[column.len() as int] == '.' && name.take(
        column.len() as int,
    ) == column
}

/// The columns a name may be read from.
pub open spec fn stems(name: Text) -> Columns {
    ISet::new(|column: Text| read_from(name, column))
}

/// The columns of a row that are among these.
pub open spec fn only(row: Record, columns: Columns) -> Record {
    row.filter(|c: (Text, Value)| columns.contains(c.0))
}

/// Whether two rows have the same in these columns.
pub open spec fn near(a: Record, b: Record, columns: Columns) -> bool {
    only(a, columns) == only(b, columns)
}

/// What a row has in a column is what it has when only some are left, that one
/// among them.
pub proof fn lemma_only(row: Record, columns: Columns, name: Text)
    requires
        columns.contains(name),
    ensures
        holds(only(row, columns), name) == holds(row, name),
        value_at(only(row, columns), name) == value_at(row, name),
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_only(row.drop_last(), columns, name);
        let (all, some) = (row, only(row, columns));
        let before = only(row.drop_last(), columns);
        if columns.contains(row.last().0) {
            assert(some == before.push(row.last()));
            assert(some.drop_last() =~= before);
        } else {
            assert(some == before);
        }
        lemma_place(row, name);
        lemma_place(row.drop_last(), name);
        lemma_place(some, name);
        lemma_place(before, name);
    }
}

/// A place is one of the record's.
pub proof fn lemma_place(row: Record, name: Text)
    ensures
        -1 <= place(row, name) < row.len(),
    decreases row.len(),
{
    if row.len() > 0 {
        lemma_place(row.drop_last(), name);
    }
}

/// The same for what is below the prefixes of a name.
proof fn lemma_below(row: Record, columns: Columns, name: Text, most: nat)
    requires
        stems(name).subset_of(columns),
    ensures
        below(Value::Map(only(row, columns)), name, most) == below(Value::Map(row), name, most),
    decreases most,
{
    if 1 < most <= name.len() {
        let at = (most - 1) as int;
        lemma_below(row, columns, name, at as nat);
        if name[at] == '.' {
            let column = name.take(at);
            assert(read_from(name, column));
            assert(stems(name).contains(column));
            lemma_only(row, columns, column);
            lemma_place(row, column);
            lemma_place(only(row, columns), column);
        }
    }
}

/// A name reads the same of two rows that have the same in the columns it may
/// be read from.
pub proof fn lemma_column(a: Record, b: Record, columns: Columns, name: Text)
    requires
        near(a, b, columns),
        stems(name).subset_of(columns),
    ensures
        column(Value::Map(a), name) == column(Value::Map(b), name),
{
    reveal(column);
    assert(stems(name).contains(name));
    lemma_only(a, columns, name);
    lemma_only(b, columns, name);
    lemma_below(a, columns, name, name.len());
    lemma_below(b, columns, name, name.len());
}

/// Rows near in some columns are in fewer.
pub proof fn lemma_fewer(a: Record, b: Record, columns: Columns, fewer: Columns)
    requires
        near(a, b, columns),
        fewer.subset_of(columns),
    ensures
        near(a, b, fewer),
{
    lemma_only_twice(a, columns, fewer);
    lemma_only_twice(b, columns, fewer);
}

/// What is left of what is left.
proof fn lemma_only_twice(row: Record, columns: Columns, fewer: Columns)
    requires
        fewer.subset_of(columns),
    ensures
        only(only(row, columns), fewer) == only(row, fewer),
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        let before = row.drop_last();
        lemma_only_twice(before, columns, fewer);
        if columns.contains(row.last().0) {
            assert(only(row, columns) == only(before, columns).push(row.last()));
            assert(only(row, columns).drop_last() =~= only(before, columns));
        }
    }
}

/// Rows with the same in every column are one row.
pub proof fn lemma_every_column(a: Record, b: Record)
    ensures
        near(a, b, ISet::full()) <==> a == b,
{
    lemma_all_stay(a);
    lemma_all_stay(b);
}

/// Every column of a row is among all of them.
proof fn lemma_all_stay(row: Record)
    ensures
        only(row, ISet::full()) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_all_stay(row.drop_last());
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

/// Whether a part asks, by itself, for a column of the row, or of the row of a
/// side when one is named.
pub open spec fn asks_itself(of: Part, side: Option<Text>, column: Text) -> bool {
    match of {
        Part::Term(Term::Field(name, own)) => own == side && read_from(name, column),
        // "The whole row."
        Part::Term(Term::Row) => side is None,
        Part::Term(Term::Opaque(call)) => side is None && exists|i: int|
            0 <= i < call.args.len() && #[trigger] call.args[i] is Row,
        // Its plan may read the sides anywhere.
        Part::Term(Term::Scalar(..)) => side is Some,
        _ => false,
    }
}

/// Whether a way stays on one row: the plan of a `scalar` has rows of its own.
pub open spec fn on_the_row(of: Part, way: Way) -> bool
    decreases way.len(),
{
    way.len() > 0 && way[0] < parts(of).len() ==> {
        let next = parts(of)[way[0] as int].0;
        !(next is Plan) && on_the_row(next, way.skip(1))
    }
}

/// The columns of the row, or of the row of a side, that a term or a predicate
/// asks for.
pub open spec fn asks(of: Part, side: Option<Text>) -> Columns {
    ISet::new(
        |column: Text|
            exists|way: Way| #[trigger]
                part_at(of, way) is Some && asks_itself(part_at(of, way)->0, side, column)
                    && on_the_row(of, way),
    )
}

/// What a part asks for, the part that holds it does, unless it is a plan.
pub proof fn lemma_asks_more(of: Part, side: Option<Text>, i: int)
    requires
        0 <= i < parts(of).len(),
        !(parts(of)[i].0 is Plan),
    ensures
        asks(parts(of)[i].0, side).subset_of(asks(of, side)),
{
    let next = parts(of)[i].0;
    assert forall|column: Text| #[trigger] asks(next, side).contains(column) implies asks(
        of,
        side,
    ).contains(column) by {
        let way = choose|way: Way| #[trigger]
            part_at(next, way) is Some && asks_itself(part_at(next, way)->0, side, column)
                && on_the_row(next, way);
        let longer = seq![i as nat] + way;
        assert(longer.skip(1) =~= way);
        assert(part_at(of, longer) == part_at(next, way));
        assert(on_the_row(of, longer));
    }
}

/// A part asks for what it does itself.
pub proof fn lemma_asks_own(of: Part, side: Option<Text>, column: Text)
    requires
        asks_itself(of, side, column),
    ensures
        asks(of, side).contains(column),
{
    let way: Way = Seq::empty();
    assert(part_at(of, way) == Some(of));
    assert(on_the_row(of, way));
}

} // verus!
