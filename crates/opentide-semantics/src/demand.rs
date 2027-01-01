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

/// Columns that are asked for: some by name, or the whole row, with the order
/// its columns stand in.
pub ghost struct Columns {
    /// By name.
    pub names: ISet<Text>,
    /// Whether it is the whole row.
    pub whole: bool,
}

impl Columns {
    /// The whole row.
    pub open spec fn all() -> Columns {
        Columns { names: ISet::full(), whole: true }
    }

    /// None.
    pub open spec fn none() -> Columns {
        Columns { names: ISet::empty(), whole: false }
    }

    /// These and those.
    pub open spec fn and(self, other: Columns) -> Columns {
        Columns { names: self.names.union(other.names), whole: self.whole || other.whole }
    }

    /// These but for some, whose value does not come from the row. The whole
    /// row stays the whole row.
    pub open spec fn but(self, names: ISet<Text>) -> Columns {
        Columns { names: self.names.difference(names), whole: self.whole }
    }

    /// Those of these that are among some names. The whole row stays the whole
    /// row.
    pub open spec fn among(self, names: ISet<Text>) -> Columns {
        Columns { names: self.names.intersect(names), whole: self.whole }
    }

    /// Whether no more is asked for than by the other.
    pub open spec fn within(self, other: Columns) -> bool {
        other.whole || (!self.whole && self.names.subset_of(other.names))
    }
}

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
    Columns { names: ISet::new(|column: Text| read_from(name, column)), whole: false }
}

/// Whether two rows have the same in a column.
pub open spec fn same_in(a: Record, b: Record, column: Text) -> bool {
    holds(a, column) == holds(b, column) && value_at(a, column) == value_at(b, column)
}

/// Whether two rows have the same in these columns.
pub open spec fn near(a: Record, b: Record, columns: Columns) -> bool {
    &&& columns.whole ==> a == b
    &&& forall|column: Text| #[trigger] columns.names.contains(column) ==> same_in(a, b, column)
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
proof fn lemma_below(a: Record, b: Record, columns: Columns, name: Text, most: nat)
    requires
        near(a, b, columns),
        stems(name).within(columns),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    if 1 < most <= name.len() {
        let at = (most - 1) as int;
        lemma_below(a, b, columns, name, at as nat);
        if name[at] == '.' {
            let column = name.take(at);
            assert(read_from(name, column));
            assert(stems(name).names.contains(column));
            assert(same_in(a, b, column));
            lemma_place(a, column);
            lemma_place(b, column);
        }
    }
}

/// A name reads the same of two rows that have the same in the columns it may
/// be read from.
pub proof fn lemma_column(a: Record, b: Record, columns: Columns, name: Text)
    requires
        near(a, b, columns),
        stems(name).within(columns),
    ensures
        column(Value::Map(a), name) == column(Value::Map(b), name),
{
    reveal(column);
    assert(stems(name).names.contains(name));
    assert(same_in(a, b, name));
    lemma_below(a, b, columns, name, name.len());
}

/// Rows near in some columns are in fewer.
pub proof fn lemma_fewer(a: Record, b: Record, columns: Columns, fewer: Columns)
    requires
        near(a, b, columns),
        fewer.within(columns),
    ensures
        near(a, b, fewer),
{
}

/// Whether a part asks, by itself, for a column of the row, or of the row of a
/// side when one is named.
pub open spec fn asks_itself(of: Part, side: Option<Text>, column: Text) -> bool {
    of matches Part::Term(Term::Field(name, own) | Term::Held(name, own)) && own == side
        && read_from(name, column)
}

/// Whether a part asks, by itself, for the whole of it.
pub open spec fn asks_whole(of: Part, side: Option<Text>) -> bool {
    match of {
        Part::Term(Term::Row | Term::Columns) => side is None,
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
    Columns {
        names: ISet::new(
            |column: Text|
                exists|way: Way| #[trigger]
                    part_at(of, way) is Some && on_the_row(of, way) && asks_itself(
                        part_at(of, way)->0,
                        side,
                        column,
                    ),
        ),
        whole: exists|way: Way| #[trigger]
            part_at(of, way) is Some && on_the_row(of, way) && asks_whole(
                part_at(of, way)->0,
                side,
            ),
    }
}

/// What a part asks for, the part that holds it does, unless it is a plan.
pub proof fn lemma_asks_more(of: Part, side: Option<Text>, i: int)
    requires
        0 <= i < parts(of).len(),
        !(parts(of)[i].0 is Plan),
    ensures
        asks(parts(of)[i].0, side).within(asks(of, side)),
{
    let next = parts(of)[i].0;
    assert forall|way: Way| #[trigger] part_at(next, way) is Some && on_the_row(next, way) implies {
        let longer = seq![i as nat] + way;
        part_at(of, longer) == part_at(next, way) && on_the_row(of, longer)
    } by {
        let longer = seq![i as nat] + way;
        assert(longer.skip(1) =~= way);
    }
}

/// A part asks for what it does itself.
pub proof fn lemma_asks_own(of: Part, side: Option<Text>)
    ensures
        forall|column: Text| #[trigger]
            asks_itself(of, side, column) ==> asks(of, side).names.contains(column),
        asks_whole(of, side) ==> asks(of, side).whole,
{
    let way: Way = Seq::empty();
    assert(part_at(of, way) == Some(of));
    assert(on_the_row(of, way));
}

} // verus!
