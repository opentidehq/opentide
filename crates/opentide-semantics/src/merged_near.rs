//! Which columns of two rows the row that joins them is made of.

use vstd::prelude::*;

use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::formed::apart;
#[cfg(verus_keep_ghost)]
use crate::kept_columns::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::{merged, moved, paired, renamed};
use crate::value::*;
#[cfg(verus_keep_ghost)]
use crate::words::Clash;

verus! {

/// What two rows have as one.
pub proof fn lemma_merged(row: Record, wins: Record, c: Text)
    ensures
        holds(merged(row, wins), c) == (holds(row, c) || holds(wins, c)),
        value_at(merged(row, wins), c) == if holds(wins, c) && (!(value_at(wins, c) is Missing)
            || !holds(row, c)) {
            value_at(wins, c)
        } else {
            value_at(row, c)
        },
{
    let keep = |c: (Text, Value)| !(value_at(wins, c.0) is Missing) || !holds(row, c.0);
    lemma_left(wins, keep, c);
    lemma_over(row, wins.filter(keep), c);
}

/// Each column is made of those of its name.
pub proof fn merged_near(a: Record, b: Record, c: Record, d: Record, columns: Columns)
    requires
        near(a, b, columns),
        near(c, d, columns),
    ensures
        near(merged(a, c), merged(b, d), columns),
{
    assert forall|n: Text| #[trigger] columns.names.contains(n) implies same_in(
        merged(a, c),
        merged(b, d),
        n,
    ) by {
        lemma_merged(a, c, n);
        lemma_merged(b, d, n);
        assert(same_in(a, b, n));
        assert(same_in(c, d, n));
    }
}

/// So is each of a pair.
pub proof fn paired_near(a: Record, b: Record, c: Record, d: Record, clash: Clash, columns: Columns)
    requires
        near(a, b, columns),
        near(c, d, columns),
    ensures
        near(paired(a, c, clash), paired(b, d, clash), columns),
{
    hide(near);
    merged_near(a, b, c, d, columns);
    merged_near(c, d, a, b, columns);
}

/// The columns that some are made of once they have their new names. Two of one
/// name count in their order, for which the whole row is asked.
pub open spec fn before_names(names: Map<Text, Text>, columns: Columns) -> Columns {
    if apart(names) {
        Columns {
            names: ISet::new(
                |c: Text|
                    columns.names.contains(
                        if names.contains_key(c) {
                            names[c]
                        } else {
                            c
                        },
                    ),
            ),
            whole: columns.whole,
        }
    } else {
        Columns::all()
    }
}

/// What the columns that are renamed hold.
proof fn lemma_moved(row: Record, names: Map<Text, Text>, from: Text)
    requires
        apart(names),
        names.contains_key(from),
    ensures
        holds(moved(row, names), names[from]) == holds(row, from),
        value_at(moved(row, names), names[from]) == value_at(row, from),
    decreases row.len(),
{
    reveal(Seq::filter);
    let keep = |c: (Text, Value)| names.contains_key(c.0);
    if row.len() > 0 {
        let rest = row.drop_last();
        lemma_moved(rest, names, from);
        lemma_place(rest, from);
        lemma_place(moved(rest, names), names[from]);
        if keep(row.last()) {
            assert(row.filter(keep) == rest.filter(keep).push(row.last()));
            assert(moved(row, names).drop_last() =~= moved(rest, names));
            assert(moved(row, names).last() == (names[row.last().0], row.last().1));
        } else {
            assert(moved(row, names) == moved(rest, names));
        }
    }
}

/// A name that no column gets is not there.
proof fn lemma_not_moved(row: Record, names: Map<Text, Text>, to: Text)
    requires
        forall|a: Text| names.contains_key(a) ==> #[trigger] names[a] != to,
    ensures
        !holds(moved(row, names), to),
{
    let made = moved(row, names);
    lemma_listed(made, to);
    let keep = |c: (Text, Value)| names.contains_key(c.0);
    if holds(made, to) {
        let i = choose|i: int| 0 <= i < made.len() && (#[trigger] made[i]).0 == to;
        row.lemma_filter_pred(keep, i);
        assert(names.contains_key(row.filter(keep)[i].0));
    }
}

/// A row with new names is made of the columns that got them.
pub proof fn renamed_near(a: Record, b: Record, names: Map<Text, Text>, columns: Columns)
    requires
        near(a, b, before_names(names, columns)),
    ensures
        near(renamed(a, names), renamed(b, names), columns),
{
    if apart(names) {
        let some = before_names(names, columns);
        let stay = |c: (Text, Value)| !names.contains_key(c.0);
        assert forall|n: Text| #[trigger] columns.names.contains(n) implies same_in(
            renamed(a, names),
            renamed(b, names),
            n,
        ) by {
            lemma_merged(a.filter(stay), moved(a, names), n);
            lemma_merged(b.filter(stay), moved(b, names), n);
            lemma_left(a, stay, n);
            lemma_left(b, stay, n);
            if !names.contains_key(n) {
                assert(some.names.contains(n));
                assert(same_in(a, b, n));
            }
            if exists|from: Text| names.contains_key(from) && #[trigger] names[from] == n {
                let from = choose|from: Text|
                    names.contains_key(from) && #[trigger] names[from] == n;
                assert(some.names.contains(from));
                assert(same_in(a, b, from));
                lemma_moved(a, names, from);
                lemma_moved(b, names, from);
            } else {
                lemma_not_moved(a, names, n);
                lemma_not_moved(b, names, n);
            }
        }
    }
}

} // verus!
