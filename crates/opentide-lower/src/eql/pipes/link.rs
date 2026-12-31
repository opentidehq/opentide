//! How the order of a `keep` of the pipes is the meaning's: a line that the chain of nodes
//! sorts one way is sorted the other way read backwards, and it is the meaning's order of the
//! rows.
//!
//! Only ghost code: a normal build has none of it.
use super::kept::{toward_values, toward_ways};
use super::segment::{flipped, lemma_reverse_sorted, sorted_by};
use crate::eql::Context;
use crate::eql::meaning::column_of;
use crate::eql::meaning::pipes::{Clock, Found, in_order, ordered_by, ways};
use crate::eql::nodes::{tie_column, time_column};
use crate::told::rows::{is_sorted, lemma_key_turn, stands};
use opentide_semantics::env::{Table, is_order};
use opentide_semantics::keys::as_keys;
use opentide_semantics::value::{Key, Record};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

verus! {

/// A way of ordering turned round: the other direction, and the other end for what has no value.
pub(in crate::eql) open(in crate::eql) spec fn turned_way(way: (Dir, Place)) -> (Dir, Place) {
    (
        if way.0 is Desc {
            Dir::Asc
        } else {
            Dir::Desc
        },
        if way.1 is First {
            Place::Last
        } else {
            Place::First
        },
    )
}

/// An order that goes the other way puts the second row where the first stood.
pub(in crate::eql) proof fn lemma_stands_flip(
    by: Seq<(Dir, Place)>,
    a: Seq<Key>,
    b: Seq<Key>,
    n: nat,
)
    requires
        n <= by.len(),
        n <= a.len(),
        n <= b.len(),
    ensures
        stands(by.map_values(|way: (Dir, Place)| turned_way(way)), a, b, n) == stands(by, b, a, n),
    decreases n,
{
    if n > 0 {
        let flip = by.map_values(|way: (Dir, Place)| turned_way(way));
        let i = (n - 1) as int;
        lemma_stands_flip(by, a, b, (n - 1) as nat);
        assert(flip[i] == turned_way(by[i]));
        if !(a[i] is Missing) && !(b[i] is Missing) {
            lemma_key_turn(a[i], b[i]);
        }
    }
}

/// The part of an order that goes the other way: the same keys, turned.
pub(in crate::eql) open(in crate::eql) spec fn toward_turned(
    context: Context<'_>,
    latest: bool,
) -> bool {
    toward_ways(context, !latest) =~= toward_ways(context, latest).map_values(
        |way: (Dir, Place)| turned_way(way),
    )
}

/// The order that goes toward one end is the one that goes toward the other, turned.
pub(in crate::eql) proof fn lemma_toward_turned(context: Context<'_>, latest: bool)
    ensures
        toward_turned(context, latest),
{
    let a = toward_ways(context, !latest);
    let b = toward_ways(context, latest).map_values(|way: (Dir, Place)| turned_way(way));
    assert(a.len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {}
}

/// Whether a row may stand before another in the order that goes toward an end: that one
/// does not stand after it.
pub(in crate::eql) open(in crate::eql) spec fn may_stand(
    rows: Table,
    context: Context<'_>,
    latest: bool,
) -> spec_fn(int, int) -> bool {
    |x: int, y: int|
        !(stands(
            toward_ways(context, latest),
            as_keys(toward_values(context)(rows[x].row)),
            as_keys(toward_values(context)(rows[y].row)),
            toward_ways(context, latest).len(),
        ) is After)
}

/// What may stand before what in the order toward one end is what may stand after, in the
/// order toward the other.
pub(in crate::eql) proof fn lemma_may_stand_flip(rows: Table, context: Context<'_>, latest: bool)
    ensures
        may_stand(rows, context, !latest) =~= flipped(may_stand(rows, context, latest)),
{
    lemma_toward_turned(context, latest);
    let ok = may_stand(rows, context, !latest);
    let back = flipped(may_stand(rows, context, latest));
    assert forall|x: int, y: int| #[trigger] ok(x, y) == back(x, y) by {
        let (a, b) = (
            as_keys(toward_values(context)(rows[x].row)),
            as_keys(toward_values(context)(rows[y].row)),
        );
        let by = toward_ways(context, latest);
        assert(a.len() == by.len() && b.len() == by.len());
        lemma_stands_flip(by, a, b, by.len());
    }
}

/// Whether the columns that a context names are those the meaning orders rows by: of events their
/// time and, where the request names one, their tiebreaker, of sequences `last` alone.
pub(in crate::eql) open(in crate::eql) spec fn sorts_for(
    context: Context<'_>,
    clock: Clock,
    of: Found,
) -> bool {
    if of is Sequences {
        time_column(context) == "last"@ && tie_column(context) is None
    } else {
        time_column(context) == column_of(clock.time) && tie_column(context) == match clock.tie {
            Some(tie) => Some(column_of(tie)),
            None => None::<opentide_semantics::value::Text>,
        }
    }
}

/// Rows that are in an order of the line, read backwards, are in the order that goes the other
/// way, and that is the meaning's order.
pub(in crate::eql) proof fn lemma_in_order(
    rows: Table,
    context: Context<'_>,
    clock: Clock,
    of: Found,
    line: Seq<int>,
    front: bool,
)
    requires
        sorts_for(context, clock, of),
        is_order(line, rows.len()),
        sorted_by(line, may_stand(rows, context, front)),
    ensures
        in_order(
            clock,
            of,
            rows,
            if front {
                line.reverse()
            } else {
                line
            },
        ),
{
    let order = if front {
        line.reverse()
    } else {
        line
    };
    if front {
        lemma_may_stand_flip(rows, context, false);
        lemma_reverse_sorted(line, may_stand(rows, context, false));
        assert(sorted_by(order, may_stand(rows, context, false)));
        assert(is_order(order, rows.len())) by {
            assert forall|i: int| 0 <= i < rows.len() implies 0 <= #[trigger] order[i]
                < rows.len() by {
                assert(order[i] == line[line.len() - 1 - i]);
            }
            assert forall|i: int, j: int| 0 <= i < j < rows.len() implies #[trigger] order[i]
                != #[trigger] order[j] by {
                assert(order[i] == line[line.len() - 1 - i]);
                assert(order[j] == line[line.len() - 1 - j]);
            }
        }
    } else {
        lemma_may_stand_flip(rows, context, true);
    }
    // The meaning's keys and ways are those of the nodes.
    let by = ways(clock, of);
    assert(by =~= toward_ways(context, false));
    assert forall|row: Record| #[trigger]
        ordered_by(clock, of, row) =~= toward_values(context)(row) by {}
    assert forall|i: int, j: int| 0 <= i < j < order.len() implies !(stands(
        by,
        as_keys(ordered_by(clock, of, rows[order[i]].row)),
        as_keys(ordered_by(clock, of, rows[order[j]].row)),
        by.len(),
    ) is After) by {
        let ok = may_stand(rows, context, false);
        assert(ok(order[i], order[j]));
        assert(ordered_by(clock, of, rows[order[i]].row) == toward_values(context)(
            rows[order[i]].row,
        ));
        assert(ordered_by(clock, of, rows[order[j]].row) == toward_values(context)(
            rows[order[j]].row,
        ));
        assert(by == toward_ways(context, false));
    }
    assert(is_sorted(rows, order, by, |row: Record| ordered_by(clock, of, row)));
}

} // verus!
