//! `join` over tables that are the same in the columns it asks for.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::backed::numbers_each_row;
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::each::{all, all_kept, all_none, all_of, all_there, below, lemma_one};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::heeds::*;
use crate::keys::{KeyedBy, RowKey, Says};
#[cfg(verus_keep_ghost)]
use crate::keys::{all_rows, read_all, row_keys, those};
#[cfg(verus_keep_ghost)]
use crate::lineage::{each_same, fates_near, tables_near};
#[cfg(verus_keep_ghost)]
use crate::merged_near::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::{join, paired, renamed, share, side_keys};
#[cfg(verus_keep_ghost)]
use crate::nodes_near::*;
#[cfg(verus_keep_ghost)]
use crate::reading::each_row_same;
use crate::truth::Truth;
use crate::value::*;
use crate::words::*;

verus! {

/// Where a condition reads two rows, by their sides.
pub open spec fn both_sides(at: Scope, left: Record, right: Record) -> Scope {
    at.beside("left"@, left).beside("right"@, right)
}

/// Whether a condition on two rows reads these columns of each alone.
#[verifier::opaque]
pub open spec fn sides_heed(says: Says, left: Columns, right: Columns) -> bool {
    forall|at: Scope, a: Record, b: Record, c: Record, d: Record|
        near(a, b, left) && near(c, d, right) ==> #[trigger] says(both_sides(at, a, c))
            == #[trigger] says(both_sides(at, b, d))
}

/// The keys of a side.
proof fn keys_near(by: KeyedBy, own: Columns, a: Table, b: Table, at: Scope)
    requires
        all_heed(by.terms, own),
        tables_near(a, b, own),
    ensures
        side_keys(by, a, at) == side_keys(by, b, at),
{
    hide(near);
    hide(read_all);
    hide(all_heed);
    let read = |table: Table, i: int|
        match row_keys(by, at.on(i as nat, table[i].row)) {
            Err(Stop::Row) => Ok(Seq::empty()),
            out => out,
        };
    let f = |i: int| read(a, i);
    let g = |i: int| read(b, i);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] f(i) == g(i) by {
        assert(near(a[i].row, b[i].row, own));
        let here = at.on(i as nat, a[i].row);
        read_all_near(by.terms, own, here, a[i].row, b[i].row);
        assert(Scope { row: a[i].row, ..here } == here);
        assert(Scope { row: b[i].row, ..here } == at.on(i as nat, b[i].row));
    }
    each_same(a.len(), f, g);
    broadcast use each_same;

    assert(side_keys(by, a, at) == each(a.len(), f));
    assert(side_keys(by, b, at) == each(b.len(), g));
}

/// The right rows that a left row matches.
spec fn matched(
    left: Table,
    right: Table,
    left_keys: Seq<Seq<RowKey>>,
    right_keys: Seq<Seq<RowKey>>,
    condition: Option<Says>,
    i: int,
    at: Scope,
) -> Fate<Seq<int>> {
    each_row(
        right.len(),
        |j: int|
            if !share(left_keys[i], right_keys[j]) {
                Ok(Seq::empty())
            } else {
                match condition {
                    None => Ok(seq![j]),
                    Some(says) => match says(
                        both_sides(
                            at.part(2).part(i as nat).on(j as nat, Seq::empty()),
                            left[i].row,
                            right[j].row,
                        ),
                    ) {
                        Ok(Truth::True) => Ok(seq![j]),
                        Ok(_) => Ok(Seq::empty()),
                        Err(stop) => Err(stop),
                    },
                }
            },
    )
}

/// They are there.
proof fn matched_below(
    left: Table,
    right: Table,
    left_keys: Seq<Seq<RowKey>>,
    right_keys: Seq<Seq<RowKey>>,
    condition: Option<Says>,
    i: int,
    at: Scope,
)
    ensures
        all_of(matched(left, right, left_keys, right_keys, condition, i, at), below(right.len())),
{
    hide(share);
    assert forall|one: Seq<int>| one.len() == 1 && 0 <= one[0] < right.len() implies #[trigger] all(
        one,
        below(right.len()),
    ) by {
        reveal(all);
    }
    all_none(below(right.len()));
    broadcast use numbers_each_row;

}

/// The same ones.
#[verifier::spinoff_prover]
proof fn matched_near(
    a: Table,
    b: Table,
    c: Table,
    d: Table,
    left_keys: Seq<Seq<RowKey>>,
    right_keys: Seq<Seq<RowKey>>,
    condition: Option<Says>,
    left_own: Columns,
    right_own: Columns,
    i: int,
    at: Scope,
)
    requires
        condition matches Some(says) ==> sides_heed(says, left_own, right_own),
        tables_near(a, b, left_own),
        tables_near(c, d, right_own),
        0 <= i < a.len(),
    ensures
        matched(a, c, left_keys, right_keys, condition, i, at) == matched(
            b,
            d,
            left_keys,
            right_keys,
            condition,
            i,
            at,
        ),
{
    hide(near);
    hide(share);
    hide(both_sides);
    assert(near(a[i].row, b[i].row, left_own));
    if let Some(says) = condition {
        assert forall|j: int, s: Scope| 0 <= j < c.len() implies #[trigger] says(
            both_sides(s, a[i].row, c[j].row),
        ) == says(both_sides(s, b[i].row, d[j].row)) by {
            reveal(sides_heed);
            assert(near(c[j].row, d[j].row, right_own));
        }
    }
    broadcast use each_row_same;

}

/// The rows two rows make.
spec fn pairs_of(
    left: Table,
    right: Table,
    matches: Seq<Seq<int>>,
    names: Map<Text, Text>,
    clash: Clash,
) -> Seq<Table> {
    Seq::new(
        left.len(),
        |i: int|
            matches[i].map_values(
                |j: int|
                    Tuple {
                        row: paired(left[i].row, renamed(right[j].row, names), clash),
                        behind: left[i].behind.union(right[j].behind),
                    },
            ),
    )
}

/// The right rows without a match.
spec fn right_alone(
    left: nat,
    right: Table,
    right_keys: Seq<Seq<RowKey>>,
    matches: Seq<Seq<int>>,
    names: Map<Text, Text>,
) -> Table {
    all_rows(right).filter(
        |j: int|
            right_keys[j].len() > 0 && !exists|i: int|
                0 <= i < left && (#[trigger] matches[i]).contains(j),
    ).map_values(|j: int| Tuple { row: renamed(right[j].row, names), ..right[j] })
}

/// What a join is, once its matches are known.
spec fn joined(
    kind: JoinKind,
    left: Table,
    right: Table,
    left_keys: Seq<Seq<RowKey>>,
    right_keys: Seq<Seq<RowKey>>,
    matches: Seq<Seq<int>>,
    names: Map<Text, Text>,
    clash: Clash,
) -> Table {
    let pairs = pairs_of(left, right, matches, names, clash).flatten();
    let with_match = those(left, all_rows(left).filter(|i: int| matches[i].len() > 0));
    let without = those(
        left,
        all_rows(left).filter(|i: int| matches[i].len() == 0 && left_keys[i].len() > 0),
    );
    let alone = right_alone(left.len(), right, right_keys, matches, names);
    match kind {
        JoinKind::Inner => pairs,
        JoinKind::Left => pairs + without,
        JoinKind::Right => pairs + alone,
        JoinKind::Full => pairs + without + alone,
        JoinKind::Semi => with_match,
        JoinKind::Anti => without,
    }
}

/// It is that.
#[verifier::spinoff_prover]
proof fn join_is_that(
    kind: JoinKind,
    left: Table,
    right: Table,
    left_by: KeyedBy,
    right_by: KeyedBy,
    condition: Option<Says>,
    names: Map<Text, Text>,
    clash: Clash,
    at: Scope,
)
    ensures
        join(kind, left, right, left_by, right_by, condition, names, clash, at) == match (
            side_keys(left_by, left, at.part(0)),
            side_keys(right_by, right, at.part(1)),
        ) {
            (Err(stop), _) => Err(stop),
            (_, Err(stop)) => Err(stop),
            (Ok(left_keys), Ok(right_keys)) => match each(
                left.len(),
                |i: int| matched(left, right, left_keys, right_keys, condition, i, at),
            ) {
                Err(stop) => Err(stop),
                Ok(matches) => Ok(
                    joined(kind, left, right, left_keys, right_keys, matches, names, clash),
                ),
            },
        },
{
    hide(side_keys);
    hide(share);
    hide(renamed);
    hide(paired);
    hide(those);
    reveal(join);
    broadcast use {each_same, each_row_same};

    if let (Ok(left_keys), Ok(right_keys)) = (
        side_keys(left_by, left, at.part(0)),
        side_keys(right_by, right, at.part(1)),
    ) {
        if let Ok(matches) = each(
            left.len(),
            |i: int| matched(left, right, left_keys, right_keys, condition, i, at),
        ) {
            let other = |j: int| renamed(right[j].row, names);
            let of = Seq::new(
                left.len(),
                |i: int|
                    matches[i].map_values(
                        |j: int|
                            Tuple {
                                row: paired(left[i].row, other(j), clash),
                                behind: left[i].behind.union(right[j].behind),
                            },
                    ),
            );
            let made = pairs_of(left, right, matches, names, clash);
            assert forall|i: int| 0 <= i < left.len() implies #[trigger] of[i] == made[i] by {
                assert(of[i] =~= made[i]);
            }
            assert(of =~= made);
            let stay = all_rows(right).filter(
                |j: int|
                    right_keys[j].len() > 0 && !exists|i: int|
                        0 <= i < left.len() && (#[trigger] matches[i]).contains(j),
            );
            assert(stay.map_values(|j: int| Tuple { row: other(j), ..right[j] }) =~= right_alone(
                left.len(),
                right,
                right_keys,
                matches,
                names,
            ));
        }
    }
}

/// The pairs, near.
#[verifier::spinoff_prover]
proof fn pairs_near(
    a: Table,
    b: Table,
    c: Table,
    d: Table,
    matches: Seq<Seq<int>>,
    names: Map<Text, Text>,
    clash: Clash,
    columns: Columns,
)
    requires
        tables_near(a, b, columns),
        tables_near(c, d, before_names(names, columns)),
        matches.len() == a.len(),
        forall|i: int| 0 <= i < a.len() ==> all(#[trigger] matches[i], below(c.len())),
    ensures
        tables_near(
            pairs_of(a, c, matches, names, clash).flatten(),
            pairs_of(b, d, matches, names, clash).flatten(),
            columns,
        ),
{
    hide(near);
    hide(before_names);
    hide(renamed);
    hide(paired);
    let (s, t) = (pairs_of(a, c, matches, names, clash), pairs_of(b, d, matches, names, clash));
    assert forall|i: int| 0 <= i < s.len() implies tables_near(#[trigger] s[i], t[i], columns) by {
        assert(near(a[i].row, b[i].row, columns));
        assert forall|k: int| 0 <= k < s[i].len() implies near(
            (#[trigger] s[i][k]).row,
            t[i][k].row,
            columns,
        ) && s[i][k].behind == t[i][k].behind by {
            lemma_one(matches[i], below(c.len()), k);
            let j = matches[i][k];
            assert(near(c[j].row, d[j].row, before_names(names, columns)));
            renamed_near(c[j].row, d[j].row, names, columns);
            paired_near(
                a[i].row,
                b[i].row,
                renamed(c[j].row, names),
                renamed(d[j].row, names),
                clash,
                columns,
            );
        }
    }
    flat_near(s, t, columns);
}

/// The right rows without a match, near.
#[verifier::spinoff_prover]
proof fn alone_near(
    left: nat,
    c: Table,
    d: Table,
    right_keys: Seq<Seq<RowKey>>,
    matches: Seq<Seq<int>>,
    names: Map<Text, Text>,
    columns: Columns,
)
    requires
        tables_near(c, d, before_names(names, columns)),
    ensures
        tables_near(
            right_alone(left, c, right_keys, matches, names),
            right_alone(left, d, right_keys, matches, names),
            columns,
        ),
{
    hide(near);
    hide(before_names);
    hide(renamed);
    let stays = |j: int|
        right_keys[j].len() > 0 && !exists|i: int|
            0 <= i < left && (#[trigger] matches[i]).contains(j);
    let rows = all_rows(c).filter(stays);
    assert(all_rows(d) =~= all_rows(c));
    all_there(c);
    all_kept(all_rows(c), stays, below(c.len()));
    let (s, t) = (
        right_alone(left, c, right_keys, matches, names),
        right_alone(left, d, right_keys, matches, names),
    );
    assert(s == rows.map_values(|j: int| Tuple { row: renamed(c[j].row, names), ..c[j] }));
    assert(t == rows.map_values(|j: int| Tuple { row: renamed(d[j].row, names), ..d[j] }));
    assert forall|k: int| 0 <= k < s.len() implies near((#[trigger] s[k]).row, t[k].row, columns)
        && s[k].behind == t[k].behind by {
        lemma_one(rows, below(c.len()), k);
        let j = rows[k];
        assert(near(c[j].row, d[j].row, before_names(names, columns)));
        renamed_near(c[j].row, d[j].row, names, columns);
    }
}

/// What the right side of a join is asked for beyond what its own terms ask:
/// nothing where its rows do not go on.
pub open spec fn right_goes_on(
    kind: JoinKind,
    names: Map<Text, Text>,
    columns: Columns,
) -> Columns {
    if kind is Semi || kind is Anti {
        Columns::none()
    } else {
        before_names(names, columns)
    }
}

/// `join`.
#[verifier::spinoff_prover]
pub proof fn join_rows(
    kind: JoinKind,
    a: Table,
    b: Table,
    c: Table,
    d: Table,
    left_by: KeyedBy,
    right_by: KeyedBy,
    condition: Option<Says>,
    names: Map<Text, Text>,
    clash: Clash,
    columns: Columns,
    left_own: Columns,
    right_own: Columns,
    at: Scope,
)
    requires
        all_heed(left_by.terms, left_own),
        all_heed(right_by.terms, right_own),
        condition matches Some(says) ==> sides_heed(says, left_own, right_own),
        tables_near(a, b, columns.and(left_own)),
        tables_near(c, d, right_goes_on(kind, names, columns).and(right_own)),
    ensures
        fates_near(
            join(kind, a, c, left_by, right_by, condition, names, clash, at),
            join(kind, b, d, left_by, right_by, condition, names, clash, at),
            columns,
        ),
{
    hide(tables_near);
    hide(all_heed);
    hide(side_keys);
    hide(matched);
    hide(pairs_of);
    hide(right_alone);
    hide(before_names);
    hide(those);
    let goes_on = right_goes_on(kind, names, columns);
    join_is_that(kind, a, c, left_by, right_by, condition, names, clash, at);
    join_is_that(kind, b, d, left_by, right_by, condition, names, clash, at);
    fewer_near(a, b, columns.and(left_own), left_own);
    fewer_near(a, b, columns.and(left_own), columns);
    fewer_near(c, d, goes_on.and(right_own), right_own);
    fewer_near(c, d, goes_on.and(right_own), goes_on);
    keys_near(left_by, left_own, a, b, at.part(0));
    keys_near(right_by, right_own, c, d, at.part(1));
    assert(a.len() == b.len() && c.len() == d.len()) by {
        reveal(tables_near);
    }
    if let (Ok(left_keys), Ok(right_keys)) = (
        side_keys(left_by, a, at.part(0)),
        side_keys(right_by, c, at.part(1)),
    ) {
        let f = |i: int| matched(a, c, left_keys, right_keys, condition, i, at);
        let g = |i: int| matched(b, d, left_keys, right_keys, condition, i, at);
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] f(i) == g(i) by {
            matched_near(a, b, c, d, left_keys, right_keys, condition, left_own, right_own, i, at);
        }
        each_same(a.len(), f, g);
        if let Ok(matches) = each(a.len(), f) {
            crate::spent::each_is_there(a.len(), f);
            assert forall|i: int| 0 <= i < a.len() implies all(
                #[trigger] matches[i],
                below(c.len()),
            ) by {
                matched_below(a, c, left_keys, right_keys, condition, i, at);
                assert(f(i) == Ok::<_, Stop>(matches[i]));
            }
            all_there(a);
            assert(all_rows(b) =~= all_rows(a));
            let some = |i: int| matches[i].len() > 0;
            let none = |i: int| matches[i].len() == 0 && left_keys[i].len() > 0;
            all_kept(all_rows(a), some, below(a.len()));
            all_kept(all_rows(a), none, below(a.len()));
            those_near(a, b, all_rows(a).filter(some), columns);
            those_near(a, b, all_rows(a).filter(none), columns);
            if !(kind is Semi || kind is Anti) {
                pairs_near(a, b, c, d, matches, names, clash, columns);
                alone_near(a.len(), c, d, right_keys, matches, names, columns);
                let (p, q) = (
                    pairs_of(a, c, matches, names, clash).flatten(),
                    pairs_of(b, d, matches, names, clash).flatten(),
                );
                let (s, t) = (
                    those(a, all_rows(a).filter(none)),
                    those(b, all_rows(b).filter(none)),
                );
                let (x, y) = (
                    right_alone(a.len(), c, right_keys, matches, names),
                    right_alone(b.len(), d, right_keys, matches, names),
                );
                after_near(p, q, s, t, columns);
                after_near(p, q, x, y, columns);
                after_near(p + s, q + t, x, y, columns);
            }
        }
    }
}

} // verus!
