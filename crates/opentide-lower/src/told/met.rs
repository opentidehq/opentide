//! What an inner or a left `join` with a condition gives: a row for each two rows that are a
//! pair by their keys and of which the condition holds.
//!
//! What is proved ([`lemma_join_met`]): of each left row, one after the other, each right row
//! that it meets, laid beside it, and then for a left join those that meet none. The condition
//! reads the two as its sides `left` and `right`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Table, both, each, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{join_is, side_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{KeyedBy, RowKey, Says, all_rows, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, paired, renamed, share, side_keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Clash, JoinKind, ListKey, MissingKey};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::joined::{
    is_pair, lemma_no_names, lemma_numbers, lemma_passed_numbers, lemma_share, lemma_side_keys,
    lemma_side_reads, missing_is, one_key, read_keys,
};
#[cfg(verus_keep_ghost)]
use super::rows::within;
#[cfg(verus_keep_ghost)]
use super::*;

verus! {

/// Where the condition of a join is read: beside a row of each side, and on none.
pub open spec fn between(at: Scope, left: Record, right: Record) -> Scope {
    Scope { row: Record::empty(), ..at }.beside("left"@, left).beside("right"@, right)
}

/// Two rows as one, with what is behind both.
pub open spec fn as_one(a: Tuple, b: Tuple, clash: Clash) -> Tuple {
    Tuple { row: paired(a.row, b.row, clash), behind: a.behind.union(b.behind) }
}

/// Each left row with each right row that it meets.
pub open spec fn met(
    left: Table,
    right: Table,
    meets: spec_fn(Record, Record) -> bool,
    clash: Clash,
) -> Table {
    Seq::new(
        left.len(),
        |i: int|
            kept(right, |row: Record| meets(left[i].row, row)).map_values(
                |r: Tuple| as_one(left[i], r, clash),
            ),
    ).flatten()
}

/// Whether a condition, where there is one, tells of two rows whether it holds of them.
pub open spec fn tells_between(
    w: World,
    condition: Option<means::Predicate>,
    at: Scope,
    left: Record,
    right: Record,
    holds: bool,
) -> bool {
    match condition {
        Some(p) => tells(w, p, between(at, left, right), holds),
        None => holds,
    }
}

/// The right rows that one left row meets.
proof fn lemma_met_by(
    one: Record,
    right: Table,
    left_key: Seq<RowKey>,
    right_keys: Seq<Seq<RowKey>>,
    condition: Option<Says>,
    here: Scope,
    meets: spec_fn(Record) -> bool,
) -> (of: Seq<int>)
    requires
        forall|j: int|
            0 <= j < right.len() ==> meets(#[trigger] right[j].row) == (share(
                left_key,
                right_keys[j],
            ) && match condition {
                Some(says) => says(
                    here.on(j as nat, Seq::empty()).beside("left"@, one).beside(
                        "right"@,
                        right[j].row,
                    ),
                ) == Ok::<Truth, Stop>(Truth::True),
                None => true,
            }),
        forall|j: int|
            0 <= j < right.len() && share(left_key, #[trigger] right_keys[j]) ==> (
            condition matches Some(says) ==> says(
                here.on(j as nat, Seq::empty()).beside("left"@, one).beside("right"@, right[j].row),
            ) is Ok),
    ensures
        those(right, of) == kept(right, meets),
        each_row(
            right.len(),
            |j: int|
                if !share(left_key, right_keys[j]) {
                    Ok(Seq::empty())
                } else {
                    match condition {
                        None => Ok(seq![j]),
                        Some(says) => match says(
                            here.on(j as nat, Seq::empty()).beside("left"@, one).beside(
                                "right"@,
                                right[j].row,
                            ),
                        ) {
                            Ok(Truth::True) => Ok(seq![j]),
                            Ok(_) => Ok(Seq::empty()),
                            Err(stop) => Err(stop),
                        },
                    }
                },
        ) == Ok::<Seq<int>, Stop>(of),
{
    let f = |j: int|
        if !share(left_key, right_keys[j]) {
            Ok(Seq::empty())
        } else {
            match condition {
                None => Ok(seq![j]),
                Some(says) => match says(
                    here.on(j as nat, Seq::empty()).beside("left"@, one).beside(
                        "right"@,
                        right[j].row,
                    ),
                ) {
                    Ok(Truth::True) => Ok(seq![j]),
                    Ok(_) => Ok(Seq::empty()),
                    Err(stop) => Err(stop),
                },
            }
        };
    let passes = |j: int| meets(right[j].row);
    assert forall|j: int| 0 <= j < right.len() implies #[trigger] f(j) == Ok::<Seq<int>, Stop>(
        if passes(j) {
            seq![j]
        } else {
            Seq::empty()
        },
    ) by {
        assert(meets(right[j].row) == passes(j));
        assert(share(left_key, right_keys[j]) || !share(left_key, right_keys[j]));
    }
    lemma_passed_numbers(right.len(), passes, f);
    assert(all_rows(right) =~= Seq::new(right.len(), |i: int| i));
    lemma_numbers(right, passes, meets);
    all_rows(right).filter(passes)
}

/// The left rows that meet no right row.
pub open spec fn alone(left: Table, right: Table, meets: spec_fn(Record, Record) -> bool) -> Table {
    kept(left, |one: Record| kept(right, |row: Record| meets(one, row)).len() == 0)
}

/// Each left row with each right row that it meets, and for a left join those that meet none
/// behind them.
pub open spec fn met_as(
    kind: JoinKind,
    left: Table,
    right: Table,
    meets: spec_fn(Record, Record) -> bool,
    clash: Clash,
) -> Table {
    if kind is Left {
        met(left, right, meets, clash) + alone(left, right, meets)
    } else {
        met(left, right, meets, clash)
    }
}

/// The rows of an inner or a left join, by what each left row matches.
proof fn lemma_inner_pairs(
    kind: JoinKind,
    a: Table,
    b: Table,
    left_by: KeyedBy,
    right_by: KeyedBy,
    test: Option<Says>,
    names: Map<Text, Text>,
    way: Clash,
    own: Scope,
    matches: Seq<Seq<int>>,
)
    requires
        kind is Inner || kind is Left,
        side_keys(left_by, a, own.part(0)) is Ok,
        side_keys(right_by, b, own.part(1)) is Ok,
        each(
            a.len(),
            |i: int|
                each_row(
                    b.len(),
                    |j: int|
                        if !share(
                            side_keys(left_by, a, own.part(0))->Ok_0[i],
                            side_keys(right_by, b, own.part(1))->Ok_0[j],
                        ) {
                            Ok(Seq::empty())
                        } else {
                            match test {
                                None => Ok(seq![j]),
                                Some(says) => match says(
                                    own.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                        "left"@,
                                        a[i].row,
                                    ).beside("right"@, b[j].row),
                                ) {
                                    Ok(Truth::True) => Ok(seq![j]),
                                    Ok(_) => Ok(Seq::empty()),
                                    Err(stop) => Err(stop),
                                },
                            }
                        },
                ),
        ) == Ok::<Seq<Seq<int>>, Stop>(matches),
    ensures
        nodes::join(kind, a, b, left_by, right_by, test, names, way, own) == Ok::<Table, Stop>(
            {
                let pairs = Seq::new(
                    a.len(),
                    |i: int|
                        matches[i].map_values(
                            |j: int|
                                Tuple {
                                    row: paired(a[i].row, renamed(b[j].row, names), way),
                                    behind: a[i].behind.union(b[j].behind),
                                },
                        ),
                ).flatten();
                if kind is Left {
                    pairs + those(
                        a,
                        all_rows(a).filter(
                            |i: int|
                                matches[i].len() == 0 && side_keys(
                                    left_by,
                                    a,
                                    own.part(0),
                                )->Ok_0[i].len() > 0,
                        ),
                    )
                } else {
                    pairs
                }
            },
        ),
{
    reveal(nodes::join);
    let left_keys = side_keys(left_by, a, own.part(0))->Ok_0;
    let right_keys = side_keys(right_by, b, own.part(1))->Ok_0;
    let other = |j: int| renamed(b[j].row, names);
    let one = Seq::new(
        a.len(),
        |i: int|
            matches[i].map_values(
                |j: int|
                    Tuple {
                        row: paired(a[i].row, other(j), way),
                        behind: a[i].behind.union(b[j].behind),
                    },
            ),
    );
    let two = Seq::new(
        a.len(),
        |i: int|
            matches[i].map_values(
                |j: int|
                    Tuple {
                        row: paired(a[i].row, renamed(b[j].row, names), way),
                        behind: a[i].behind.union(b[j].behind),
                    },
            ),
    );
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] one[i] == two[i] by {
        assert(one[i] =~= two[i]);
    }
    assert(one =~= two);
    let (f, g) = (
        |i: int| matches[i].len() == 0 && left_keys[i].len() > 0,
        |i: int| matches[i].len() == 0 && side_keys(left_by, a, own.part(0))->Ok_0[i].len() > 0,
    );
    assert(f =~= g);
}

/// The same where a list as a key may be no value, and a left row without a key may stand
/// alone: the rows of an inner or a left join, where the terms of its keys have these values on the rows of each
/// side and its condition holds of two rows as `holds` says: each left row with each right row
/// whose keys are equal to its own and of which the condition holds, and for a left join each
/// left row that has none.
///
/// Of a condition it is asked only on rows that are in the two tables (`good_left`,
/// `good_right`).
pub proof fn lemma_join_keys(
    w: World,
    p: means::Plan,
    at: Scope,
    missing: MissingKey,
    lists: ListKey,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    holds: spec_fn(Record, Record) -> bool,
    good_left: spec_fn(Record) -> bool,
    good_right: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Join { kind, on, missing: written, list, condition, names, .. } && {
            &&& kind is Inner || (kind is Left && !(missing is Drop))
            &&& names == Map::<Text, Text>::empty()
            &&& taken(w.env, list) == lists && (lists is Whole || lists is Missing)
            &&& missing_is(w, written, missing)
            &&& forall|here: Scope, k: int|
                within(here, at) && good_left(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].0,
                    here,
                    left_values(here.row)[k],
                )
            &&& forall|here: Scope, k: int|
                within(here, at) && good_right(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].1,
                    here,
                    right_values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] left_values(row)).len() == on.len()
            &&& forall|row: Record| (#[trigger] right_values(row)).len() == on.len()
            &&& forall|a: Record, b: Record|
                good_left(a) && good_right(b) ==> #[trigger] tells_between(
                    w,
                    condition,
                    at,
                    a,
                    b,
                    holds(a, b),
                )
        },
        table(w, *p->Join_left, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_left(#[trigger] rows[i].row),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_right(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Join { kind, left, right, clash, .. } && table(w, p, at)
            == match both(table(w, *left, at.part(0)), table(w, *right, at.part(1))) {
            Err(stop) => Err(stop),
            Ok((a, b)) => Ok::<Table, Stop>(
                met_as(
                    kind,
                    a,
                    b,
                    |l: Record, r: Record|
                        is_pair(
                            missing,
                            read_keys(lists, left_values(l)),
                            read_keys(lists, right_values(r)),
                        ) && holds(l, r),
                    taken(w.env, clash),
                ),
            ),
        },
{
    join_is(w, p, at);
    if let means::Plan::Join {
        kind,
        left,
        right,
        on,
        missing: written,
        list,
        condition,
        names,
        clash,
        ..
    } = p {
        if let (Ok(a), Ok(b)) = (table(w, *left, at.part(0)), table(w, *right, at.part(1))) {
            let left_by = side_of(w, on, written, list, true);
            let right_by = side_of(w, on, written, list, false);
            assert(left_by.missing == missing && right_by.missing == missing) by {
                reveal(opentide_semantics::meaning::missing_key);
            }
            let own = at.part(9);
            let firsts = on.map_values(|pair: (means::Term, means::Term)| pair.0);
            let seconds = on.map_values(|pair: (means::Term, means::Term)| pair.1);
            assert forall|here: Scope, k: int|
                within(here, at) && good_left(here.row) && 0 <= k
                    < firsts.len() implies #[trigger] gives(
                w,
                firsts[k],
                here,
                left_values(here.row)[k],
            ) by {
                assert(gives(w, on[k].0, here, left_values(here.row)[k]));
            }
            assert forall|here: Scope, k: int|
                within(here, at) && good_right(here.row) && 0 <= k
                    < seconds.len() implies #[trigger] gives(
                w,
                seconds[k],
                here,
                right_values(here.row)[k],
            ) by {
                assert(gives(w, on[k].1, here, right_values(here.row)[k]));
            }
            lemma_side_reads(w, left_by, firsts, a, at, own.part(0), left_values, good_left);
            lemma_side_reads(w, right_by, seconds, b, at, own.part(1), right_values, good_right);
            lemma_side_keys(left_by, a, own.part(0), left_values);
            lemma_side_keys(right_by, b, own.part(1), right_values);
            let way = taken(w.env, clash);
            let meets = |l: Record, r: Record|
                is_pair(
                    missing,
                    read_keys(lists, left_values(l)),
                    read_keys(lists, right_values(r)),
                ) && holds(l, r);
            let left_keys = Seq::new(
                a.len(),
                |i: int| one_key(missing, read_keys(lists, left_values(a[i].row))),
            );
            let right_keys = Seq::new(
                b.len(),
                |i: int| one_key(missing, read_keys(lists, right_values(b[i].row))),
            );
            let test = opentide_semantics::meaning::says(w, condition);
            reveal(opentide_semantics::meaning::says);
            let row_of = |i: int|
                each_row(
                    b.len(),
                    |j: int|
                        if !share(left_keys[i], right_keys[j]) {
                            Ok(Seq::empty())
                        } else {
                            match test {
                                None => Ok(seq![j]),
                                Some(says) => match says(
                                    own.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                        "left"@,
                                        a[i].row,
                                    ).beside("right"@, b[j].row),
                                ) {
                                    Ok(Truth::True) => Ok(seq![j]),
                                    Ok(_) => Ok(Seq::empty()),
                                    Err(stop) => Err(stop),
                                },
                            }
                        },
                );
            assert forall|i: int| 0 <= i < a.len() implies (#[trigger] row_of(i) matches Ok(of)
                && those(b, of) == kept(b, |row: Record| meets(a[i].row, row))) by {
                let one = a[i].row;
                let here = own.part(2).part(i as nat);
                let some = |row: Record| meets(one, row);
                assert forall|j: int| 0 <= j < b.len() implies {
                    let there = here.on(j as nat, Seq::empty()).beside("left"@, one).beside(
                        "right"@,
                        #[trigger] b[j].row,
                    );
                    &&& some(b[j].row) == (share(left_keys[i], right_keys[j]) && match test {
                        Some(says) => says(there) == Ok::<Truth, Stop>(Truth::True),
                        None => true,
                    })
                    &&& test matches Some(says) ==> says(there) is Ok
                } by {
                    let two = b[j].row;
                    lemma_share(
                        missing,
                        read_keys(lists, left_values(one)),
                        read_keys(lists, right_values(two)),
                    );
                    let there = here.on(j as nat, Seq::empty()).beside("left"@, one).beside(
                        "right"@,
                        two,
                    );
                    assert(tells_between(w, condition, at, one, two, holds(one, two)));
                    if let Some(p) = condition {
                        reveal(tells);
                        assert(alike(there, between(at, one, two)));
                    }
                }
                assert forall|j: int|
                    0 <= j < b.len() && share(left_keys[i], #[trigger] right_keys[j]) implies (
                test matches Some(says) ==> says(
                    here.on(j as nat, Seq::empty()).beside("left"@, one).beside("right"@, b[j].row),
                ) is Ok) by {
                    assert(b[j].row == b[j].row);
                }
                let of = lemma_met_by(one, b, left_keys[i], right_keys, test, here, some);
            }
            lemma_each(a.len(), row_of);
            let matches = each(a.len(), row_of)->Ok_0;
            let pairs = Seq::new(
                a.len(),
                |i: int|
                    matches[i].map_values(
                        |j: int|
                            Tuple {
                                row: paired(a[i].row, renamed(b[j].row, names), way),
                                behind: a[i].behind.union(b[j].behind),
                            },
                    ),
            );
            let want = Seq::new(
                a.len(),
                |i: int|
                    kept(b, |row: Record| meets(a[i].row, row)).map_values(
                        |r: Tuple| as_one(a[i], r, way),
                    ),
            );
            assert forall|i: int| 0 <= i < a.len() implies #[trigger] pairs[i] == want[i] by {
                let of = kept(b, |row: Record| meets(a[i].row, row));
                assert(row_of(i) == Ok::<Seq<int>, Stop>(matches[i]));
                assert(those(b, matches[i]) == of);
                assert(of.len() == matches[i].len());
                assert forall|k: int| 0 <= k < of.len() implies #[trigger] pairs[i][k]
                    == want[i][k] by {
                    assert(of[k] == b[matches[i][k]]);
                    lemma_no_names(of[k].row);
                }
                assert(pairs[i] =~= want[i]);
            }
            assert(pairs =~= want);
            assert(each(a.len(), row_of) == Ok::<Seq<Seq<int>>, Stop>(matches));
            lemma_inner_pairs(kind, a, b, left_by, right_by, test, names, way, own, matches);
            if kind is Left {
                let none = |one: Record| kept(b, |row: Record| meets(one, row)).len() == 0;
                let passes = |i: int|
                    matches[i].len() == 0 && side_keys(left_by, a, own.part(0))->Ok_0[i].len() > 0;
                assert forall|i: int| 0 <= i < a.len() implies #[trigger] passes(i) == none(
                    a[i].row,
                ) by {
                    assert(row_of(i) == Ok::<Seq<int>, Stop>(matches[i]));
                    assert(those(b, matches[i]).len() == matches[i].len());
                    assert(left_keys[i].len() == 1);
                }
                lemma_numbers(a, passes, none);
            }
        }
    }
}

/// The rows of an inner or a left join, where the terms of its keys have these values on the rows of each
/// side and its condition holds of two rows as `holds` says: each left row with each right row
/// whose keys are equal to its own and of which the condition holds, and for a left join each
/// left row that has none.
///
/// Of a condition it is asked only on rows that are in the two tables (`good_left`,
/// `good_right`).
pub proof fn lemma_join_met(
    w: World,
    p: means::Plan,
    at: Scope,
    missing: MissingKey,
    left_values: spec_fn(Record) -> Seq<Value>,
    right_values: spec_fn(Record) -> Seq<Value>,
    holds: spec_fn(Record, Record) -> bool,
    good_left: spec_fn(Record) -> bool,
    good_right: spec_fn(Record) -> bool,
)
    requires
        p matches means::Plan::Join { kind, on, missing: written, list, condition, names, .. } && {
            &&& kind is Inner || (kind is Left && missing is Same)
            &&& names == Map::<Text, Text>::empty()
            &&& taken(w.env, list) is Whole
            &&& missing_is(w, written, missing)
            &&& forall|here: Scope, k: int|
                within(here, at) && good_left(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].0,
                    here,
                    left_values(here.row)[k],
                )
            &&& forall|here: Scope, k: int|
                within(here, at) && good_right(here.row) && 0 <= k < on.len() ==> #[trigger] gives(
                    w,
                    on[k].1,
                    here,
                    right_values(here.row)[k],
                )
            &&& forall|row: Record| (#[trigger] left_values(row)).len() == on.len()
            &&& forall|row: Record| (#[trigger] right_values(row)).len() == on.len()
            &&& forall|a: Record, b: Record|
                good_left(a) && good_right(b) ==> #[trigger] tells_between(
                    w,
                    condition,
                    at,
                    a,
                    b,
                    holds(a, b),
                )
        },
        table(w, *p->Join_left, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_left(#[trigger] rows[i].row),
        table(w, *p->Join_right, at.part(1)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> good_right(#[trigger] rows[i].row),
    ensures
        p matches means::Plan::Join { kind, left, right, clash, .. } && table(w, p, at)
            == match both(table(w, *left, at.part(0)), table(w, *right, at.part(1))) {
            Err(stop) => Err(stop),
            Ok((a, b)) => Ok::<Table, Stop>(
                met_as(
                    kind,
                    a,
                    b,
                    |l: Record, r: Record|
                        is_pair(missing, left_values(l), right_values(r)) && holds(l, r),
                    taken(w.env, clash),
                ),
            ),
        },
{
    lemma_join_keys(
        w,
        p,
        at,
        missing,
        ListKey::Whole,
        left_values,
        right_values,
        holds,
        good_left,
        good_right,
    );
    assert forall|values: Seq<Value>| #[trigger] read_keys(ListKey::Whole, values) == values by {
        assert(read_keys(ListKey::Whole, values) =~= values);
    }
    let whole = |l: Record, r: Record|
        is_pair(missing, left_values(l), right_values(r)) && holds(l, r);
    let listed = |l: Record, r: Record|
        is_pair(
            missing,
            read_keys(ListKey::Whole, left_values(l)),
            read_keys(ListKey::Whole, right_values(r)),
        ) && holds(l, r);
    assert(listed =~= whole);
}

} // verus!
