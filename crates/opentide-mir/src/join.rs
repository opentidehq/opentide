//! `join`: "pairs of rows equal on every `on` pair for which `where` is
//! true", "and the unmatched rows of their side" (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_opens, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Fate, Scope as Sees, Stop, Table, Tuple, both as formal_both, each, each_row, taken,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::join_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{RowKey, Says, all_rows, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, says, table as formal_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, paired, renamed as formal_renamed, share, side_keys};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{Clash, JoinKind, ListKey, MissingKey};

use crate::budget::Budget;
use crate::by_key::how_missing;
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here, lemma_joined};
use crate::given::{Ended, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lemma_open_both};
#[cfg(verus_keep_ghost)]
use crate::grouping::{are_rows, ints_of};
use crate::merging::{both, renamed};
use crate::module::Plan;
use crate::option::word;
#[cfg(verus_keep_ghost)]
use crate::parted::test_if;
#[cfg(verus_keep_ghost)]
use crate::plans::is_table;
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::rows::to_table;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::sides::{
    Both, all_keys, all_matches, all_rows_of, both_of, is_paired, of_match, of_matches, of_side,
    side_by, sides_by, to_all_keys, to_matches,
};
use crate::sides::{Pairing, every_match, keys_of_side};
use crate::size::hold_pairs;
use crate::table::{Line, same_line};
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
#[cfg(verus_keep_ghost)]
use crate::view::{chosen, module_of, named, plan_of, renames_of};

verus! {

/// Which rows are picked.
#[cfg(verus_keep_ghost)]
type Picks = spec_fn(int) -> bool;

/// The right rows with their columns' new names.
spec fn others(right: Table, names: Map<Text, Text>) -> Table {
    right.map_values(|t: Tuple| Tuple { row: formal_renamed(t.row, names), ..t })
}

/// A left row with a right one.
spec fn pair(left: Tuple, other: Tuple, clash: Clash) -> Tuple {
    Tuple { row: paired(left.row, other.row, clash), behind: left.behind.union(other.behind) }
}

/// A left row with each right one it matches.
spec fn pairs_of(left: Tuple, others: Table, found: Seq<int>, clash: Clash) -> Table {
    found.map_values(|j: int| pair(left, others[j], clash))
}

/// Those of every left row.
spec fn each_pair(left: Table, others: Table, found: Seq<Seq<int>>, clash: Clash) -> Seq<Table> {
    Seq::new(left.len(), |i: int| pairs_of(left[i], others, found[i], clash))
}

/// The rows of a table that are picked.
spec fn picked(table: Table, is: spec_fn(int) -> bool) -> Table {
    those(table, all_rows(table).filter(is))
}

/// Which left rows match one.
spec fn matching(found: Seq<Seq<int>>) -> spec_fn(int) -> bool {
    |i: int| found[i].len() > 0
}

/// Which left rows match none, and did not go.
spec fn lonely(of: Both, found: Seq<Seq<int>>) -> spec_fn(int) -> bool {
    |i: int| found[i].len() == 0 && of.left_keys[i].len() > 0
}

/// Whether one of the first left rows matches this one.
#[verifier::opaque]
spec fn reached(found: Seq<Seq<int>>, n: int, j: int) -> bool {
    exists|i: int| 0 <= i < n && (#[trigger] found[i]).contains(j)
}

/// Which right rows match none, and did not go.
spec fn unreached(of: Both, found: Seq<Seq<int>>) -> spec_fn(int) -> bool {
    |j: int| of.right_keys[j].len() > 0 && !reached(found, of.left.len() as int, j)
}

/// The rows of a join, from its matches.
spec fn put_together(
    kind: JoinKind,
    of: Both,
    names: Map<Text, Text>,
    clash: Clash,
    found: Seq<Seq<int>>,
) -> Table {
    let others = others(of.right, names);
    let pairs = each_pair(of.left, others, found, clash).flatten();
    match kind {
        JoinKind::Inner => pairs,
        JoinKind::Left => pairs + picked(of.left, lonely(of, found)),
        JoinKind::Right => pairs + picked(others, unreached(of, found)),
        JoinKind::Full => pairs + picked(of.left, lonely(of, found)) + picked(
            others,
            unreached(of, found),
        ),
        JoinKind::Semi => picked(of.left, matching(found)),
        JoinKind::Anti => picked(of.left, lonely(of, found)),
    }
}

/// `join`, of two tables.
spec fn joined(f: World, p: Plan, left: Table, right: Table, s: Sees) -> Fate<Table> {
    match p {
        Plan::Join { kind, condition, names, clash, .. } => nodes::join(
            kind,
            left,
            right,
            side_by(f, p, true),
            side_by(f, p, false),
            says(f, test_if(condition)),
            named(renames_of(names)),
            taken(f.env, chosen(clash)),
            s.part(9),
        ),
        _ => arbitrary(),
    }
}

/// The matches of a pair of rows are those the definition finds.
#[verifier::spinoff_prover]
proof fn lemma_matches(
    f: World,
    p: Plan,
    (left, right): (Table, Table),
    (left_keys, right_keys): (Seq<Seq<RowKey>>, Seq<Seq<RowKey>>),
    condition: Option<Says>,
    at: Sees,
)
    requires
        p matches Plan::Join { condition: own, .. } && condition == says(f, test_if(own)),
    ensures
        each(
            left.len(),
            |i: int|
                each_row(
                    right.len(),
                    |j: int|
                        if !share(left_keys[i], right_keys[j]) {
                            Ok(Seq::empty())
                        } else {
                            match condition {
                                None => Ok(seq![j]),
                                Some(says) => match says(
                                    at.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                        "left"@,
                                        left[i].row,
                                    ).beside("right"@, right[j].row),
                                ) {
                                    Ok(Truth::True) => Ok(seq![j]),
                                    Ok(_) => Ok(Seq::empty()),
                                    Err(stop) => Err(stop),
                                },
                            }
                        },
                ),
        ) == each(
            left.len(),
            of_matches(p, Both { left, right, left_keys, right_keys })(f, at.part(2)),
        ),
{
    reveal(says);
    broadcast use {each_same, each_row_same};

    let of = Both { left, right, left_keys, right_keys };
    let theirs = |i: int|
        each_row(
            right.len(),
            |j: int|
                if !share(left_keys[i], right_keys[j]) {
                    Ok(Seq::empty())
                } else {
                    match condition {
                        None => Ok(seq![j]),
                        Some(says) => match says(
                            at.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                "left"@,
                                left[i].row,
                            ).beside("right"@, right[j].row),
                        ) {
                            Ok(Truth::True) => Ok(seq![j]),
                            Ok(_) => Ok(Seq::empty()),
                            Err(stop) => Err(stop),
                        },
                    }
                },
        );
    let ours = of_matches(p, of)(f, at.part(2));
    assert forall|i: int| 0 <= i < left.len() implies #[trigger] theirs(i) == ours(i) by {
        let inner = |j: int|
            if !share(left_keys[i], right_keys[j]) {
                Ok(Seq::empty())
            } else {
                match condition {
                    None => Ok(seq![j]),
                    Some(says) => match says(
                        at.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                            "left"@,
                            left[i].row,
                        ).beside("right"@, right[j].row),
                    ) {
                        Ok(Truth::True) => Ok(seq![j]),
                        Ok(_) => Ok(Seq::empty()),
                        Err(stop) => Err(stop),
                    },
                }
            };
        let mine = of_match(p, of, i)(f, at.part(2).part(i as nat));
        assert forall|j: int| 0 <= j < right.len() implies #[trigger] inner(j) == mine(j) by {}
        assert(each_row(right.len(), inner) == each_row(right.len(), mine));
    }
    assert(each(left.len(), theirs) == each(left.len(), ours));
}

/// Whether every match is a row of a table with `n`.
spec fn within(found: Seq<Seq<int>>, n: int) -> bool {
    forall|i: int, k: int|
        0 <= i < found.len() && 0 <= k < found[i].len() ==> 0 <= #[trigger] found[i][k] < n
}

/// The right rows matched among the first `n` are among them.
proof fn lemma_match_within(f: World, p: Plan, of: Both, i: int, s: Sees, n: nat)
    ensures
        each_row(n, of_match(p, of, i)(f, s)) matches Ok(rows) ==> forall|k: int|
            0 <= k < rows.len() ==> 0 <= #[trigger] rows[k] < n,
    decreases n,
{
    if n > 0 {
        lemma_match_within(f, p, of, i, s, (n - 1) as nat);
    }
}

/// Those of every left row are right rows.
proof fn lemma_within(f: World, p: Plan, of: Both, s: Sees, n: nat)
    ensures
        each(n, of_matches(p, of)(f, s)) matches Ok(found) ==> found.len() == n && within(
            found,
            of.right.len() as int,
        ),
    decreases n,
{
    if n > 0 {
        lemma_within(f, p, of, s, (n - 1) as nat);
        lemma_match_within(f, p, of, n - 1, s.part((n - 1) as nat), of.right.len());
    }
}

/// Rows picked by tests that agree on them are the same.
proof fn lemma_picked(table: Table, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < table.len() ==> #[trigger] a(i) == b(i),
    ensures
        picked(table, a) == picked(table, b),
{
    lemma_filtered(all_rows(table), a, b);
}

/// Numbers picked by tests that agree on them are the same.
proof fn lemma_filtered(of: Seq<int>, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> a(#[trigger] of[i]) == b(of[i]),
    ensures
        of.filter(a) == of.filter(b),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let front = of.drop_last();
        assert forall|i: int| 0 <= i < front.len() implies a(#[trigger] front[i]) == b(
            front[i],
        ) by {
            assert(front[i] == of[i]);
        }
        lemma_filtered(front, a, b);
        assert(of.last() == of[of.len() - 1]);
    }
}

/// The rows of a join are put together from its matches.
#[verifier::spinoff_prover]
proof fn lemma_join(f: World, p: Plan, left: Table, right: Table, s: Sees)
    ensures
        p matches Plan::Join { kind, names, clash, .. } ==> joined(f, p, left, right, s) == match (
            each(left.len(), of_side(p, true, left)(f, s.part(9).part(0))),
            each(right.len(), of_side(p, false, right)(f, s.part(9).part(1))),
        ) {
            (Err(stop), _) => Err(stop),
            (_, Err(stop)) => Err(stop),
            (Ok(left_keys), Ok(right_keys)) => {
                let of = Both { left, right, left_keys, right_keys };
                match each(left.len(), of_matches(p, of)(f, s.part(9).part(2))) {
                    Err(stop) => Err(stop),
                    Ok(found) => Ok(
                        put_together(
                            kind,
                            of,
                            named(renames_of(names)),
                            taken(f.env, chosen(clash)),
                            found,
                        ),
                    ),
                }
            },
        },
{
    reveal(nodes::join);
    crate::sides::lemma_side_keys(f, p, true, left, s.part(9).part(0));
    crate::sides::lemma_side_keys(f, p, false, right, s.part(9).part(1));
    if let Plan::Join { kind, names, clash, condition, .. } = p {
        let keys = (
            side_keys(side_by(f, p, true), left, s.part(9).part(0)),
            side_keys(side_by(f, p, false), right, s.part(9).part(1)),
        );
        if let (Ok(left_keys), Ok(right_keys)) = keys {
            let of = Both { left, right, left_keys, right_keys };
            let at = s.part(9);
            lemma_matches(
                f,
                p,
                (left, right),
                (left_keys, right_keys),
                says(f, test_if(condition)),
                at,
            );
            lemma_within(f, p, of, at.part(2), left.len());
            if let Ok(found) = each(left.len(), of_matches(p, of)(f, s.part(9).part(2))) {
                let to = named(renames_of(names));
                let clash = taken(f.env, chosen(clash));
                lemma_put(of, to, clash, found);
                let other = |j: int| formal_renamed(right[j].row, to);
                let pairs = Seq::new(
                    left.len(),
                    |i: int|
                        found[i].map_values(
                            |j: int|
                                Tuple {
                                    row: paired(left[i].row, other(j), clash),
                                    behind: left[i].behind.union(right[j].behind),
                                },
                        ),
                ).flatten();
                let with_match = those(left, all_rows(left).filter(|i: int| found[i].len() > 0));
                let without = those(
                    left,
                    all_rows(left).filter(|i: int| found[i].len() == 0 && left_keys[i].len() > 0),
                );
                let alone = all_rows(right).filter(
                    |j: int|
                        right_keys[j].len() > 0 && !exists|i: int|
                            0 <= i < left.len() && (#[trigger] found[i]).contains(j),
                ).map_values(|j: int| Tuple { row: other(j), ..right[j] });
                assert(pairs == each_pair(left, others(right, to), found, clash).flatten());
                assert(with_match == picked(left, matching(found)));
                assert(without == picked(left, lonely(of, found)));
                assert(alone == picked(others(right, to), unreached(of, found)));
                assert(joined(f, p, left, right, s) is Ok);
                assert(joined(f, p, left, right, s) == Ok::<Table, Stop>(
                    match kind {
                        JoinKind::Inner => pairs,
                        JoinKind::Left => pairs + without,
                        JoinKind::Right => pairs + alone,
                        JoinKind::Full => pairs + without + alone,
                        JoinKind::Semi => with_match,
                        JoinKind::Anti => without,
                    },
                ));
            }
        }
    }
}

/// Each part of a join's rows, as the definition writes it.
#[verifier::spinoff_prover]
proof fn lemma_put(of: Both, names: Map<Text, Text>, clash: Clash, found: Seq<Seq<int>>)
    requires
        found.len() == of.left.len(),
        within(found, of.right.len() as int),
    ensures
        ({
            let (left, right) = (of.left, of.right);
            let other = |j: int| formal_renamed(right[j].row, names);
            &&& Seq::new(
                left.len(),
                |i: int|
                    found[i].map_values(
                        |j: int|
                            Tuple {
                                row: paired(left[i].row, other(j), clash),
                                behind: left[i].behind.union(right[j].behind),
                            },
                    ),
            ) == each_pair(left, others(right, names), found, clash)
            &&& all_rows(left).filter(|i: int| found[i].len() > 0) == all_rows(left).filter(
                matching(found),
            )
            &&& all_rows(left).filter(|i: int| found[i].len() == 0 && of.left_keys[i].len() > 0)
                == all_rows(left).filter(lonely(of, found))
            &&& all_rows(right).filter(
                |j: int|
                    of.right_keys[j].len() > 0 && !exists|i: int|
                        0 <= i < left.len() && (#[trigger] found[i]).contains(j),
            ).map_values(|j: int| Tuple { row: other(j), ..right[j] }) == picked(
                others(right, names),
                unreached(of, found),
            )
        }),
{
    let (left, right) = (of.left, of.right);
    let other = |j: int| formal_renamed(right[j].row, names);
    let renamed = others(right, names);
    let lines = Seq::new(
        left.len(),
        |i: int|
            found[i].map_values(
                |j: int|
                    Tuple {
                        row: paired(left[i].row, other(j), clash),
                        behind: left[i].behind.union(right[j].behind),
                    },
            ),
    );
    assert(lines =~= each_pair(left, renamed, found, clash)) by {
        assert forall|i: int| 0 <= i < left.len() implies #[trigger] lines[i] == pairs_of(
            left[i],
            renamed,
            found[i],
            clash,
        ) by {
            assert forall|k: int| 0 <= k < found[i].len() implies #[trigger] lines[i][k]
                == pairs_of(left[i], renamed, found[i], clash)[k] by {
                assert(0 <= found[i][k] < right.len());
            }
            assert(lines[i] =~= pairs_of(left[i], renamed, found[i], clash));
        }
    }
    lemma_filtered(all_rows(left), |i: int| found[i].len() > 0, matching(found));
    lemma_filtered(
        all_rows(left),
        |i: int| found[i].len() == 0 && of.left_keys[i].len() > 0,
        lonely(of, found),
    );
    let alone = |j: int|
        of.right_keys[j].len() > 0 && !exists|i: int|
            0 <= i < left.len() && (#[trigger] found[i]).contains(j);
    assert forall|j: int| #[trigger] alone(j) == unreached(of, found)(j) by {
        reveal(reached);
    }
    lemma_filtered(all_rows(right), alone, unreached(of, found));
    assert(all_rows(right) =~= all_rows(renamed));
    let stay = all_rows(right).filter(alone);
    assert(stay.map_values(|j: int| Tuple { row: other(j), ..right[j] }) =~= those(renamed, stay))
        by {
        assert forall|k: int| 0 <= k < stay.len() implies 0 <= #[trigger] stay[k] < right.len() by {
            all_rows(right).lemma_filter_contains_rev(alone, stay[k]);
        }
    }
}

} // verus!

/// Takes the steps of the pairs, where the join makes them.
#[verus_spec(r =>
    ensures
        r matches Err(why) ==> why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
)]
fn hold_found(
    budget: &Budget,
    kind: JoinKind,
    of: &Pairing<'_>,
    found: &Vec<Vec<usize>>,
) -> Result<(), Ended> {
    if matches!(kind, JoinKind::Semi | JoinKind::Anti) {
        return Ok(());
    }
    hold_pairs(budget, of.left, of.right, found)
}

/// The right rows with their columns' new names.
#[verus_spec(r =>
    ensures
        lines_of(r@) == others(lines_of(right@), named(renames_of(*names))),
)]
fn all_renamed(right: &Vec<Line>, names: &Vec<(String, String)>) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::with_capacity(right.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = others(lines_of(right@), named(renames_of(*names))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= right@.len(),
            out@.len() == i,
            all == others(lines_of(right@), named(renames_of(*names))),
            forall|k: int| 0 <= k < i ==> line_of(#[trigger] out@[k]) == all[k],
        decreases right@.len() - i,
    ))]
    while i < right.len() {
        proof! { assert(lines_of(right@)[i as int] == line_of(right@[i as int])); }
        out.push(Line::new(
            renamed(&right[i].row, names),
            right[i].behind.again(),
        ));
        i += 1;
    }
    proof! { assert(lines_of(out@) =~= all); }
    out
}

/// A left row with a right one.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => line_of(r) == pair(line_of(*left), line_of(*other), clash),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn one_pair(left: &Line, other: &Line, clash: Clash, budget: &Budget) -> Result<Line, Ended> {
    Ok(Line::new(
        both(&left.row, &other.row, clash),
        left.behind.with(&other.behind, budget)?,
    ))
}

/// Puts a left row with each right one it matches behind the others.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        are_rows(found@, others@.len() as int),
    ensures
        match r {
            Ok(()) => lines_of(final(out)@) == lines_of(old(out)@) + pairs_of(
                line_of(*left),
                lines_of(others@),
                ints_of(found@),
                clash,
            ),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn add_pairs(
    out: &mut Vec<Line>,
    left: &Line,
    others: &Vec<Line>,
    found: &Vec<usize>,
    clash: Clash,
    budget: &Budget,
) -> Result<(), Ended> {
    let mut k: usize = 0;
    proof_decl! {
        let ghost was = lines_of(out@);
        let ghost all = pairs_of(line_of(*left), lines_of(others@), ints_of(found@), clash);
    }
    proof! { assert(was + all.take(0) =~= was); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= found@.len(),
            are_rows(found@, others@.len() as int),
            all == pairs_of(line_of(*left), lines_of(others@), ints_of(found@), clash),
            lines_of(out@) == was + all.take(k as int),
        decreases found@.len() - k,
    ))]
    while k < found.len() {
        proof_decl! { let ghost before = lines_of(out@); }
        let one = one_pair(left, &others[found[k]], clash, budget)?;
        proof! {
            assert(lines_of(others@)[found@[k as int] as int] == line_of(
                others@[found@[k as int] as int]));
            assert(ints_of(found@)[k as int] == found@[k as int] as int);
            assert(line_of(one) == all[k as int]);
        }
        out.push(one);
        proof! {
            assert(lines_of(out@) =~= before.push(all[k as int]));
            assert(was + all.take(k + 1) =~= before.push(all[k as int]));
        }
        k += 1;
    }
    proof! { assert(all.take(k as int) =~= all); }
    Ok(())
}

/// Each left row with each right one it matches.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        found@.len() == left@.len(),
        all_rows_of(found@, others@.len() as int),
    ensures
        match r {
            Ok(r) => lines_of(r@) == each_pair(
                lines_of(left@),
                lines_of(others@),
                all_matches(found@),
                clash,
            ).flatten(),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn all_pairs(
    left: &Vec<Line>,
    others: &Vec<Line>,
    found: &Vec<Vec<usize>>,
    clash: Clash,
    budget: &Budget,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = each_pair(
            lines_of(left@), lines_of(others@), all_matches(found@), clash);
    }
    proof! {
        assert(all.take(0) =~= Seq::empty());
        assert(lines_of(out@) =~= all.take(0).flatten());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= left@.len(),
            found@.len() == left@.len(),
            all_rows_of(found@, others@.len() as int),
            all == each_pair(lines_of(left@), lines_of(others@), all_matches(found@), clash),
            lines_of(out@) == all.take(i as int).flatten(),
        decreases left@.len() - i,
    ))]
    while i < left.len() {
        proof! {
            assert(all_matches(found@)[i as int] == ints_of(found@[i as int]@));
            assert(lines_of(left@)[i as int] == line_of(left@[i as int]));
            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
            all.take(i as int).lemma_flatten_push(all[i as int]);
        }
        add_pairs(&mut out, &left[i], others, &found[i], clash, budget)?;
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Ok(out)
}

/// The rows of a table that are picked.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(is): Ghost<Picks>,
    requires
        pick@.len() == table@.len(),
        forall|i: int| 0 <= i < table@.len() ==> #[trigger] pick@[i] == is(i),
    ensures
        lines_of(r@) == picked(lines_of(table@), is),
)]
fn some_of(table: &Vec<Line>, pick: &Vec<bool>) -> Vec<Line> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost all = all_rows(lines);
    }
    proof! {
        reveal(Seq::filter);
        assert(lines_of(out@) =~= those(lines, all.take(0).filter(is)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= table@.len(),
            pick@.len() == table@.len(),
            forall|i: int| 0 <= i < table@.len() ==> #[trigger] pick@[i] == is(i),
            lines == lines_of(table@),
            all == all_rows(lines),
            lines_of(out@) == those(lines, all.take(i as int).filter(is)),
        decreases table@.len() - i,
    ))]
    while i < table.len() {
        proof_decl! {
            let ghost was = lines_of(out@);
            let ghost some = all.take(i as int).filter(is);
        }
        proof! {
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == i);
            assert(pick@[i as int] == is(i as int));
            assert(those(lines, some.push(i as int)) =~= those(lines, some).push(lines[i as int]));
        }
        if pick[i] {
            out.push(same_line(&table[i]));
            proof! { assert(lines_of(out@) =~= was.push(lines[i as int])); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// The left rows that match one, or those that match none and did not go.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_paired(*of),
        found@.len() == of.left@.len(),
    ensures
        lines_of(r@) == picked(
            lines_of(of.left@),
            if matched {
                matching(all_matches(found@))
            } else {
                lonely(both_of(*of), all_matches(found@))
            },
        ),
)]
fn left_rows(of: &Pairing<'_>, found: &Vec<Vec<usize>>, matched: bool) -> Vec<Line> {
    let mut pick: Vec<bool> = Vec::with_capacity(found.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost is = if matched {
            matching(all_matches(found@))
        } else {
            lonely(both_of(*of), all_matches(found@))
        };
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            pick@.len() == i,
            is_paired(*of),
            found@.len() == of.left@.len(),
            is == if matched {
                matching(all_matches(found@))
            } else {
                lonely(both_of(*of), all_matches(found@))
            },
            forall|k: int| 0 <= k < i ==> #[trigger] pick@[k] == is(k),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof! {
            assert(all_matches(found@)[i as int] == ints_of(found@[i as int]@));
            assert(both_of(*of).left_keys[i as int] == crate::keyed::row_keys_of(
                of.left_keys@[i as int]@));
        }
        pick.push(if matched {
            !found[i].is_empty()
        } else {
            found[i].is_empty() && !of.left_keys[i].is_empty()
        });
        i += 1;
    }
    proof_with! { Ghost(is) }
    some_of(of.left, &pick)
}

/// Marks the right rows that a left one matches.
#[verus_verify(spinoff_prover)]
#[verus_spec(
    requires
        are_rows(rows@, old(hit)@.len() as int),
    ensures
        final(hit)@.len() == old(hit)@.len(),
        forall|j: int| 0 <= j < old(hit)@.len() ==> #[trigger] final(hit)@[j] == (old(hit)@[j]
            || ints_of(rows@).contains(j)),
)]
fn mark(hit: &mut Vec<bool>, rows: &Vec<usize>) {
    let mut k: usize = 0;
    proof_decl! {
        let ghost was = hit@;
        let ghost all = ints_of(rows@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= rows@.len(),
            all == ints_of(rows@),
            hit@.len() == was.len(),
            are_rows(rows@, was.len() as int),
            forall|j: int| 0 <= j < was.len() ==> #[trigger] hit@[j] == (was[j] || exists|x: int|
                0 <= x < k && #[trigger] all[x] == j),
        decreases rows@.len() - k,
    ))]
    while k < rows.len() {
        proof_decl! { let ghost before = hit@; }
        hit.set(rows[k], true);
        proof! {
            assert(all[k as int] == rows@[k as int] as int);
            assert forall|j: int| 0 <= j < was.len() implies #[trigger] hit@[j] == (was[j]
                || exists|x: int| 0 <= x < k + 1 && #[trigger] all[x] == j) by {
                assert(before[j] == (was[j] || exists|x: int| 0 <= x < k && #[trigger] all[x] == j));
                if j == all[k as int] {
                    assert(hit@[j]);
                } else {
                    assert(hit@[j] == before[j]);
                    if exists|x: int| 0 <= x < k + 1 && #[trigger] all[x] == j {
                        let x = choose|x: int| 0 <= x < k + 1 && #[trigger] all[x] == j;
                        assert(x < k);
                    }
                }
            }
        }
        k += 1;
    }
}

/// Which right rows are matched.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_rows_of(found@, n as int),
    ensures
        r@.len() == n,
        forall|j: int| 0 <= j < n ==> #[trigger] r@[j] == reached(
            all_matches(found@),
            found@.len() as int,
            j,
        ),
)]
fn all_hit(found: &Vec<Vec<usize>>, n: usize) -> Vec<bool> {
    let mut hit: Vec<bool> = Vec::with_capacity(n);
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= n,
            hit@.len() == j,
            forall|k: int| 0 <= k < j ==> !#[trigger] hit@[k],
        decreases n - j,
    ))]
    while j < n {
        hit.push(false);
        j += 1;
    }
    let mut i: usize = 0;
    proof_decl! { let ghost all = all_matches(found@); }
    proof! { reveal(reached); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            hit@.len() == n,
            all_rows_of(found@, n as int),
            all == all_matches(found@),
            forall|j: int| 0 <= j < n ==> #[trigger] hit@[j] == reached(all, i as int, j),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        proof_decl! { let ghost was = hit@; }
        mark(&mut hit, &found[i]);
        proof! {
            reveal(reached);
            assert(all[i as int] == ints_of(found@[i as int]@));
            assert forall|j: int| 0 <= j < n implies #[trigger] hit@[j] == reached(all, i + 1, j) by {
                assert(was[j] == reached(all, i as int, j));
            }
        }
        i += 1;
    }
    hit
}

/// The right rows that match none and did not go.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_paired(*of),
        found@.len() == of.left@.len(),
        all_rows_of(found@, of.right@.len() as int),
        others@.len() == of.right@.len(),
    ensures
        lines_of(r@) == picked(
            lines_of(others@),
            unreached(both_of(*of), all_matches(found@)),
        ),
)]
fn right_rows(of: &Pairing<'_>, found: &Vec<Vec<usize>>, others: &Vec<Line>) -> Vec<Line> {
    let hit = all_hit(found, of.right.len());
    let mut pick: Vec<bool> = Vec::with_capacity(hit.len());
    let mut j: usize = 0;
    proof_decl! { let ghost is = unreached(both_of(*of), all_matches(found@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= hit@.len(),
            pick@.len() == j,
            is_paired(*of),
            found@.len() == of.left@.len(),
            hit@.len() == of.right@.len(),
            is == unreached(both_of(*of), all_matches(found@)),
            forall|j: int| 0 <= j < hit@.len() ==> #[trigger] hit@[j] == reached(
                all_matches(found@),
                found@.len() as int,
                j,
            ),
            forall|k: int| 0 <= k < j ==> #[trigger] pick@[k] == is(k),
        decreases hit@.len() - j,
    ))]
    while j < hit.len() {
        proof! {
            assert(both_of(*of).left.len() == found@.len());
            assert(both_of(*of).right_keys[j as int] == crate::keyed::row_keys_of(
                of.right_keys@[j as int]@));
        }
        pick.push(!of.right_keys[j].is_empty() && !hit[j]);
        j += 1;
    }
    proof_with! { Ghost(is) }
    some_of(others, &pick)
}

/// The rows of a join, from its matches.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_paired(*of),
        found@.len() == of.left@.len(),
        all_rows_of(found@, of.right@.len() as int),
    ensures
        match r {
            Ok(r) => lines_of(r@) == put_together(
                kind,
                both_of(*of),
                named(renames_of(*names)),
                clash,
                all_matches(found@),
            ),
            Err(why) => why == Ended::Lacks(Lacks::Budget),
        },
)]
fn assembled(
    kind: JoinKind,
    of: &Pairing<'_>,
    names: &Vec<(String, String)>,
    clash: Clash,
    found: &Vec<Vec<usize>>,
    budget: &Budget,
) -> Result<Vec<Line>, Ended> {
    if matches!(kind, JoinKind::Semi) {
        return Ok(left_rows(of, found, true));
    }
    if matches!(kind, JoinKind::Anti) {
        return Ok(left_rows(of, found, false));
    }
    let others = all_renamed(of.right, names);
    proof! { assert(lines_of(others@).len() == of.right@.len()); }
    let mut out = all_pairs(of.left, &others, found, clash, budget)?;
    if matches!(kind, JoinKind::Left | JoinKind::Full) {
        let mut more = left_rows(of, found, false);
        proof! { assert(lines_of(out@ + more@) =~= lines_of(out@) + lines_of(more@)); }
        out.append(&mut more);
    }
    if matches!(kind, JoinKind::Right | JoinKind::Full) {
        let mut more = right_rows(of, found, &others);
        proof! { assert(lines_of(out@ + more@) =~= lines_of(out@) + lines_of(more@)); }
        out.append(&mut more);
    }
    Ok(out)
}

/// The key options of a node.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Join,
    ensures
        match r {
            Ok(how) => sides_by(*w, *p, how),
            Err(Ended::Lacks(what)) => crate::given::lacking(*w.env, what),
            Err(_) => false,
        },
)]
fn how_sided(w: &Here<'_>, p: &Plan) -> Result<(MissingKey, ListKey), Ended> {
    let Plan::Join { missing, list, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let missing = how_missing(w, missing)?;
    let list: ListKey = word(w.env, list)?;
    proof! {
        reveal(sides_by);
        assert forall|f: World| #[trigger] suits(*w, f) implies extends(f.env, given_by(*w.env)) by {}
    }
    Ok((missing, list))
}

/// `join`, of two tables.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Join,
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            #[trigger] joined(f, *p, lines_of(left@), lines_of(right@), s),
        ),
    decreases w.left, *p, 3nat,
)]
fn join_made(
    w: &Here<'_>,
    p: &Plan,
    left: &Vec<Line>,
    right: &Vec<Line>,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Join {
        kind, names, clash, ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let how = how_sided(w, p)?;
    let clash: Clash = word(w.env, clash)?;
    let one = keys_of_side(w, p, how, true, left, at);
    let two = keys_of_side(w, p, how, false, right, at);
    proof_decl! {
        let ghost (a, b) = (to_all_keys(one), to_all_keys(two));
        let ghost (x, y) = (lines_of(left@), lines_of(right@));
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            a,
            each(x.len(), of_side(*p, true, x)(f, s.part(9).part(0))),
        ) && agrees(*w, b, each(y.len(), of_side(*p, false, y)(f, s.part(9).part(1))))
            && extends(f.env, given_by(*w.env)) by {
            assert(is_here(*w, at, f, s.part(9).part(0)));
            assert(is_here(*w, at, f, s.part(9).part(1)));
        }
    }
    let (left_keys, right_keys) = match (one, two) {
        (Ok(one), Ok(two)) => (one, two),
        (Err(why), _) | (_, Err(why)) => {
            proof! {
                assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                    *w,
                    Err(why),
                    #[trigger] joined(f, *p, x, y, s),
                ) by {
                    lemma_join(f, *p, x, y, s);
                }
            }
            return Err(why);
        }
    };
    let of = Pairing {
        left,
        right,
        left_keys,
        right_keys,
    };
    let found = every_match(w, p, &of, at);
    proof_decl! { let ghost given = to_matches(found); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            each(x.len(), of_matches(*p, both_of(of))(f, s.part(9).part(2))),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(2)));
        }
    }
    let r = match found {
        Err(why) => Err(why),
        Ok(found) => match hold_found(w.budget, *kind, &of, &found) {
            Err(why) => Err(why),
            Ok(()) => assembled(*kind, &of, names, clash, &found, w.budget),
        },
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] joined(f, *p, x, y, s),
        ) by {
            lemma_join(f, *p, x, y, s);
        }
    }
    r
}

/// "Pairs of rows equal on every `on` pair for which `where` is true."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Join,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 4nat,
)]
pub(crate) fn join(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Join { left, right, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    let one = table(w, left, at);
    let two = table(w, right, at);
    proof_decl! { let ghost (a, b) = (to_table(one), to_table(two)); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            a,
            formal_table(f, plan_of(**left), s.part(0)),
        ) && agrees(*w, b, formal_table(f, plan_of(**right), s.part(1))) by {
            assert(is_here(*w, at, f, s.part(0)));
            assert(is_here(*w, at, f, s.part(1)));
        }
    }
    let r = match crate::family::both(one, two) {
        Ok((one, two)) => join_made(w, p, &one, &two, at),
        Err(why) => Err(why),
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] formal_table(f, plan_of(*p), s),
        ) by {
            join_is(f, plan_of(*p), s);
            assert(is_here(*w, at, f, s.part(0)));
            lemma_joined(
                *w,
                a,
                b,
                formal_table(f, plan_of(**left), s.part(0)),
                formal_table(f, plan_of(**right), s.part(1)),
            );
            if a is Ok && b is Ok {
                assert(agrees(*w, to_table(r), joined(f, *p, a->Ok_0, b->Ok_0, s)));
            }
        }
    }
    r
}
