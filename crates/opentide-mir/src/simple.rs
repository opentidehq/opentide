//! What the nodes that read their input row by row give, as one family of rows
//! each, and the parts of them that read no term (specs/mir.md, "Plans").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Table, Tuple, each, each_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Reads, all_rows, passing, read_all, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, sets, terms, written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, staying, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_terms, nth_set, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, over};

#[cfg(verus_keep_ghost)]
use crate::table::paired;

verus! {

/// The names of the columns set.
pub open(crate) spec fn heads(set: Seq<(Text, means::Term)>) -> Seq<Text> {
    Seq::new(set.len(), |k: int| set[k].0)
}

/// The row with this number, where a predicate is true of it.
pub open(crate) spec fn passes(
    f: World,
    p: means::Predicate,
    own: Sees,
    rows: Table,
) -> spec_fn(int) -> Fate<Table> {
    |i: int|
        match pred(f, p, own.on(i as nat, rows[i].row)) {
            Ok(Truth::True) => Ok(seq![rows[i]]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        }
}

/// The row with this number and its new columns.
pub open(crate) spec fn mapped(
    f: World,
    set: Seq<(Text, means::Term)>,
    keep: Option<Seq<Text>>,
    drop: Seq<Text>,
    own: Sees,
    rows: Table,
) -> spec_fn(int) -> Fate<Table> {
    |i: int|
        match each(set.len(), nth_set(f, set, own.on(i as nat, rows[i].row))) {
            Ok(values) => Ok(
                seq![
                    Tuple {
                        row: over(staying(rows[i].row, keep, drop), paired(heads(set), values)),
                        ..rows[i]
                    },
                ],
            ),
            Err(stop) => Err(stop),
        }
}

/// The row written with this number.
pub open(crate) spec fn laid(
    f: World,
    columns: Seq<Text>,
    rows: Seq<Seq<means::Term>>,
    own: Sees,
) -> spec_fn(int) -> Fate<Table> {
    |i: int|
        match each(rows[i].len(), nth_term(f, rows[i], own.part(i as nat))) {
            Ok(values) => Ok(
                seq![
                    Tuple { row: over(Seq::empty(), paired(columns, values)), behind: Set::empty() },
                ],
            ),
            Err(stop) => Err(stop),
        }
}

/// The rows that the numbers which pass stand for.
proof fn lemma_those(f: World, p: means::Predicate, own: Sees, rows: Table, n: nat)
    requires
        n <= rows.len(),
    ensures
        each_row(n, passes(f, p, own, rows)) == match each_row(n, numbers(f, p, own, rows)) {
            Ok(found) => Ok(those(rows, found)),
            Err(stop) => Err(stop),
        },
    decreases n,
{
    if n > 0 {
        lemma_those(f, p, own, rows, (n - 1) as nat);
        if let Ok(done) = each_row((n - 1) as nat, numbers(f, p, own, rows)) {
            let i = n - 1;
            assert(those(rows, done + seq![i]) =~= those(rows, done) + seq![rows[i]]);
            assert(those(rows, done + Seq::empty()) =~= those(rows, done) + Seq::empty());
        }
    } else {
        assert(those(rows, Seq::empty()) =~= Seq::empty());
    }
}

/// The number, where a predicate is true of its row.
spec fn numbers(f: World, p: means::Predicate, own: Sees, rows: Table) -> spec_fn(int) -> Fate<
    Seq<int>,
> {
    |i: int|
        match pred(f, p, own.on(i as nat, rows[i].row)) {
            Ok(Truth::True) => Ok(seq![i]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        }
}

/// "The rows whose predicate is true."
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_filter(f: World, p: means::Predicate, own: Sees, rows: Table)
    ensures
        nodes::filter(rows, saying(f, p), own) == each_row(rows.len(), passes(f, p, own, rows)),
{
    reveal(nodes::filter);
    broadcast use each_row_same;

    let all = all_rows(rows);
    assert(passing(saying(f, p), rows, all, own) == each_row(
        rows.len(),
        numbers(f, p, own, rows),
    ));
    lemma_those(f, p, own, rows, rows.len());
}

/// "Each row with the new columns."
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_map(
    f: World,
    set: Seq<(Text, means::Term)>,
    keep: Option<Seq<Text>>,
    drop: Seq<Text>,
    own: Sees,
    rows: Table,
)
    ensures
        nodes::map(rows, sets(f, set), keep, drop, own) == each_row(
            rows.len(),
            mapped(f, set, keep, drop, own, rows),
        ),
{
    reveal(nodes::map);
    reveal(sets);
    broadcast use {each_row_same, each_same};

    let of = sets(f, set);
    let readers = of.map_values(|s: (Text, Reads)| s.1);
    assert forall|at: Sees| #[trigger]
        read_all(readers, at) == each(set.len(), nth_set(f, set, at)) by {
        assert forall|k: int| 0 <= k < set.len() implies #[trigger] nth_set(f, set, at)(k) == (
        readers[k])(at.part(k as nat)) by {}
    }
    assert forall|values: Seq<Means>|
        Seq::new(of.len(), |k: int| (of[k].0, values[k])) == #[trigger] paired(
            heads(set),
            values,
        ) by {
        assert(Seq::new(of.len(), |k: int| (of[k].0, values[k])) =~= paired(heads(set), values));
    }
}

/// "The rows written."
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_written(
    f: World,
    columns: Seq<Text>,
    rows: Seq<Seq<means::Term>>,
    own: Sees,
)
    ensures
        written(f, columns, rows, own) == each_row(rows.len(), laid(f, columns, rows, own)),
{
    reveal(written);
    broadcast use each_row_same;

    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] terms(
        f,
        rows[i],
        own.part(i as nat),
    ) == each(rows[i].len(), nth_term(f, rows[i], own.part(i as nat))) by {
        lemma_terms(f, rows[i], own.part(i as nat));
    }
    assert forall|row: Record|
        #[trigger] unbacked(seq![row]) == seq![Tuple { row, behind: Set::<Text>::empty() }] by {
        assert(unbacked(seq![row]) =~= seq![Tuple { row, behind: Set::<Text>::empty() }]);
    }
}

} // verus!
