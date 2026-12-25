//! What the nodes that read their input row by row give, as one family of rows
//! each, and the parts of them that read no term (specs/mir.md, "Plans").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Fate, Run, Scope as Sees, Stop, Table, Tuple, each, each_row, picked,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::{reading, saying};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Reads, all_rows, passing, read_all, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{self as formal, World, pred, sets, terms, written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, staying, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::down;
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_terms, nth_set, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, column, one, over, with};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::DropKeep;

#[cfg(verus_keep_ghost)]
use crate::members::lemma_one_more;
#[cfg(verus_keep_ghost)]
use crate::spread::{hopped, in_window, is_judged, starts_at};
#[cfg(verus_keep_ghost)]
use crate::table::paired;

verus! {

/// The names of the columns set.
pub open(crate) spec fn heads(set: Seq<(Text, means::Term)>) -> Seq<Text> {
    Seq::new(set.len(), |k: int| set[k].0)
}

/// The row with this number, where a predicate is true of it.
pub open(crate) spec fn passes(f: World, p: means::Predicate, own: Sees, rows: Table) -> spec_fn(
    int,
) -> Fate<Table> {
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
    keep: Option<means::Naming>,
    drop: means::Naming,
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
                    Tuple {
                        row: over(Seq::empty(), paired(columns, values)),
                        behind: Set::empty(),
                    },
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
    assert(passing(saying(f, p), rows, all, own) == each_row(rows.len(), numbers(f, p, own, rows)));
    lemma_those(f, p, own, rows, rows.len());
}

/// "Each row with the new columns."
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_map(
    f: World,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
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
    assert forall|row: Record| #[trigger]
        unbacked(seq![row]) == seq![Tuple { row, behind: Set::<Text>::empty() }] by {
        assert(unbacked(seq![row]) =~= seq![Tuple { row, behind: Set::<Text>::empty() }]);
    }
}

/// "c of the plan's row."
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_scalar(
    f: World,
    plan: means::Plan,
    name: Text,
    params: Seq<(Text, means::Term)>,
    s: Sees,
)
    ensures
        formal::term(f, means::Term::Scalar(Box::new(plan), name, params), s) == match each(
            params.len(),
            nth_set(f, params, s.part(0)),
        ) {
            Err(stop) => Err(stop),
            Ok(values) => match formal::table(
                f,
                plan,
                Sees {
                    row: Seq::empty(),
                    ..s.part(1).given(over(Seq::empty(), paired(heads(params), values)))
                },
            ) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(
                    if rows.len() == 0 {
                        Means::Missing
                    } else {
                        one(
                            column(
                                Means::Map(
                                    rows[picked(
                                        f.env,
                                        s.site.at(Crumb::Part(2)),
                                        rows.len(),
                                    )[0]].row,
                                ),
                                name,
                            ),
                        )
                    },
                ),
            },
        },
{
    reveal(formal::term);
    reveal(sets);
    broadcast use each_same;

    let of = sets(f, params);
    let readers = of.map_values(|x: (Text, Reads)| x.1);
    assert(read_all(readers, s.part(0)) == each(params.len(), nth_set(f, params, s.part(0)))) by {
        assert forall|k: int| 0 <= k < params.len() implies #[trigger] nth_set(
            f,
            params,
            s.part(0),
        )(k) == (readers[k])(s.part(0).part(k as nat)) by {}
    }
    assert forall|values: Seq<Means>|
        Seq::new(of.len(), |k: int| (of[k].0, values[k])) == #[trigger] paired(
            heads(params),
            values,
        ) by {
        assert(Seq::new(of.len(), |k: int| (of[k].0, values[k])) =~= paired(heads(params), values));
    }
}

/// The rows of `expand`, one after the other.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_flat(n: nat, rows: Table, of: spec_fn(Tuple) -> Table)
    requires
        n <= rows.len(),
    ensures
        each_row(n, |i: int| Ok(of(rows[i]))) == Ok::<Table, Stop>(
            rows.take(n as int).map_values(of).flatten(),
        ),
    decreases n,
{
    if n > 0 {
        lemma_flat((n - 1) as nat, rows, of);
        let before = rows.take(n - 1).map_values(of);
        assert(rows.take(n as int).map_values(of) =~= before.push(of(rows[n - 1])));
        lemma_one_more(before, of(rows[n - 1]));
    } else {
        assert(rows.take(0).map_values(of) =~= Seq::empty());
    }
}

/// The rows that the row with this number gives, by its time.
pub open(crate) spec fn hopping(
    f: World,
    time: means::Term,
    grid: (int, int, int, DropKeep),
    names: (Text, Text),
    own: Sees,
    rows: Table,
) -> spec_fn(int) -> Fate<Table> {
    |i: int|
        match formal::term(f, time, own.on(i as nat, rows[i].row)) {
            Ok(v) => Ok(
                hopped(rows[i], v, grid.0, grid.1, grid.2, grid.3, (f.run.start, f.run.end), names),
            ),
            Err(stop) => Err(stop),
        }
}

/// "One row per window […] that holds the row's time."
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_hop(
    f: World,
    time: means::Term,
    grid: (int, int, int, DropKeep),
    names: (Text, Text),
    own: Sees,
    rows: Table,
)
    ensures
        nodes::hop(
            rows,
            reading(f, time),
            grid.0,
            grid.1,
            grid.2,
            grid.3,
            f.run.times(),
            names,
            own,
        ) == each_row(rows.len(), hopping(f, time, grid, names, own, rows)),
{
    reveal(nodes::hop);
    broadcast use each_row_same;

    let run = f.run.times();
    let (size, step, origin, partial) = grid;
    let direct = |i: int|
        match reading(f, time)(own.on(i as nat, rows[i].row)) {
            Err(stop) => Err(stop),
            Ok(v) => Ok(
                hopped(rows[i], v, size, step, origin, partial, (run.start, run.end), names),
            ),
        };
    assert forall|i: int| #[trigger] direct(i) == hopping(f, time, grid, names, own, rows)(i) by {}
    lemma_hop_direct(rows, reading(f, time), grid, run, names, own);
}

/// The same, over whatever reads the time.
proof fn lemma_hop_direct(
    rows: Table,
    time: Reads,
    grid: (int, int, int, DropKeep),
    run: Run,
    names: (Text, Text),
    own: Sees,
)
    ensures
        nodes::hop(rows, time, grid.0, grid.1, grid.2, grid.3, run, names, own) == each_row(
            rows.len(),
            |i: int|
                match time(own.on(i as nat, rows[i].row)) {
                    Err(stop) => Err(stop),
                    Ok(v) => Ok(
                        hopped(
                            rows[i],
                            v,
                            grid.0,
                            grid.1,
                            grid.2,
                            grid.3,
                            (run.start, run.end),
                            names,
                        ),
                    ),
                },
        ),
{
    reveal(nodes::hop);
    broadcast use each_row_same;

    let (size, step, origin, partial) = grid;
    let ends = (run.start, run.end);
    assert forall|i: int, when: int|
        #![trigger rows[i], starts_at(when, size, step, origin)]
        step > 0 && size > 0 implies ({
        let t = rows[i];
        let (low, high) = (down(when - size - origin, step) + 1, down(when - origin, step));
        Seq::new(
            if high < low {
                0
            } else {
                (high - low + 1) as nat
            },
            |k: int| origin + (low + k) * step,
        ).filter(
            |start: int|
                partial is Keep || ((run.start matches Some(s) ==> s <= start) && (
                run.end matches Some(e) ==> start + size <= e)),
        ).map_values(
            |start: int|
                Tuple {
                    row: with(
                        with(t.row, names.0, Means::Time(start)),
                        names.1,
                        Means::Time(start + size),
                    ),
                    ..t
                },
        )
    }) == starts_at(when, size, step, origin).filter(
        |start: int| is_judged(start, size, partial, ends),
    ).map_values(|start: int| in_window(rows[i], start, size, names)) by {
        let t = rows[i];
        let (low, high) = (down(when - size - origin, step) + 1, down(when - origin, step));
        let windows = Seq::new(
            if high < low {
                0
            } else {
                (high - low + 1) as nat
            },
            |k: int| origin + (low + k) * step,
        );
        assert(windows =~= starts_at(when, size, step, origin));
        let kept = |start: int|
            partial is Keep || ((run.start matches Some(s) ==> s <= start) && (run.end matches Some(
                e,
            ) ==> start + size <= e));
        assert(kept =~= (|start: int| is_judged(start, size, partial, ends)));
        let made = |start: int|
            Tuple {
                row: with(
                    with(t.row, names.0, Means::Time(start)),
                    names.1,
                    Means::Time(start + size),
                ),
                ..t
            };
        assert(made =~= (|start: int| in_window(t, start, size, names)));
    }
}

} // verus!
