//! What the rows of a partition do to the state of a `scan`, and which are
//! output with it (specs/mir.md, "Plans"), in every world and scope that
//! these are.

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_each_update, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{each_update, plan, set_terms};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, Tuple, each};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::saying;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Placed, Reads, read_all, set as formal_set};
#[cfg(verus_keep_ghost)]
use opentide_semantics::lineage::each_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, moves, pred as formal_pred, sets};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{first_step, scanned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_set;
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, over, with};

use crate::behind::Behind;
use crate::constant::set;
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
use crate::given::{Ended, Lacks, Row};
use crate::keyed::{again, map_again};
use crate::module::{Plan, Predicate, Term};
use crate::ordered::Stood;
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stand, all_stood, stood_of};
#[cfg(verus_keep_ghost)]
use crate::plans::of_sets;
use crate::plans::{names_set, set_values};
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::simple::heads;
use crate::size::{keep_lines, state_bytes};
use crate::table::{Line, lay};
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of, paired};
use crate::terms::pred;
#[cfg(verus_keep_ghost)]
use crate::terms::to_values;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{columns_of, module_of, plan_of, predicate_of, updates_of};

verus! {

/// A row that was made, or why there is none.
pub open(crate) spec fn to_row(r: Result<Row, Ended>) -> Result<Record, Ended> {
    match r {
        Ok(row) => Ok(record_of(row)),
        Err(why) => Err(why),
    }
}

/// A row with the columns some terms give.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_set(f: World, row: Record, of: Seq<(Text, means::Term)>, s: Sees)
    ensures
        formal_set(row, sets(f, of), s) == match each(of.len(), nth_set(f, of, s)) {
            Ok(values) => Ok(over(row, paired(heads(of), values))),
            Err(stop) => Err(stop),
        },
{
    reveal(sets);
    broadcast use each_same;

    let own = sets(f, of);
    let readers = own.map_values(|x: (Text, Reads)| x.1);
    assert(read_all(readers, s) == each(of.len(), nth_set(f, of, s))) by {
        assert forall|k: int| 0 <= k < of.len() implies #[trigger] nth_set(f, of, s)(k) == (
        readers[k])(s.part(k as nat)) by {}
    }
    if let Ok(values) = read_all(readers, s) {
        assert(Seq::new(own.len(), |k: int| (own[k].0, values[k])) =~= paired(heads(of), values));
    }
}

} // verus!

/// A row with the columns some terms give.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, set_terms(columns_of(*of))),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_row(r),
            #[trigger] formal_set(record_of(*row), sets(f, columns_of(*of)), s),
        ),
    decreases w.left, *of, 1nat,
)]
pub(crate) fn row_set(
    w: &Here<'_>,
    row: &Row,
    of: &Vec<(String, Term)>,
    at: Scope<'_>,
) -> Result<Row, Ended> {
    let found = set_values(w, of, at);
    proof_decl! { let ghost given = to_values(found); }
    let r = match found {
        Err(why) => Err(why),
        Ok(values) => {
            let mut row = map_again(row);
            let names = names_set(of);
            lay(&mut row, &names, &values);
            Ok(row)
        }
    };
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_row(r),
            #[trigger] formal_set(record_of(*row), sets(f, columns_of(*of)), s),
        ) by {
            lemma_set(f, record_of(*row), columns_of(*of), s);
            assert(columns_of(*of).len() == of@.len());
            assert(agrees(*w, given, each(of@.len(), of_sets(columns_of(*of))(f, s))));
        }
    }
    r
}

/// A row with every column of another.
#[verus_spec(r =>
    ensures
        record_of(r) == over(record_of(*row), record_of(*other)),
)]
pub(crate) fn row_over(row: &Row, other: &Row) -> Row {
    let mut out = map_again(row);
    let mut i: usize = 0;
    proof_decl! { let ghost (was, all) = (record_of(*row), record_of(*other)); }
    proof! { assert(all.take(0).len() == 0); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= other@.len(),
            all == record_of(*other),
            all.len() == other@.len(),
            record_of(out) == over(was, all.take(i as int)),
        decreases other@.len() - i,
    ))]
    while i < other.len() {
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == (other@[i as int].0@, value_of(other@[i as int].1)));
        }
        set(&mut out, other[i].0.clone(), again(&other[i].1));
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

verus! {

/// What a `scan` does with a row, to the definition.
#[cfg(verus_keep_ghost)]
pub ghost struct Moves {
    /// What a row does to the state.
    pub steps: Seq<(means::Predicate, Seq<(Text, means::Term)>)>,
    /// Which rows are output.
    pub emit: means::Predicate,
}

/// That, of a node.
pub open(crate) spec fn moves_of(p: Plan) -> Moves {
    match p {
        Plan::Scan { steps, emit, .. } => Moves {
            steps: updates_of(steps),
            emit: predicate_of(emit),
        },
        _ => arbitrary(),
    }
}

/// The state after a row, and the events behind it.
pub open(crate) spec fn stepped(
    f: World,
    of: Moves,
    t: Tuple,
    state: Record,
    from: Set<Text>,
    here: Sees,
) -> Fate<(Record, Set<Text>)> {
    match first_step(moves(f, of.steps), here.part(0), 0) {
        Err(stop) => Err(stop),
        Ok(None) => Ok((state, from)),
        Ok(Some(k)) => match formal_set(
            state,
            moves(f, of.steps)[k].1,
            here.part(1).part(k as nat),
        ) {
            Err(stop) => Err(stop),
            Ok(new) => Ok((new, from.union(t.behind))),
        },
    }
}

/// The rows output for a row and the new state: one, or none.
pub open(crate) spec fn emitted(
    f: World,
    of: Moves,
    t: Tuple,
    i: int,
    state: Record,
    from: Set<Text>,
    s: Sees,
) -> Fate<Table> {
    let row = over(t.row, state);
    match formal_pred(f, of.emit, s.part(2).on(i as nat, row)) {
        Ok(Truth::True) => Ok(seq![Tuple { row, behind: t.behind.union(from) }]),
        Ok(_) => Ok(Seq::empty()),
        Err(stop) => Err(stop),
    }
}

/// The state, the events behind it and the rows output, after one row more. A
/// row that a box drops, in a step or in `emit`, changes none of them.
#[verifier::opaque]
pub open(crate) spec fn stirred(
    f: World,
    of: Moves,
    t: Tuple,
    i: int,
    was: (Record, Set<Text>, Table),
    s: Sees,
) -> Fate<(Record, Set<Text>, Table)> {
    let (state, from, out) = was;
    match stepped(f, of, t, state, from, s.on(i as nat, over(t.row, state))) {
        Err(Stop::Row) => Ok((state, from, out)),
        Err(stop) => Err(stop),
        Ok((new, since)) => match emitted(f, of, t, i, new, since, s) {
            Err(Stop::Row) => Ok((state, from, out)),
            Err(stop) => Err(stop),
            Ok(more) => Ok((new, since, out + more)),
        },
    }
}

/// What the first `n` rows do.
#[verifier::opaque]
pub open(crate) spec fn first_scanned(
    f: World,
    of: Moves,
    table: Table,
    rows: Seq<Placed>,
    state: Record,
    n: int,
    s: Sees,
) -> Fate<(Record, Set<Text>, Table)> {
    scanned(table, rows.take(n), state, moves(f, of.steps), saying(f, of.emit), s)
}

/// One row more.
#[verifier::spinoff_prover]
proof fn lemma_stirred(
    f: World,
    of: Moves,
    table: Table,
    rows: Seq<Placed>,
    state: Record,
    k: int,
    s: Sees,
)
    requires
        0 <= k < rows.len(),
    ensures
        first_scanned(f, of, table, rows, state, k + 1, s) == match first_scanned(
            f,
            of,
            table,
            rows,
            state,
            k,
            s,
        ) {
            Err(stop) => Err(stop),
            Ok(was) => stirred(f, of, table[rows[k].row], rows[k].row, was, s),
        },
{
    reveal(first_scanned);
    reveal(stirred);
    assert(rows.take(k + 1).drop_last() =~= rows.take(k));
    assert(rows.take(k + 1).last() == rows[k]);
    if let Ok((state, from, out)) = first_scanned(f, of, table, rows, state, k, s) {
        assert(out + Seq::<Tuple>::empty() =~= out);
        assert forall|t: Tuple| #[trigger] out.push(t) == out + seq![t] by {
            assert(out.push(t) =~= out + seq![t]);
        }
    }
}

/// Where the first rows stop, all of them do.
proof fn lemma_scanned_stop(
    f: World,
    of: Moves,
    table: Table,
    rows: Seq<Placed>,
    state: Record,
    k: int,
    n: int,
    s: Sees,
)
    requires
        0 <= k <= n <= rows.len(),
        first_scanned(f, of, table, rows, state, k, s) is Err,
    ensures
        first_scanned(f, of, table, rows, state, n, s) == first_scanned(
            f,
            of,
            table,
            rows,
            state,
            k,
            s,
        ),
    decreases n,
{
    if k < n {
        lemma_scanned_stop(f, of, table, rows, state, k, n - 1, s);
        lemma_stirred(f, of, table, rows, state, n - 1, s);
    }
}

/// Which step applies, to the definition.
spec fn to_step(r: Result<Option<usize>, Ended>) -> Result<Option<int>, Ended> {
    match r {
        Ok(Some(k)) => Ok(Some(k as int)),
        Ok(None) => Ok(None),
        Err(why) => Err(why),
    }
}

/// One step's predicate, and its columns.
proof fn lemma_moves(f: World, of: Seq<(means::Predicate, Seq<(Text, means::Term)>)>, k: int)
    requires
        0 <= k < of.len(),
    ensures
        moves(f, of).len() == of.len(),
        forall|s: Sees| (moves(f, of)[k].0)(s) == #[trigger] formal_pred(f, of[k].0, s),
        moves(f, of)[k].1 == sets(f, of[k].1),
{
    reveal(moves);
    reveal(sets);
}

} // verus!

/// The first of some steps whose `when` is true.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, each_update(updates_of(*steps)).flatten()),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_step(r),
            first_step(moves(f, updates_of(*steps)), s, 0),
        ),
        r matches Ok(Some(k)) ==> k < steps@.len(),
    decreases w.left, *steps, 0nat,
)]
fn step_for(
    w: &Here<'_>,
    steps: &Vec<(Predicate, Vec<(String, Term)>)>,
    at: Scope<'_>,
) -> Result<Option<usize>, Ended> {
    let mut i: usize = 0;
    proof_decl! { let ghost all = updates_of(*steps); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, each_update(updates_of(*steps)).flatten()),
            i <= steps@.len(),
            all == updates_of(*steps),
            all.len() == steps@.len(),
            forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> first_step(
                moves(f, all),
                s,
                0,
            ) == first_step(moves(f, all), s, i as nat),
        decreases steps@.len() - i,
    ))]
    while i < steps.len() {
        proof! { broadcast use lemma_each_update; }
        let said = pred(w, &steps[i].0, at);
        proof! {
            assert(all[i as int].0 == predicate_of(steps@[i as int].0));
            assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
                *w,
                said,
                (moves(f, all)[i as int].0)(s.part(i as nat)),
            ) && moves(f, all).len() == all.len() by {
                lemma_moves(f, all, i as int);
                assert(is_here(*w, at, f, s.part(i as nat)));
                assert(agrees(*w, said, formal_pred(f, all[i as int].0, s.part(i as nat))));
            }
        }
        match said {
            Err(why) => return Err(why),
            Ok(Truth::True) => return Ok(Some(i)),
            Ok(_) => {}
        }
        i += 1;
    }
    proof! {
        assert forall|f: World| #[trigger] moves(f, all).len() == all.len() by {
            reveal(moves);
        }
    }
    Ok(None)
}

/// Where the reading of a partition stands.
#[verus_verify]
struct Stirs {
    /// The state.
    state: Row,
    /// The events behind it.
    from: Behind,
    /// The rows output.
    out: Vec<Line>,
}

verus! {

/// The same, to the definition.
spec fn stirs_of(of: Stirs) -> (Record, Set<Text>, Table) {
    (record_of(of.state), of.from.ids(), lines_of(of.out@))
}

/// The same, or why there is none.
spec fn to_stirs(r: Result<Stirs, Ended>) -> Result<(Record, Set<Text>, Table), Ended> {
    match r {
        Ok(of) => Ok(stirs_of(of)),
        Err(why) => Err(why),
    }
}

/// A state and the events behind it.
spec fn to_state(r: Result<(Row, Behind), Ended>) -> Result<(Record, Set<Text>), Ended> {
    match r {
        Ok((state, from)) => Ok((record_of(state), from.ids())),
        Err(why) => Err(why),
    }
}

} // verus!

/// The state after a row, and the events behind it.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Scan,
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s)
            ==> agrees(
            *w,
            to_state(r),
            stepped(f, moves_of(*p), line_of(*line), record_of(*state), from.ids(), s),
        ),
    decreases w.left, *p, 1nat,
)]
fn state_after(
    w: &Here<'_>,
    p: &Plan,
    line: &Line,
    state: &Row,
    from: &Behind,
    at: Scope<'_>,
) -> Result<(Row, Behind), Ended> {
    let Plan::Scan { steps, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    let step = step_for(w, steps, at);
    proof_decl! {
        let ghost given = to_step(step);
        let ghost all = updates_of(*steps);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            first_step(moves(f, all), s.part(0), 0),
        ) by {
            assert(is_here(*w, at, f, s.part(0)));
        }
    }
    let Some(nth) = step? else {
        return Ok((map_again(state), from.again()));
    };
    proof! { lemma_each_update(module_of(*w.module), *steps, nth as int); }
    let made = row_set(w, state, &steps[nth].1, at);
    proof_decl! { let ghost then = to_row(made); }
    proof! {
        assert(all[nth as int].1 == columns_of(steps@[nth as int].1));
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            then,
            formal_set(
                record_of(*state),
                moves(f, all)[nth as int].1,
                s.part(1).part(nth as nat),
            ),
        ) by {
            lemma_moves(f, all, nth as int);
            assert(is_here(*w, at, f, s.part(1).part(nth as nat)));
        }
    }
    let made = made?;
    let from = from.with(&line.behind, w.budget)?;
    Ok((made, from))
}

/// The rows output for a row and the new state.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Scan,
    ensures
        forall|f: World, s: Sees, i: int| is_here(*w, at, f, s)
            ==> agrees(
            *w,
            crate::rows::to_table(r),
            #[trigger] emitted(
                f,
                moves_of(*p),
                line_of(*line),
                i,
                record_of(*state),
                from.ids(),
                s,
            ),
        ),
    decreases w.left, *p, 1nat,
)]
fn output(
    w: &Here<'_>,
    p: &Plan,
    line: &Line,
    state: &Row,
    from: &Behind,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Scan { emit, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    let row = row_over(&line.row, state);
    let on = Scope { row: &row, ..at };
    let said = pred(w, emit, on);
    proof! {
        assert forall|f: World, s: Sees, i: int| is_here(*w, at, f, s) implies agrees(
            *w,
            said,
            #[trigger] formal_pred(f, predicate_of(*emit), s.part(2).on(i as nat, record_of(row))),
        ) by {
            assert(is_here(*w, on, f, s.part(2).on(i as nat, record_of(row))));
        }
    }
    let mut out: Vec<Line> = Vec::new();
    proof! { assert(lines_of(out@) =~= Seq::empty()); }
    match said {
        Ok(Truth::True) => {
            let behind = line.behind.with(from, w.budget)?;
            out.push(Line::new(row, behind));
            proof! { assert(lines_of(out@) =~= seq![line_of(out@[0])]); }
            Ok(out)
        }
        Ok(_) => Ok(out),
        Err(why) => Err(why),
    }
}

/// One row more.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Scan,
    ensures
        forall|f: World, s: Sees, i: int| is_here(*w, at, f, s)
            ==> agrees(
            *w,
            to_stirs(r),
            #[trigger] stirred(f, moves_of(*p), line_of(*line), i, stirs_of(was), s),
        ),
    decreases w.left, *p, 2nat,
)]
fn stir(w: &Here<'_>, p: &Plan, line: &Line, was: Stirs, at: Scope<'_>) -> Result<Stirs, Ended> {
    proof! { reveal(stirred); }
    proof_decl! { let ghost before = stirs_of(was); }
    let before_it = w.budget.held();
    let old = state_bytes(&was.state)?;
    // A row over the state, and the new state while the old one is there.
    w.budget.hold(old.saturating_mul(2))?;
    let row = row_over(&line.row, &was.state);
    let on = Scope { row: &row, ..at };
    let after = state_after(w, p, line, &was.state, &was.from, on);
    proof_decl! { let ghost given = to_state(after); }
    proof! {
        assert forall|f: World, s: Sees, i: int|
            #![trigger is_here(*w, at, f, s), s.on(i as nat, record_of(row))]
            is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            stepped(
                f,
                moves_of(*p),
                line_of(*line),
                before.0,
                before.1,
                s.on(i as nat, record_of(row)),
            ),
        ) by {
            assert(is_here(*w, on, f, s.on(i as nat, record_of(row))));
        }
    }
    let (state, from) = match after {
        Ok(after) => after,
        Err(Ended::Row) => {
            w.budget.leave(before_it)?;
            return Ok(was);
        }
        Err(why) => return Err(why),
    };
    let mut more = match output(w, p, line, &state, &from, at) {
        Ok(more) => more,
        Err(Ended::Row) => {
            w.budget.leave(before_it)?;
            return Ok(was);
        }
        Err(why) => return Err(why),
    };
    let Stirs { mut out, .. } = was;
    proof! { assert(lines_of(out@ + more@) =~= lines_of(out@) + lines_of(more@)); }
    // The new state takes the place of the old one, and the rows stay.
    let new = state_bytes(&state)?;
    let stays = before_it.saturating_sub(old).saturating_add(new);
    keep_lines(w.budget, stays, &more)?;
    out.append(&mut more);
    Ok(Stirs { state, from, out })
}

verus! {

/// The rows output for a partition.
pub open(crate) spec fn put_out(
    f: World,
    of: Moves,
    table: Table,
    rows: Seq<Placed>,
    state: Record,
    s: Sees,
) -> Fate<Table> {
    match scanned(table, rows, state, moves(f, of.steps), saying(f, of.emit), s) {
        Err(stop) => Err(stop),
        Ok((_, _, out)) => Ok(out),
    }
}

/// No rows do nothing, and all of them give what is output.
proof fn lemma_put_out(f: World, of: Moves, table: Table, rows: Seq<Placed>, state: Record, s: Sees)
    ensures
        first_scanned(f, of, table, rows, state, 0, s) == Ok::<_, Stop>(
            (state, Set::<Text>::empty(), Seq::<Tuple>::empty()),
        ),
        put_out(f, of, table, rows, state, s) == match first_scanned(
            f,
            of,
            table,
            rows,
            state,
            rows.len() as int,
            s,
        ) {
            Err(stop) => Err(stop),
            Ok((_, _, out)) => Ok(out),
        },
{
    reveal(first_scanned);
    assert(rows.take(0).len() == 0);
    assert(rows.take(rows.len() as int) =~= rows);
}

} // verus!

/// The rows output for a partition.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Scan,
        all_stand(rows@, table@.len() as int, many),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            crate::rows::to_table(r),
            #[trigger] put_out(
                f,
                moves_of(*p),
                lines_of(table@),
                all_stood(rows@),
                record_of(*start),
                s,
            ),
        ),
    decreases w.left, *p, 3nat,
)]
pub(crate) fn scan_rows(
    w: &Here<'_>,
    p: &Plan,
    table: &Vec<Line>,
    rows: &Vec<Stood>,
    start: &Row,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    w.budget.hold(state_bytes(start)?)?;
    let mut stirs = Stirs {
        state: map_again(start),
        from: Behind::none(),
        out: Vec::new(),
    };
    let mut i: usize = 0;
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost all = all_stood(rows@);
        let ghost first = record_of(*start);
        let ghost of = moves_of(*p);
    }
    proof! {
        assert(lines_of(stirs.out@) =~= Seq::empty());
        assert(stirs.from.ids() == Set::<Text>::empty());
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            Ok(stirs_of(stirs)),
            first_scanned(f, of, lines, all, first, 0, s),
        ) by {
            lemma_put_out(f, of, lines, all, first, s);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            p is Scan,
            lines == lines_of(table@),
            all == all_stood(rows@),
            of == moves_of(*p),
            first == record_of(*start),
            all_stand(rows@, table@.len() as int, many),
            forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
                *w,
                Ok(stirs_of(stirs)),
                first_scanned(f, of, lines, all, first, i as int, s),
            ),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let row = rows[i].row;
        proof_decl! { let ghost was = stirs_of(stirs); }
        let now = stir(w, p, &table[row], stirs, at);
        proof_decl! { let ghost given = to_stirs(now); }
        proof! {
            assert(all[i as int] == stood_of(rows@[i as int]));
            assert(lines[row as int] == line_of(table@[row as int]));
            assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
                *w,
                given,
                first_scanned(f, of, lines, all, first, i + 1, s),
            ) by {
                lemma_stirred(f, of, lines, all, first, i as int, s);
                assert(agrees(*w, given, stirred(f, of, lines[row as int], row as int, was, s)));
            }
        }
        stirs = match now {
            Ok(now) => now,
            Err(why) => {
                proof! {
                    assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                        *w,
                        Err(why),
                        #[trigger] put_out(f, of, lines, all, first, s),
                    ) by {
                        lemma_put_out(f, of, lines, all, first, s);
                        if first_scanned(f, of, lines, all, first, i + 1, s) is Err {
                            lemma_scanned_stop(
                                f, of, lines, all, first, i + 1, all.len() as int, s);
                        }
                    }
                }
                return Err(why);
            }
        };
        i += 1;
    }
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            Ok(lines_of(stirs.out@)),
            #[trigger] put_out(f, of, lines, all, first, s),
        ) by {
            lemma_put_out(f, of, lines, all, first, s);
        }
    }
    Ok(stirs.out)
}
