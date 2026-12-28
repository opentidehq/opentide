//! The sessions a partition of a `session` falls into (specs/mir.md,
//! "Plans"), in every world and scope that these are.

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_maybe_predicate, lemma_plan, lemma_well_formed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::plan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope as Sees, Stop, Table, both as formal_both, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::reading;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::Placed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, says, term as formal_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{
    Session, Sessions, far as formal_far, holds_on, sessions as formal_sessions,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value as Means;
use opentide_semantics::words::Edge;

#[cfg(verus_keep_ghost)]
use crate::apart::end_of;
use crate::apart::far;
use crate::family::both;
#[cfg(verus_keep_ghost)]
use crate::family::{agrees, is_here};
#[cfg(verus_keep_ghost)]
use crate::family::{joined, lemma_joined};
use crate::given::{Ended, Lacks};
use crate::keyed::again;
use crate::module::Plan;
#[cfg(verus_keep_ghost)]
use crate::option::{amount_of_if, chosen_if, limit_of_if};
use crate::ordered::Stood;
#[cfg(verus_keep_ghost)]
use crate::ordered::{all_stand, all_stood, stood_of};
use crate::parted::holds;
#[cfg(verus_keep_ghost)]
use crate::parted::test_if;
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of};
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::to_value;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of};
#[cfg(verus_keep_ghost)]
use crate::view::{module_of, plan_of, term_of};

/// What closes a session, as every environment takes it.
#[verus_verify]
pub(crate) struct Breaks {
    /// The longest from one row to the next.
    pub(crate) max_gap: Option<Value>,
    /// The longest from the first row to the last.
    pub(crate) max_span: Option<Value>,
    /// The most rows.
    pub(crate) max_rows: Option<u64>,
    /// What a distance equal to the limit does.
    pub(crate) edge: Option<Edge>,
}

/// Where the reading of a partition stands.
#[verus_verify]
struct Reading {
    /// How many sessions there were.
    nth: usize,
    /// How many rows the last one holds.
    held: usize,
    /// The time of its first row.
    first: Value,
    /// The time of the row before.
    before: Value,
    /// Whether the next row opens one whatever it is.
    ended: bool,
}

/// A row in its session.
#[verus_verify]
pub(crate) struct Seated {
    /// Its number.
    pub(crate) row: usize,
    /// Its session's.
    pub(crate) nth: usize,
    /// The time of the session's first row.
    pub(crate) first: Value,
}

verus! {

/// A number that may not be there, to the definition.
pub open(crate) spec fn most_if(n: Option<u64>) -> Option<nat> {
    match n {
        Some(n) => Some(n as nat),
        None => None,
    }
}

/// What opens and closes the sessions of a node.
pub open(crate) spec fn sessions_of(f: World, p: Plan) -> Sessions {
    match p {
        Plan::Session { time, starts, ends, max_gap, max_span, max_rows, edge, .. } => Sessions {
            starts: says(f, test_if(starts)),
            ends: says(f, test_if(ends)),
            max_gap: taken_if(f.env, amount_of_if(max_gap)),
            max_span: taken_if(f.env, amount_of_if(max_span)),
            max_rows: taken_if(f.env, limit_of_if(max_rows)),
            edge: taken_if(f.env, chosen_if(edge)),
            time: reading(f, term_of(time)),
        },
        _ => arbitrary(),
    }
}

/// Whether every world closes a node's sessions by these.
#[verifier::opaque]
pub open(crate) spec fn breaks_by(w: Here, p: Plan, of: Breaks) -> bool {
    p is Session && forall|f: World| #[trigger]
        suits(w, f) ==> {
            let s = sessions_of(f, p);
            s.max_gap == end_of(of.max_gap) && s.max_span == end_of(of.max_span) && s.max_rows
                == most_if(of.max_rows) && s.edge == of.edge
        }
}

/// Where the reading stands, to the definition.
spec fn reading_of(of: Reading) -> Session {
    Session {
        nth: of.nth as nat,
        held: of.held as nat,
        first: value_of(of.first),
        before: value_of(of.before),
        ended: of.ended,
    }
}

/// A row in its session, to the definition.
pub open(crate) spec fn seat_of(of: Seated) -> (int, nat, Means) {
    (of.row as int, of.nth as nat, value_of(of.first))
}

/// Some, to the definition.
pub open(crate) spec fn seats_of(of: Seq<Seated>) -> Seq<(int, nat, Means)> {
    of.map_values(|x: Seated| seat_of(x))
}

/// Whether these are rows of a table with `n`.
pub open(crate) spec fn all_seated(of: Seq<Seated>, n: int) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).row < n
}

/// How many sessions there are now, and the rows in them.
pub open(crate) spec fn told(s: Session, rows: Seq<(int, nat, Means)>) -> (
    nat,
    Seq<(int, nat, Means)>,
) {
    (s.nth, rows)
}

/// The same, of what was read.
pub open(crate) spec fn to_seats(r: Result<(usize, Vec<Seated>), Ended>) -> Result<
    (nat, Seq<(int, nat, Means)>),
    Ended,
> {
    match r {
        Ok((many, rows)) => Ok((many as nat, seats_of(rows@))),
        Err(why) => Err(why),
    }
}

/// The definition's sessions, without where the reading stands.
pub open(crate) spec fn seated(
    s: Sessions,
    table: Table,
    rows: Seq<Placed>,
    start: nat,
    at: Sees,
) -> Fate<(nat, Seq<(int, nat, Means)>)> {
    match formal_sessions(s, table, rows, start, at) {
        Err(stop) => Err(stop),
        Ok((last, more)) => Ok((last.nth, more)),
    }
}

/// Where the reading stands after a row.
spec fn after(was: Session, starts: bool, ends: bool, time: Means, of: Breaks) -> Session {
    let opens = was.ended || starts || most_if(of.max_rows) == Some(was.held) || formal_far(
        was.before,
        time,
        end_of(of.max_gap),
        of.edge,
    ) || formal_far(was.first, time, end_of(of.max_span), of.edge);
    Session {
        nth: if opens {
            was.nth + 1
        } else {
            was.nth
        },
        held: if opens {
            1
        } else {
            was.held + 1
        },
        first: if opens {
            time
        } else {
            was.first
        },
        before: time,
        ended: ends,
    }
}

/// What a node reads of a row: whether it opens a session, whether it ends
/// one, and its time.
spec fn row_told(f: World, p: Plan, table: Table, row: int, s: Sees) -> Fate<
    ((bool, bool), Means),
> {
    let of = sessions_of(f, p);
    formal_both(
        formal_both(
            holds_on(of.starts, table, row, s.part(0)),
            holds_on(of.ends, table, row, s.part(1)),
        ),
        (of.time)(s.part(2).on(row as nat, table[row].row)),
    )
}

/// The same, of what was read.
spec fn to_told(r: Result<((bool, bool), Value), Ended>) -> Result<((bool, bool), Means), Ended> {
    match r {
        Ok((tests, time)) => Ok((tests, value_of(time))),
        Err(why) => Err(why),
    }
}

/// Where the first rows stop, all of them do.
proof fn lemma_sessions_stop(
    of: Sessions,
    table: Table,
    rows: Seq<Placed>,
    start: nat,
    s: Sees,
    k: int,
)
    requires
        0 <= k <= rows.len(),
        formal_sessions(of, table, rows.take(k), start, s) is Err,
    ensures
        formal_sessions(of, table, rows, start, s) == formal_sessions(
            of,
            table,
            rows.take(k),
            start,
            s,
        ),
    decreases rows.len(),
{
    if k < rows.len() {
        assert(rows.drop_last().take(k) =~= rows.take(k));
        lemma_sessions_stop(of, table, rows.drop_last(), start, s, k);
    } else {
        assert(rows.take(k) =~= rows);
    }
}

/// One row more.
#[verifier::spinoff_prover]
proof fn lemma_one_more(
    w: Here,
    f: World,
    p: Plan,
    of: Breaks,
    table: Table,
    rows: Seq<Placed>,
    start: nat,
    s: Sees,
    k: int,
)
    requires
        0 <= k < rows.len(),
        suits(w, f),
        breaks_by(w, p, of),
    ensures
        formal_sessions(sessions_of(f, p), table, rows.take(k + 1), start, s) == match (
            formal_sessions(sessions_of(f, p), table, rows.take(k), start, s),
            row_told(f, p, table, rows[k].row, s),
        ) {
            (Err(stop), _) => Err(stop),
            (Ok(so_far), Err(Stop::Row)) => Ok(so_far),
            (_, Err(stop)) => Err(stop),
            (Ok((was, done)), Ok(((starts, ends), time))) => {
                let now = after(was, starts, ends, time, of);
                Ok((now, done.push((rows[k].row, now.nth, now.first))))
            },
        },
{
    reveal(breaks_by);
    assert(rows.take(k + 1).drop_last() =~= rows.take(k));
    assert(rows.take(k + 1).last() == rows[k]);
}

} // verus!

/// What a node reads of a row.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Session,
        row < table@.len(),
    ensures
        forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
            *w,
            to_told(r),
            row_told(f, *p, lines_of(table@), row as int, s),
        ),
    decreases w.left, *p, 1nat,
)]
fn read_row(
    w: &Here<'_>,
    p: &Plan,
    table: &Vec<Line>,
    row: usize,
    at: Scope<'_>,
) -> Result<((bool, bool), Value), Ended> {
    let Plan::Session {
        time, starts, ends, ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        let m = module_of(*w.module);
        lemma_plan(m, *p);
        lemma_well_formed(m, plan(plan_of(*p)));
        lemma_maybe_predicate(m, *starts);
        lemma_maybe_predicate(m, *ends);
    }
    let on = Scope {
        row: &table[row].row,
        ..at
    };
    let starts = holds(w, starts, table, row, at);
    let ends = holds(w, ends, table, row, at);
    let time = term(w, time, on);
    proof_decl! { let ghost given = to_value(time); }
    proof_decl! {
        let ghost (first, second) = (starts, ends);
    }
    let r = both(both(starts, ends), time);
    proof! {
        assert(lines_of(table@)[row as int] == line_of(table@[row as int]));
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            to_told(r),
            row_told(f, *p, lines_of(table@), row as int, s),
        ) by {
            assert(is_here(*w, at, f, s.part(0)));
            assert(is_here(*w, at, f, s.part(1)));
            let own = s.part(2).on(row as nat, record_of(*table@[row as int].row));
            assert(is_here(*w, on, f, own));
            let of = sessions_of(f, *p);
            let x = holds_on(of.starts, lines_of(table@), row as int, s.part(0));
            let y = holds_on(of.ends, lines_of(table@), row as int, s.part(1));
            lemma_joined(*w, first, second, x, y);
            lemma_joined(*w, joined(first, second), given, formal_both(x, y), (of.time)(own));
        }
    }
    r
}

/// Where the reading stands after a row.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => reading_of(r) == after(reading_of(*was), starts, ends, value_of(*time), *of),
            Err(why) => why == Ended::Lacks(Lacks::Range),
        },
)]
fn step(
    was: &Reading,
    (starts, ends, time): (bool, bool, &Value),
    of: &Breaks,
) -> Result<Reading, Ended> {
    if was.nth == usize::MAX || was.held == usize::MAX {
        return Err(Ended::Lacks(Lacks::Range));
    }
    let full = match of.max_rows {
        Some(most) => most == was.held as u64,
        None => false,
    };
    let opens = was.ended
        || starts
        || full
        || far(&was.before, time, &of.max_gap, of.edge)
        || far(&was.first, time, &of.max_span, of.edge);
    Ok(Reading {
        nth: if opens { was.nth + 1 } else { was.nth },
        held: if opens { 1 } else { was.held + 1 },
        first: again(if opens { time } else { &was.first }),
        before: again(time),
        ended: ends,
    })
}

/// The rows of a partition, each in its session.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(many): Ghost<nat>,
    requires
        all_held(*w, plan(plan_of(*p))),
        breaks_by(*w, *p, *of),
        p is Session,
        all_stand(rows@, table@.len() as int, many),
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_seats(r),
            #[trigger] seated(
                sessions_of(f, *p),
                lines_of(table@),
                all_stood(rows@),
                start as nat,
                s,
            ),
        ),
        r matches Ok(r) ==> all_seated(r.1@, table@.len() as int),
    decreases w.left, *p, 2nat,
)]
pub(crate) fn sessions(
    w: &Here<'_>,
    p: &Plan,
    of: &Breaks,
    table: &Vec<Line>,
    rows: &Vec<Stood>,
    start: usize,
    at: Scope<'_>,
) -> Result<(usize, Vec<Seated>), Ended> {
    let mut stands = Reading {
        nth: start,
        held: 0,
        first: Value::Missing,
        before: Value::Missing,
        ended: true,
    };
    let mut out: Vec<Seated> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! {
        let ghost lines = lines_of(table@);
        let ghost all = all_stood(rows@);
    }
    proof! {
        assert(seats_of(out@) =~= Seq::empty());
        assert(all.take(0).len() == 0);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= rows@.len(),
            p is Session,
            breaks_by(*w, *p, *of),
            lines == lines_of(table@),
            all == all_stood(rows@),
            all_stand(rows@, table@.len() as int, many),
            all_seated(out@, table@.len() as int),
            forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
                *w,
                Ok((reading_of(stands), seats_of(out@))),
                formal_sessions(sessions_of(f, *p), lines, all.take(i as int), start as nat, s),
            ),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let row = rows[i].row;
        let found = read_row(w, p, table, row, at);
        proof_decl! { let ghost given = to_told(found); }
        proof! { assert(all[i as int] == stood_of(rows@[i as int])); }
        match found {
            Ok(((starts, ends), time)) => {
                let now = step(&stands, (starts, ends, &time), of)?;
                proof_decl! { let ghost was = seats_of(out@); }
                out.push(Seated {
                    row,
                    nth: now.nth,
                    first: again(&now.first),
                });
                proof! {
                    assert(seats_of(out@) =~= was.push(
                        (row as int, now.nth as nat, value_of(now.first)),
                    ));
                    assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
                        *w,
                        Ok((reading_of(now), seats_of(out@))),
                        formal_sessions(
                            sessions_of(f, *p), lines, all.take(i + 1), start as nat, s),
                    ) by {
                        lemma_one_more(*w, f, *p, *of, lines, all, start as nat, s, i as int);
                    }
                }
                stands = now;
            }
            Err(Ended::Row) => {
                proof! {
                    assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
                        *w,
                        Ok((reading_of(stands), seats_of(out@))),
                        formal_sessions(
                            sessions_of(f, *p), lines, all.take(i + 1), start as nat, s),
                    ) by {
                        lemma_one_more(*w, f, *p, *of, lines, all, start as nat, s, i as int);
                        assert(agrees(*w, given, row_told(f, *p, lines, row as int, s)));
                    }
                }
            }
            Err(why) => {
                proof! {
                    assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                        *w,
                        Err(why),
                        #[trigger] seated(sessions_of(f, *p), lines, all, start as nat, s),
                    ) by {
                        lemma_one_more(*w, f, *p, *of, lines, all, start as nat, s, i as int);
                        assert(agrees(*w, given, row_told(f, *p, lines, row as int, s)));
                        if formal_sessions(
                            sessions_of(f, *p), lines, all.take(i + 1), start as nat, s) is Err {
                            lemma_sessions_stop(
                                sessions_of(f, *p), lines, all, start as nat, s, i + 1);
                        }
                    }
                }
                return Err(why);
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    Ok((stands.nth, out))
}
