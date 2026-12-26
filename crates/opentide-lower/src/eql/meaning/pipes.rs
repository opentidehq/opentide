//! What EQL's pipes mean. A first version: the conditions that Elasticsearch settles
//! before it reads an event are still being measured.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::column_of;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Asks, Expr, Pipe, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Fate, Table, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{reply, said_of_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

verus! {

/// The fields that order a query's events, by the names the request gives them.
pub ghost struct Clock {
    /// `timestamp_field`.
    pub time: Text,
    /// `tiebreaker_field`, where the request has one.
    pub tie: Option<Text>,
}

/// What stands before the pipes.
pub ghost enum Found {
    /// Sequences.
    Sequences,
    /// Events that a category or a condition picks.
    Events,
    /// Every event: the query asks for nothing.
    Everything,
    /// It is not said whether the query asks for something.
    Unsure,
}

/// Whether Elasticsearch settles a condition before it reads an event.
pub ghost enum Fixed {
    /// It does, and this is what the condition is of every event.
    Always(bool),
    /// It reads the events.
    Never,
    /// The pages and measurements don't say.
    Unsaid,
}

/// What is known of a condition before an event is read.
pub open spec fn fixed(e: Expr) -> Fixed {
    match e.says {
        Says::Bool(b) => Fixed::Always(b),
        Says::Field { .. } => Fixed::Never,
        _ => Fixed::Unsaid,
    }
}

/// What the query finds, as far as the pipes can tell the difference.
pub open spec fn found(asks: Asks) -> Found {
    match asks {
        Asks::Sequence(_) => Found::Sequences,
        Asks::Events(events) => if events.category is Some {
            Found::Events
        } else {
            match events.condition {
                Some(condition) => match fixed(condition) {
                    Fixed::Always(true) => Found::Everything,
                    Fixed::Unsaid => Found::Unsure,
                    _ => Found::Events,
                },
                None => Found::Unsure,
            }
        },
        _ => Found::Unsure,
    }
}

/// Whether this is a pipe that is computed here: `head` or `tail` with a count.
pub open spec fn counted(pipe: Pipe) -> bool {
    pipe.count is Some && (pipe.name@ == "head"@ || pipe.name@ == "tail"@)
}

/// The order of what is found: the earliest first, and no value before any value.
pub open spec fn ways(clock: Clock, of: Found) -> Seq<(Dir, Place)> {
    if !(of is Sequences) && clock.tie is Some {
        seq![(Dir::Asc, Place::First), (Dir::Asc, Place::First)]
    } else {
        seq![(Dir::Asc, Place::First)]
    }
}

/// What a row is ordered by. A sequence has the time of its last event, in `last`.
pub open spec fn ordered_by(clock: Clock, of: Found, row: Record) -> Seq<Value> {
    let held = |name: Text| one(column(Value::Map(row), name));
    if of is Sequences {
        seq![held("last"@)]
    } else {
        match clock.tie {
            Some(tie) => seq![held(column_of(clock.time)), held(column_of(tie))],
            None => seq![held(column_of(clock.time))],
        }
    }
}

/// The rows as numbers in their order, the earliest first.
pub open spec fn in_order(clock: Clock, of: Found, rows: Table, order: Seq<int>) -> bool {
    &&& is_order(order, rows.len())
    &&& is_sorted(rows, order, ways(clock, of), |row: Record| ordered_by(clock, of, row))
}

/// The places that are kept, from `lo` and before `hi`.
pub ghost struct Window {
    /// The first place.
    pub lo: int,
    /// The place after the last.
    pub hi: int,
}

/// `n` places of a window, from its front or from its back.
pub open spec fn narrowed(w: Window, front: bool, n: int) -> Window {
    if front {
        Window { lo: w.lo, hi: if w.lo + n < w.hi { w.lo + n } else { w.hi } }
    } else {
        Window { lo: if w.hi - n > w.lo { w.hi - n } else { w.lo }, hi: w.hi }
    }
}

/// The window after each pipe in turn. A pipe of the name `front` keeps places at
/// the front of the window, the other one at its back.
pub open spec fn window(w: Window, front: Text, pipes: Seq<Pipe>) -> Window
    decreases pipes.len(),
{
    if pipes.len() == 0 {
        w
    } else {
        let pipe = pipes.last();
        narrowed(window(w, front, pipes.drop_last()), pipe.name@ == front, pipe.count->0 as int)
    }
}

/// What head and tail keep of the rows that are in order.
///
/// Of sequences, each pipe keeps the first or the last of what the one before gave.
///
/// Of events, the first pipe sets the end that places are counted from: `head` the
/// earliest, `tail` the latest. Its count is where it stops, also where there are
/// fewer events. A later pipe of the same name stops no later, and one of the other
/// name counts back from there. Of `any where true`, `head` too counts from the latest.
pub open spec fn kept(of: Found, pipes: Seq<Pipe>, rows: Table, order: Seq<int>) -> Table {
    let first = pipes[0];
    let line = order.map_values(|i: int| rows[i]);
    if of is Sequences {
        taken(window(Window { lo: 0, hi: line.len() as int }, "head"@, pipes), line)
    } else {
        let from_latest = first.name@ == "tail"@ || of is Everything;
        taken(
            window(Window { lo: 0, hi: first.count->0 as int }, first.name@, pipes),
            if from_latest {
                line.reverse()
            } else {
                line
            },
        )
    }
}

/// The rows at the places of a window; a place with no row gives none.
pub open spec fn taken(w: Window, line: Table) -> Table {
    let lo = if w.lo < 0 { 0 } else { w.lo };
    let hi = if w.hi > line.len() { line.len() as int } else { w.hi };
    if lo < hi {
        line.subrange(lo, hi)
    } else {
        Seq::empty()
    }
}

/// "A box": what Elasticsearch answers when it is asked by the pipe's name, with the
/// texts of its arguments, about the rows before it.
pub open spec fn asked_rows(env: Env, pipe: Pipe, before: Table, after: Fate<Table>) -> bool {
    exists|ask: Ask|
        #![trigger reply(env, ask)]
        {
            &&& ask.call.name == pipe.name@
            &&& ask.args == pipe.args@.map_values(|a: opentide_eql::reading::Arg| Value::Str(a.text@))
            &&& ask.inputs == seq![before]
            &&& after == said_of_all(reply(env, ask), seq![before])
        }
}

/// How many of the first pipes are computed here.
pub open spec fn run(pipes: Seq<Pipe>) -> nat
    decreases pipes.len(),
{
    if pipes.len() == 0 || !counted(pipes[0]) {
        0
    } else {
        1 + run(pipes.drop_first())
    }
}

/// Whether `after` is what the pipes may give of the rows `before`. Rows that tie may
/// be in either order, and one order is used by all of a run of `head` and `tail`.
pub open spec fn piped(
    env: Env,
    clock: Clock,
    of: Found,
    pipes: Seq<Pipe>,
    before: Table,
    after: Fate<Table>,
) -> bool
    decreases pipes.len(),
    via piped_ends
{
    if pipes.len() == 0 {
        after matches Ok(rows) && rows.to_multiset() == before.to_multiset()
    } else if of is Unsure || !counted(pipes[0]) {
        exists|between: Fate<Table>|
            #![trigger asked_rows(env, pipes[0], before, between)]
            asked_rows(env, pipes[0], before, between) && match between {
                Err(stop) => after == Err::<Table, _>(stop),
                Ok(rows) => piped(env, clock, of, pipes.drop_first(), rows, after),
            }
    } else {
        let n = run(pipes) as int;
        exists|order: Seq<int>|
            #![trigger in_order(clock, of, before, order)]
            in_order(clock, of, before, order) && piped(
                env,
                clock,
                of,
                pipes.skip(n),
                kept(of, pipes.take(n), before, order),
                after,
            )
    }
}

#[via_fn]
proof fn piped_ends(
    env: Env,
    clock: Clock,
    of: Found,
    pipes: Seq<Pipe>,
    before: Table,
    after: Fate<Table>,
) {
    lemma_run(pipes);
}

/// A run is no longer than the pipes, and has the first one where it is computed.
proof fn lemma_run(pipes: Seq<Pipe>)
    ensures
        run(pipes) <= pipes.len(),
        pipes.len() > 0 && counted(pipes[0]) ==> run(pipes) > 0,
    decreases pipes.len(),
{
    if pipes.len() > 0 && counted(pipes[0]) {
        lemma_run(pipes.drop_first());
    }
}

} // verus!
