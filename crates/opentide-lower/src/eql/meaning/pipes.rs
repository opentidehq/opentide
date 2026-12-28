//! What EQL's pipes mean, from Elastic's page on pipes
//! (<https://www.elastic.co/docs/reference/query-languages/eql/eql-pipe-ref>) and from
//! what Elasticsearch 9.5.6 answers.
//!
//! Two things a request may say are not taken into account. Its `size` also lowers the
//! count of the first pipe: with `size` 2, `tail 8 | head 3` is answered as
//! `tail 2 | head 3`. With `result_position` `head`, `any where true` is read like
//! any other query.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::column_of;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Asks, Expr, Pipe, Says, Sign};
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
    /// It does: the condition is true of every event, or of none.
    Always(bool),
    /// It reads the events.
    Never,
    /// Not said here: it takes the index mapping (an optional field), or computing
    /// what Elasticsearch computes (such as `1 == 1.0` or `length("ab") == 2`).
    Unsaid,
}

/// The same, apart for a condition that "has no answer": `not` of it has none
/// either.
pub ghost enum Settled {
    /// True of every event.
    True,
    /// False of every event.
    False,
    /// No answer, so true of no event.
    Null,
    /// The events are read.
    Reads,
    /// Not said here.
    Unsaid,
}

/// Whether a value is computed from a field, so that Elasticsearch cannot have it
/// before it reads an event. An optional field doesn't count: it is `null` where no
/// index has it. A part with `and`, `or` or `not` doesn't count either: `x or true`
/// is true whatever `x` is.
pub open spec fn reads(e: Expr) -> bool
    decreases e,
{
    match e.says {
        Says::Field { name, optional } => !optional,
        Says::Signed { minus, of } => reads(*of),
        Says::Math(one, rest) => reads(*one) || exists|i: int|
            0 <= i < rest@.len() && reads(#[trigger] rest@[i].1),
        Says::Compare(left, sign, right) => reads(*left) || reads(*right),
        Says::Among { of, negated, how, values } => reads(*of),
        Says::Call { name, folded, args } => exists|i: int|
            0 <= i < args@.len() && reads(#[trigger] args@[i]),
        _ => false,
    }
}

/// The number that a text of digits writes; `None` for any other text.
pub open spec fn whole(text: Text) -> Option<nat>
    decreases text.len(),
{
    if text.len() == 0 || !('0' <= text.last() <= '9') {
        None
    } else if text.len() == 1 {
        Some((text.last() as int - '0' as int) as nat)
    } else {
        match whole(text.drop_last()) {
            Some(before) => Some((before * 10 + (text.last() as int - '0' as int)) as nat),
            None => None,
        }
    }
}

/// Whether what is written is a literal that is compared here.
pub open spec fn literal(says: Says) -> bool {
    says is Null || says is Bool || says is Text || says is Number
}

/// Whether two equal or two unequal values meet a comparison, `below` where the
/// first is the lesser one.
pub open spec fn meets(sign: Sign, equal: bool, below: bool) -> Settled {
    let holds = match sign {
        Sign::Eq => equal,
        Sign::Ne => !equal,
        Sign::Lt => below,
        Sign::Le => below || equal,
        Sign::Gt => !below && !equal,
        Sign::Ge => !below,
    };
    if holds {
        Settled::True
    } else {
        Settled::False
    }
}

/// A comparison of two literals. Measured: `null == null` is true and `null == 1`
/// false; `<` and its like with `null` have no answer; texts differ by letter case.
/// Which of two texts comes first, and numbers that aren't whole, are not said here.
pub open spec fn compared(left: Says, sign: Sign, right: Says) -> Settled {
    let equality = sign is Eq || sign is Ne;
    if left is Null || right is Null {
        if equality {
            meets(sign, left is Null && right is Null, false)
        } else {
            Settled::Null
        }
    } else {
        match (left, right) {
            (Says::Bool(a), Says::Bool(b)) if equality => meets(sign, a == b, false),
            (Says::Text(a), Says::Text(b)) if equality => meets(sign, a@ == b@, false),
            (Says::Number(a), Says::Number(b)) => match (whole(a@), whole(b@)) {
                (Some(x), Some(y)) => meets(sign, x == y, x < y),
                _ => Settled::Unsaid,
            },
            _ => Settled::Unsaid,
        }
    }
}

/// What is known of a condition before an event is read. Measured: a false part
/// settles an `and` and a true part an `or`, whatever stands beside it; `true and x`
/// and `false or x` are `x`; `null or x` is `x`, and `null and x` has no answer
/// unless `x` is false. A comparison, a list or a function that reads a field is
/// never settled, also where it holds of every event (`x == 1 or x != 1`,
/// `s : "*"`, `b or x == 1`).
pub open spec fn settled(e: Expr) -> Settled
    decreases e,
{
    match e.says {
        Says::Bool(b) => if b {
            Settled::True
        } else {
            Settled::False
        },
        Says::Null => Settled::Null,
        Says::Not(of) => match settled(*of) {
            Settled::True => Settled::False,
            Settled::False => Settled::True,
            other => other,
        },
        Says::And(of) => if exists|i: int|
            0 <= i < of@.len() && settled(#[trigger] of@[i]) is False {
            Settled::False
        } else if exists|i: int| 0 <= i < of@.len() && settled(#[trigger] of@[i]) is Unsaid {
            Settled::Unsaid
        } else if exists|i: int| 0 <= i < of@.len() && settled(#[trigger] of@[i]) is Null {
            Settled::Null
        } else if exists|i: int| 0 <= i < of@.len() && settled(#[trigger] of@[i]) is Reads {
            Settled::Reads
        } else {
            Settled::True
        },
        Says::Or(of) => if exists|i: int| 0 <= i < of@.len() && settled(#[trigger] of@[i]) is True {
            Settled::True
        } else if exists|i: int| 0 <= i < of@.len() && settled(#[trigger] of@[i]) is Unsaid {
            Settled::Unsaid
        } else if exists|i: int| 0 <= i < of@.len() && settled(#[trigger] of@[i]) is Reads {
            Settled::Reads
        } else if exists|i: int| 0 <= i < of@.len() && settled(#[trigger] of@[i]) is Null {
            Settled::Null
        } else {
            Settled::False
        },
        Says::Compare(left, sign, right) if literal(left.says) && literal(right.says) => compared(
            left.says,
            sign,
            right.says,
        ),
        _ => if reads(e) {
            Settled::Reads
        } else {
            Settled::Unsaid
        },
    }
}

/// [`settled`] as far as a whole condition goes, where no answer is as good as false.
pub open spec fn fixed(e: Expr) -> Fixed {
    match settled(e) {
        Settled::True => Fixed::Always(true),
        Settled::False | Settled::Null => Fixed::Always(false),
        Settled::Reads => Fixed::Never,
        Settled::Unsaid => Fixed::Unsaid,
    }
}

/// What the query finds, as far as the pipes can tell the difference. A category
/// asks for something, also the string `"any"`. `join` is refused, and so is a pipe
/// after `sample`.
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

/// Whether this is a pipe that is computed here: `head <max>` or `tail <max>`, with
/// "Required, integer" its one argument. Elasticsearch takes none above 2147483647.
pub open spec fn counted(pipe: Pipe) -> bool {
    &&& pipe.name@ == "head"@ || pipe.name@ == "tail"@
    &&& pipe.args@.len() == 1
    &&& pipe.count matches Some(n) && n <= 0x7fff_ffff
}

/// The order of what is found: the earliest first, and a row without a value before
/// the others (measured, for the time and for the tiebreaker).
pub open spec fn ways(clock: Clock, of: Found) -> Seq<(Dir, Place)> {
    if !(of is Sequences) && clock.tie is Some {
        seq![(Dir::Asc, Place::First), (Dir::Asc, Place::First)]
    } else {
        seq![(Dir::Asc, Place::First)]
    }
}

/// What a row is ordered by. Sequences are in the order in which they ended, not
/// began: by `last`. Elasticsearch puts two that ended at one time by the tiebreaker
/// of their last events, which a row does not have: here they tie.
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
        Window {
            lo: w.lo,
            hi: if w.lo + n < w.hi {
                w.lo + n
            } else {
                w.hi
            },
        }
    } else {
        Window {
            lo: if w.hi - n > w.lo {
                w.hi - n
            } else {
                w.lo
            },
            hi: w.hi,
        }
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

/// A window moved back, no wider and no narrower, until it ends at the last of `len`
/// rows or starts at the first.
pub open spec fn pushed_in(w: Window, len: int) -> Window {
    let wide = w.hi - w.lo;
    let lo = if w.lo + wide <= len {
        w.lo
    } else if len > wide {
        len - wide
    } else {
        0
    };
    Window { lo, hi: lo + wide }
}

/// The rows at the places of a window; a place with no row gives none.
pub open spec fn taken(w: Window, line: Table) -> Table {
    let lo = if w.lo < 0 {
        0
    } else {
        w.lo
    };
    let hi = if w.hi > line.len() {
        line.len() as int
    } else {
        w.hi
    };
    if lo < hi {
        line.subrange(lo, hi)
    } else {
        Seq::empty()
    }
}

/// What a run of `head` and `tail` keeps of the rows that are in order.
///
/// The page: `head` "starting with the earliest matches", `tail` "starting with the
/// most recent matches". So the first pipe says from which end places are counted.
/// It keeps the places up to its count; a later pipe of the same name stops no later,
/// and one of the other name counts back from there.
///
/// Of events, the places are counted on where there are fewer rows than a count:
/// of four events, `tail 5 | head 3` gives two, the third and fourth latest, as
/// there is no fifth.
///
/// Of sequences, a window that runs past the last row is moved back: of four
/// sequences `tail 5 | head 3` gives the first three. Yet `head 13 | tail 4 | head 1`
/// of eleven gives the tenth, so it is not each pipe taken of what the last one gave.
///
/// Of `any where true`, `head` too counts from the latest, though the page says
/// "earliest".
///
/// Measured where one page of the request (`fetch_size`, 1000 events) holds every
/// event. With more, Elasticsearch looks for the sequences of a first `tail` from
/// the latest event back, and gives those that began latest; that is not said here.
pub open spec fn kept(of: Found, pipes: Seq<Pipe>, rows: Table, order: Seq<int>) -> Table {
    let first = pipes[0];
    let earliest_first = order.map_values(|i: int| rows[i]);
    let from_latest = first.name@ == "tail"@ || of is Everything;
    let line = if from_latest {
        earliest_first.reverse()
    } else {
        earliest_first
    };
    let places = window(Window { lo: 0, hi: first.count->0 as int }, first.name@, pipes);
    taken(
        if of is Sequences {
            pushed_in(places, line.len() as int)
        } else {
            places
        },
        line,
    )
}

/// "A box": what Elasticsearch answers when it is asked by the pipe's name, with the
/// texts of its arguments, about the rows before it. 9.5.6 refuses every pipe but
/// `head` and `tail`.
pub open spec fn asked_rows(env: Env, pipe: Pipe, before: Table, after: Fate<Table>) -> bool {
    exists|ask: Ask|
        #![trigger reply(env, ask)]
        {
            &&& ask.call.name == pipe.name@
            &&& ask.args == pipe.args@.map_values(
                |a: opentide_eql::reading::Arg| Value::Str(a.text@),
            )
            &&& ask.inputs == seq![before]
            &&& after == said_of_all(reply(env, ask), None, seq![before])
        }
}

/// Whether a pipe is computed here, `last` being whether the one before it was a `tail`, and
/// `turned` whether a pipe has counted from the other end than the one before it. Of
/// sequences, Elasticsearch keeps one window of places and moves it back inside the rows once,
/// at the end, and a pipe that turns a second time cannot say where the window stands after the
/// rows that came before it: that pipe, and all after it, are asked.
pub open spec fn computed(of: Found, last: Option<bool>, turned: bool, pipe: Pipe) -> bool {
    &&& counted(pipe)
    &&& !(of is Sequences && turns(last, pipe) && turned)
}

/// Whether a pipe counts from the other end than the one before it.
pub open spec fn turns(last: Option<bool>, pipe: Pipe) -> bool {
    last is Some && last->0 != (pipe.name@ == "tail"@)
}

/// How many of the first pipes are computed here, after `last` and `turned`.
pub open spec fn run_after(of: Found, last: Option<bool>, turned: bool, pipes: Seq<Pipe>) -> nat
    decreases pipes.len(),
{
    if pipes.len() == 0 || !computed(of, last, turned, pipes[0]) {
        0
    } else {
        1 + run_after(
            of,
            Some(pipes[0].name@ == "tail"@),
            turned || turns(last, pipes[0]),
            pipes.drop_first(),
        )
    }
}

/// How many of the first pipes are computed here.
pub open spec fn run(of: Found, pipes: Seq<Pipe>) -> nat {
    if of is Unsure {
        0
    } else {
        run_after(of, None, false, pipes)
    }
}

/// Whether `after` is what each pipe gives when Elasticsearch is asked by its name, in turn,
/// of the rows `before`. The rows come out in an order that is not said.
pub open spec fn asked_all(env: Env, pipes: Seq<Pipe>, before: Table, after: Fate<Table>) -> bool
    decreases pipes.len(),
{
    if pipes.len() == 0 {
        after matches Ok(rows) && rows.to_multiset() == before.to_multiset()
    } else {
        exists|between: Fate<Table>|
            #![trigger asked_rows(env, pipes[0], before, between)]
            asked_rows(env, pipes[0], before, between) && match between {
                Err(stop) => after == Err::<Table, _>(stop),
                Ok(rows) => asked_all(env, pipes.drop_first(), rows, after),
            }
    }
}

/// Whether `after` is what the pipes may give of the rows `before`: the first `run` of them
/// are computed over one order of the rows, where rows that tie may be in either order, and
/// each pipe after those is asked, with what is before it.
pub open spec fn piped(
    env: Env,
    clock: Clock,
    of: Found,
    pipes: Seq<Pipe>,
    before: Table,
    after: Fate<Table>,
) -> bool {
    let n = run(of, pipes) as int;
    if n == 0 {
        asked_all(env, pipes, before, after)
    } else {
        exists|order: Seq<int>|
            #![trigger in_order(clock, of, before, order)]
            in_order(clock, of, before, order) && asked_all(
                env,
                pipes.skip(n),
                kept(of, pipes.take(n), before, order),
                after,
            )
    }
}

/// Of four events, `tail 5 | head 3` keeps the third and fourth latest.
proof fn example_past_the_rows(line: Table)
    requires
        line.len() == 4,
    ensures
        taken(narrowed(Window { lo: 0, hi: 5 }, false, 3), line) == line.subrange(2, 4),
{
}

/// Of nine sequences, `head 20 | tail 3 | head 1` gives the last.
proof fn example_moved_back(line: Table)
    requires
        line.len() == 9,
    ensures
        taken(pushed_in(narrowed(narrowed(Window { lo: 0, hi: 20 }, false, 3), true, 1), 9), line)
            == line.subrange(8, 9),
{
}

/// A run is no longer than the pipes, and its first pipe is computed.
pub proof fn lemma_run_after(of: Found, last: Option<bool>, turned: bool, pipes: Seq<Pipe>)
    ensures
        run_after(of, last, turned, pipes) <= pipes.len(),
        run_after(of, last, turned, pipes) > 0 ==> computed(of, last, turned, pipes[0]),
    decreases pipes.len(),
{
    if pipes.len() > 0 && computed(of, last, turned, pipes[0]) {
        lemma_run_after(
            of,
            Some(pipes[0].name@ == "tail"@),
            turned || turns(last, pipes[0]),
            pipes.drop_first(),
        );
    }
}

} // verus!
