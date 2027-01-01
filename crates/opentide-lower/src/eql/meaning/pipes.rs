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
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use super::conditions::{constant, constants, order_of};
#[cfg(verus_keep_ghost)]
use super::values::literal_in;
#[cfg(verus_keep_ghost)]
use super::{Asked, column_of};
#[cfg(verus_keep_ghost)]
use crate::index::Order;
#[cfg(verus_keep_ghost)]
use crate::indexed::compared as in_order_of;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands};
#[cfg(verus_keep_ghost)]
use crate::told::{one_meets, plain};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{Asks, Expr, Pipe, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Fate, Table, is_order, taken as word_taken, taken_if};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{reply, said_of_all};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Op;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dir, Place};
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
    /// what Elasticsearch computes (such as `length("ab") == 2` or `1 + 1 == 2`).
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
///
/// Measured on 9.5.6, of five events where every condition below holds, with `head 1`
/// (the earliest where the events are read, the latest where the condition is settled
/// first, as for `any where true`):
/// - A sure field read where this looks is read, also where the condition holds of
///   every event: `n * 0 == 0`, `n + null == null`, `n != null`, `concat(s, null) == null`,
///   `startsWith(s, "")`, `s like "*"` keep the earliest.
/// - A condition beside a value is not looked into, as Elasticsearch may settle it first:
///   `(n > 0 or true) == true`, `(n > 0 and false) == false`, `(n > 0 or true) != false`,
///   `(n > 0 or true) in (true)` and `string(n > 0 or true) == "true"` keep the latest,
///   `(n > 0 and true) == true` and `(not n > 0) == false` the earliest.
/// - Nor are the values of a list: `"a" in~ ("A", s)` and `"a" in~ (s, "a")` keep the
///   latest, `"a" in~ ("b", s)` and `"a" in~ (s)` the earliest; `in` and `:`, `like`,
///   `regex` with a field among the values are refused ("Comparisons against fields are
///   not (currently) supported", or a parse error).
/// - A field without a name counts as one that is read, as the meaning of a condition
///   reads it of the event. Elasticsearch refuses every query that has one: `args[0]`
///   ("Array indexes are not supported") and an empty quoted name ("Unknown column []").
/// - Lineage, refused ("Process relationships are not supported"), and what has no variant
///   (`Other`) do not count.
pub open spec fn reads(e: Expr) -> bool
    decreases e,
{
    match e.says {
        Says::Field { name, optional } => !optional,
        Says::Unnamed(_) => true,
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

/// What a comparison is asked of before any event is read: any one, since a comparison of
/// two literals reads nothing of it (`lemma_constants_read_nothing`).
pub open spec fn before_events() -> Asked {
    arbitrary()
}

/// A comparison of two literals, a number with its sign among them, as Elasticsearch
/// settles it when it plans the query: what it answers of every event (`constants`).
///
/// Measured on 9.5.6, of five events, with `head 1`: `true` keeps the latest, as `any where
/// true` does; `false` and no answer keep the first that the other part of an `or` finds;
/// `not` keeps the latest of `false`, and nothing of no answer. True: `1.5 == 1.50`,
/// `-1.5 == -1.50`, `1 == 1.0`, `1.5 < 2.5`, `-0 == 0`, `1e-400 == 0`,
/// `9007199254740993 == 9007199254740992.0`, `0.1 == 0.1000000000000000055511151231257827`,
/// `"a" < "b"`, `"B" < "a"`, `false < true`, `null != 1.5`. False: `2.5 <= 1.5`,
/// `0 == -0.0`, `-1e-400 == 0`, `1.5 != 1.50`, `"b" < "a"`, `true < false`,
/// `9007199254740993 == 9007199254740992`. No answer: `1 == "1"`, `true == 1`, `"a" < 1`,
/// `1.5 < null`. Of 2,000 random comparisons of two literals (`null`, truth values, texts
/// of `aAbB0 éz😀｡`, whole numbers and doubles with and without a sign, up to `2^63 - 1`
/// and `1e308`), each asked as `any where c` and `any where not (c)`, 1,904 were as
/// `constants` says and 77 were orders of a text with a character above U+FFFF, which
/// `constants` did not have in Java's order then; Elasticsearch refuses 19: 13 write
/// `\u00e9`, which EQL does not read, and 6 `-4.9e-324` (`double overflow`). With
/// `units_ordered`, 600 more random orders of texts, of characters on both sides of U+FFFF,
/// are all as `constants` says; 47 of them another way in the order of characters.
pub open spec fn compared(left: Expr, sign: Sign, right: Expr) -> Settled {
    let q = before_events();
    match constants(q, constant(q, left), sign, constant(q, right)) {
        Some(true) => Settled::True,
        Some(false) => Settled::False,
        None => Settled::Null,
    }
}

/// Whatever a comparison of two values is asked of, `constants` says the same of it: the
/// one thing it reads there is how texts and times are in order, which no option changes.
pub proof fn lemma_constants_read_nothing(q: Asked, other: Asked, a: Value, sign: Sign, b: Value)
    ensures
        constants(q, a, sign, b) == constants(other, a, sign, b),
{
    if !(sign is Eq) && !(sign is Ne) {
        let op = match order_of(sign) {
            Order::Lt => Op::Lt,
            Order::Le => Op::Le,
            Order::Gt => Op::Gt,
            Order::Ge => Op::Ge,
        };
        lemma_order_reads_nothing(q, other, op, a, b);
    }
}

/// An order of two values, as a comparison of constants asks it, takes nothing of what
/// it is asked of.
proof fn lemma_order_reads_nothing(q: Asked, other: Asked, op: Op, a: Value, b: Value)
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
    ensures
        in_order_of(q.env, q.own, op, a, b) == in_order_of(other.env, other.own, op, a, b),
{
    hide(compare);
    let test = plain(op, Case::Exact);
    let (items, values) = (listed(one(a)), seq![b]);
    if in_order_of(q.env, q.own, op, a, b) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < items.len() && 0 <= j < values.len() && #[trigger] compare(
                q.env,
                q.own,
                test,
                items[i],
                values[j],
            ) is True;
        lemma_plain_order(q, other, op, items[i], values[j]);
        assert(one_meets(other.env, other.own, op, Case::Exact, a, values));
    }
    if in_order_of(other.env, other.own, op, a, b) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < items.len() && 0 <= j < values.len() && #[trigger] compare(
                other.env,
                other.own,
                test,
                items[i],
                values[j],
            ) is True;
        lemma_plain_order(q, other, op, items[i], values[j]);
        assert(one_meets(q.env, q.own, op, Case::Exact, a, values));
    }
}

/// The same of two values.
#[verifier::spinoff_prover]
proof fn lemma_plain_order(q: Asked, other: Asked, op: Op, x: Value, y: Value)
    requires
        op is Lt || op is Le || op is Gt || op is Ge,
    ensures
        compare(q.env, q.own, plain(op, Case::Exact), x, y) == compare(
            other.env,
            other.own,
            plain(op, Case::Exact),
            x,
            y,
        ),
{
    let p = plain(op, Case::Exact);
    assert(word_taken(q.env, p.case) == word_taken(other.env, p.case));
    assert(taken_if(q.env, p.convert) == taken_if(other.env, p.convert));
}

/// Whether a side is a literal that is compared here: `null`, a truth value, a text, or a
/// number with or without a sign that Elasticsearch reads as a `long` or a `double`.
/// Another, such as `9223372036854775808`, is not said here.
pub open spec fn literal(of: Expr) -> bool {
    literal_in(of) is Some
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
        Says::Compare(left, sign, right) if literal(*left) && literal(*right) => compared(
            *left,
            sign,
            *right,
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

/// Whether no row has a column `$place`. No event has one: Elasticsearch allows a field
/// `$place` (measured on 9.5.6: an index maps it as a `long`, `` any where `$place` == 7 ``
/// finds the event that has 7, and the event comes back with it in its `_source`), but the
/// column of a field has its first `$` doubled (`column_of`), so that field is the column
/// `$$place`, and an event's one other column is `$time`. So this leaves out no event; of
/// sequences, what says the columns of their rows says it. A statement of what the pipes
/// keep may take it of the rows before them.
pub open spec fn unplaced(rows: Table) -> bool {
    forall|i: int, k: int|
        0 <= i < rows.len() && 0 <= k < rows[i].row.len() ==> (#[trigger] rows[i].row[k]).0
            != "$place"@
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
///
/// The rows are given to it in an order that is not said: a box asks the engine about its
/// whole input, a table, which "has no order", and nothing the query writes orders it (the
/// order of the pipes before it is that of what they keep, not of what they give). So the
/// input is any arrangement of `before`, and `after` is what the box says of that one.
pub open spec fn asked_rows(env: Env, pipe: Pipe, before: Table, after: Fate<Table>) -> bool {
    asked_by(
        env,
        pipe.name@,
        pipe.args@.map_values(|a: opentide_eql::reading::Arg| a.text@),
        before,
        after,
    )
}

/// The same by any name and with any texts: a query that is left to Elasticsearch whole is
/// asked by what it is (`sequence`), with its text, about the events.
pub open spec fn asked_by(
    env: Env,
    name: Text,
    texts: Seq<Text>,
    before: Table,
    after: Fate<Table>,
) -> bool {
    exists|ask: Ask|
        #![trigger reply(env, ask)]
        {
            &&& ask.call.name == name
            &&& ask.args == texts.map_values(|text: Text| Value::Str(text))
            &&& ask.inputs.len() == 1
            &&& ask.inputs[0].to_multiset() == before.to_multiset()
            &&& after == said_of_all(reply(env, ask), None, ask.inputs)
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
