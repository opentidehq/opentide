//! `sequence`: rows in an order (specs/mir.md, "Sequences").
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::function::sorted;
use crate::keys::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::{far, prefixed, under};
use crate::value::*;
use crate::words::*;

verus! {

/// A step, its parts by what they read.
pub ghost struct StepOf {
    /// Its name.
    pub name: Text,
    /// Its rows.
    pub table: Table,
    /// Its key.
    pub by: Seq<Reads>,
    /// What its row must meet, beside the rows of the other steps.
    pub condition: Option<Says>,
    /// "The time from the first to the last of them."
    pub within: Option<Value>,
    /// What a time equal to it does.
    pub edge: Option<Edge>,
    /// Whether no such row may be there.
    pub forbid: bool,
    /// Its own `ties`.
    pub ties: Option<StepTies>,
}

/// The rest of a `sequence`, its options taken.
pub ghost struct SequenceOf {
    /// The steps as they are written.
    pub steps: Seq<StepOf>,
    /// How many times each stands: "that many steps alike".
    pub times: Seq<nat>,
    /// "Whose first term is a time."
    pub order: Seq<By>,
    /// "`false` when the steps may come in any order."
    pub in_order: bool,
    /// "One row may fill several steps, and is in order with itself."
    pub reuse: bool,
    /// How tied rows stand.
    pub ties: StepTies,
    /// "The longest time from the first row to the last."
    pub within: Option<Value>,
    /// What a time equal to it does.
    pub edge: Option<Edge>,
    /// The rows of `until`, their key, and its `edges`.
    pub until: Option<(Table, Seq<Reads>, Edges)>,
    /// Whether `within` must have passed.
    pub settled: bool,
    /// Which occurrences are output.
    pub pick: PickKind,
    /// `missing_key`.
    pub missing: MissingKey,
    /// `list_key`.
    pub list: ListKey,
}

/// "Two rows are the same row when the same events stand behind them"; two
/// with none, when their values are the same.
pub ghost enum Who {
    /// The events.
    Events(Set<Text>),
    /// The row.
    Values(Key),
}

/// The key of a row of a step.
pub ghost enum Shared {
    /// Its values.
    Is(Seq<Key>),
    /// It matches no other row.
    Alone(Who),
}

/// A row of a step, under one of its keys.
pub ghost struct Entry {
    /// The row.
    pub tuple: Tuple,
    /// Its number in its step's table.
    pub nth: nat,
    /// Which row it is.
    pub who: Who,
    /// Its key.
    pub key: Shared,
    /// Its time.
    pub at: Value,
    /// Its place in the order.
    pub place: Seq<Key>,
}

/// Which row a tuple is.
pub open spec fn who(t: Tuple) -> Who {
    if t.behind == Set::<Text>::empty() {
        Who::Values(key(Value::Map(t.row)))
    } else {
        Who::Events(t.behind)
    }
}

/// The rows of a step, each once under each of its keys.
pub open spec fn entries(s: SequenceOf, table: Table, by: Seq<Reads>, at: Scope) -> Fate<
    Seq<Entry>,
> {
    each_row(
        table.len(),
        |i: int|
            {
                let t = table[i];
                let here = |n: nat| at.part(n).on(i as nat, t.row);
                match both(
                    both(
                        row_keys(KeyedBy { terms: by, missing: s.missing, list: s.list }, here(0)),
                        place_of(s.order, here(1)),
                    ),
                    if s.order.len() > 0 {
                        (s.order[0].term)(here(2))
                    } else {
                        Ok(Value::Missing)
                    },
                ) {
                    Err(stop) => Err(stop),
                    Ok(((keys, place), time)) => Ok(
                        keys.map_values(
                            |k: RowKey|
                                Entry {
                                    tuple: t,
                                    nth: i as nat,
                                    who: who(t),
                                    key: match k {
                                        Some(values) => Shared::Is(as_keys(values)),
                                        None => Shared::Alone(who(t)),
                                    },
                                    at: one(time),
                                    place,
                                },
                        ),
                    ),
                }
            },
    )
}

/// One of the steps after each stands as often as its `times` says.
pub ghost struct Slot {
    /// Which step it is of.
    pub step: int,
    /// Whether it is forbidden.
    pub forbid: bool,
}

/// All of them, for the first `n` steps.
pub open spec fn slots(s: SequenceOf, n: nat) -> Seq<Slot>
    decreases n,
{
    if n == 0 || n > s.steps.len() || n > s.times.len() {
        Seq::empty()
    } else {
        let i = n - 1;
        slots(s, i as nat) + Seq::new(
            if s.steps[i].forbid {
                1
            } else {
                s.times[i]
            },
            |k: int| Slot { step: i, forbid: s.steps[i].forbid },
        )
    }
}

/// What a sequence is computed from.
pub ghost struct Search {
    /// The sequence.
    pub seq: SequenceOf,
    /// Its slots.
    pub slots: Seq<Slot>,
    /// Those that are not forbidden, as numbers of slots.
    pub wanted: Seq<int>,
    /// The rows of each step.
    pub tables: Seq<Seq<Entry>>,
    /// The rows of `until`.
    pub until: Seq<Entry>,
    /// "The engine breaks each tie once": the different rows, in one order.
    pub broken: Seq<Entry>,
    /// The run.
    pub run: Run,
    /// Where it is evaluated.
    pub at: Scope,
}

/// A row for each of the wanted slots so far, in their order.
pub type Found = Seq<Entry>;

/// Where a row stands in the one order of all, by which row it is.
pub open spec fn turn(broken: Seq<Entry>, who: Who) -> int
    decreases broken.len(),
{
    if broken.len() == 0 {
        0
    } else if broken.last().who == who {
        broken.len() - 1
    } else {
        turn(broken.drop_last(), who)
    }
}

/// Rows, each once by which row it is.
pub open spec fn once_each(rows: Seq<Entry>) -> Seq<Entry>
    decreases rows.len(),
{
    if rows.len() == 0 {
        rows
    } else {
        let before = once_each(rows.drop_last());
        if exists|i: int| 0 <= i < before.len() && (#[trigger] before[i]).who == rows.last().who {
            before
        } else {
            before.push(rows.last())
        }
    }
}

/// How two rows stand by the events behind them.
pub open spec fn by_event(came: Seq<Text>) -> spec_fn(Entry, Entry) -> Order {
    |a: Entry, b: Entry|
        numbers(came_at(came, a.tuple.behind) as int, came_at(came, b.tuple.behind) as int)
}

/// How two rows stand under a way to treat ties: in `order`, and those tied as
/// the engine broke the tie, where it does.
pub open spec fn stands(x: Search, ties: StepTies, a: Entry, b: Entry) -> Order {
    match places(x.seq.order, a.place, b.place, x.seq.order.len()) {
        Order::Tied => if ties is Pick {
            numbers(turn(x.broken, a.who), turn(x.broken, b.who))
        } else {
            Order::Tied
        },
        apart => apart,
    }
}

/// How two rows stand for "a state machine that reads rows once, in order".
pub open spec fn in_turn(x: Search) -> spec_fn(Entry, Entry) -> Order {
    |a: Entry, b: Entry| stands(x, StepTies::Pick, a, b)
}

/// Whether `a` comes before `b`: "tied rows are never in order", "in every
/// order", or as the engine broke the tie; and a row "is in order with itself"
/// where it may fill several steps.
pub open spec fn before(x: Search, ties: StepTies, a: Entry, b: Entry) -> bool {
    ||| stands(x, ties, a, b) is Before
    ||| ties is Together && stands(x, ties, a, b) is Tied
    ||| x.seq.reuse && a.who == b.who
}

/// Whether the time between two rows is within a limit: "no row is beyond" one
/// that does not measure it.
pub open spec fn near(a: Entry, b: Entry, within: Option<Value>, edge: Option<Edge>) -> bool {
    !far(a.at, b.at, within, edge)
}

/// Whether a row may follow another in steps alike: "which take their rows in
/// `order`", and "tied rows are in order as `ties` says, so with `apart` they
/// fill no two of them"; with `together` they do "once, in the order in which
/// the engine breaks the tie".
pub open spec fn next_alike(x: Search, a: Entry, b: Entry) -> bool {
    match stands(x, x.seq.ties, a, b) {
        Order::Before => true,
        Order::Tied => x.seq.ties is Together && turn(x.broken, a.who) < turn(x.broken, b.who),
        Order::After => false,
    }
}

/// The scope of a step's `where`: "reads the step's row, and with `\"of\"` the
/// other steps before it (a forbidden step: all others)".
pub open spec fn beside(x: Search, at: Scope, found: Found) -> Scope
    decreases found.len(),
{
    if found.len() == 0 || found.len() > x.wanted.len() {
        at
    } else {
        let i = found.len() - 1;
        beside(x, at, found.drop_last()).beside(
            x.seq.steps[x.slots[x.wanted[i]].step].name,
            found[i].tuple.row,
        )
    }
}

/// Whether a row passes its step's `where` beside some rows.
pub open spec fn fits(x: Search, step: int, row: Entry, found: Found) -> Fate<bool> {
    match x.seq.steps[step].condition {
        None => Ok(true),
        Some(says) => {
            let here = x.at.part(step as nat);
            match says(beside(x, here.on(row.nth, row.tuple.row), found)) {
                Ok(t) => Ok(t is True),
                Err(Stop::Row) => Ok(false),
                Err(stop) => Err(stop),
            }
        },
    }
}

/// Whether a row can fill the next wanted slot, but for its step's `where`:
/// "a different one to each unless `reuse` is true, so that `by` keys are
/// equal, […] the order holds and the time from first to last is within
/// `within`".
pub open spec fn extends(x: Search, found: Found, row: Entry) -> bool {
    let n = found.len() as int;
    let slot = x.slots[x.wanted[n]];
    let step = x.seq.steps[slot.step];
    let same_step = |i: int| x.slots[x.wanted[i]].step == slot.step;
    &&& forall|i: int|
        0 <= i < n ==> {
            let other = #[trigger] found[i];
            &&& other.key == row.key
            &&& near(other, row, x.seq.within, x.seq.edge)
            &&& other.who == row.who ==> x.seq.reuse && !same_step(i)
            &&& same_step(i) ==> near(other, row, step.within, step.edge)
        }
    &&& n > 0 && same_step(n - 1) ==> next_alike(x, found[n - 1], row)
    &&& n > 0 && x.seq.in_order ==> before(x, x.seq.ties, found[n - 1], row)
}

/// "The first and the last row are those in `order`, also when `in_order` is
/// false: which step they fill says nothing."
pub open spec fn end_of(x: Search, ties: StepTies, found: Found, latest: bool) -> Entry
    decreases found.len(),
{
    if found.len() <= 1 {
        found[0]
    } else {
        let best = end_of(x, ties, found.drop_last(), latest);
        let stands = stands(x, ties, found.last(), best);
        if (latest && stands is After) || (!latest && stands is Before) {
            found.last()
        } else {
            best
        }
    }
}

/// "No such row with the same key may fall between the first row and the
/// last; `edges` says whether the first's own place and the last's count as
/// between."
pub open spec fn cut_off(x: Search, found: Found) -> bool {
    let (first, last) = (end_of(x, x.seq.ties, found, false), end_of(x, x.seq.ties, found, true));
    match x.seq.until {
        None => false,
        Some((_, _, edges)) => exists|i: int|
            0 <= i < x.until.len() && {
                let u = #[trigger] x.until[i];
                &&& u.key == first.key
                &&& match stands(x, x.seq.ties, first, u) {
                    Order::Before => true,
                    Order::Tied => first_in(edges),
                    Order::After => false,
                }
                &&& match stands(x, x.seq.ties, u, last) {
                    Order::Before => true,
                    Order::Tied => last_in(edges),
                    Order::After => false,
                }
            },
    }
}

/// The last wanted slot before a slot, as its place among the wanted; -1 for
/// none.
pub open spec fn wanted_before(x: Search, slot: int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        -1
    } else if x.wanted[n - 1] < slot {
        n - 1
    } else {
        wanted_before(x, slot, (n - 1) as nat)
    }
}

/// Whether a row of a forbidden slot lies where none may, but for its step's
/// `where`: "between the rows of the steps around it; as the first step, none
/// before the first row and within `within` of the last; as the last step,
/// none after the last row and within `within` of the first".
pub open spec fn in_the_way(x: Search, slot: int, found: Found, row: Entry) -> bool {
    let left = wanted_before(x, slot, x.wanted.len());
    let right = left + 1;
    let ties = match x.seq.steps[x.slots[slot].step].ties {
        Some(ties) => ties,
        None => x.seq.ties,
    };
    let (first, last) = (end_of(x, ties, found, false), end_of(x, ties, found, true));
    &&& row.key == found[0].key
    &&& forall|i: int| 0 <= i < found.len() ==> (#[trigger] found[i]).who != row.who
    &&& if left < 0 {
        before(x, ties, row, first) && near(last, row, x.seq.within, x.seq.edge)
    } else if right >= x.wanted.len() {
        before(x, ties, last, row) && near(first, row, x.seq.within, x.seq.edge)
    } else {
        before(x, ties, found[left], row) && before(x, ties, row, found[right])
    }
}

/// Whether nothing forbidden is there, of the slots below `n`. A slot whose
/// neighbours are not all found yet says nothing.
pub open spec fn none_forbidden(x: Search, found: Found, n: nat) -> Fate<bool>
    decreases n,
{
    if n == 0 {
        Ok(true)
    } else {
        let slot = n - 1;
        match none_forbidden(x, found, slot as nat) {
            Err(stop) => Err(stop),
            Ok(false) => Ok(false),
            Ok(true) => {
                let step = x.slots[slot].step;
                let left = wanted_before(x, slot, x.wanted.len());
                let done = found.len() == x.wanted.len();
                let at_an_end = left < 0 || left + 1 >= x.wanted.len();
                if !x.slots[slot].forbid || (at_an_end && !done) || (!at_an_end && left + 1
                    >= found.len()) {
                    Ok(true)
                } else {
                    let rows = x.tables[step];
                    match each_row(
                        rows.len(),
                        |i: int|
                            if !in_the_way(x, slot, found, rows[i]) {
                                Ok(Seq::empty())
                            } else {
                                match fits(x, step, rows[i], found) {
                                    Err(stop) => Err(stop),
                                    Ok(true) => Ok(seq![i]),
                                    Ok(false) => Ok(Seq::empty()),
                                }
                            },
                    ) {
                        Err(stop) => Err(stop),
                        Ok(there) => Ok(there.len() == 0),
                    }
                }
            },
        }
    }
}

/// "With a forbidden last step. […] `true`: and `within` has passed since the
/// first row at the end of the run's window."
pub open spec fn has_settled(x: Search, found: Found) -> bool {
    let end = match x.run.end {
        Some(end) => end,
        None => x.run.now,
    };
    if !x.seq.settled || x.slots.len() == 0 || !x.slots.last().forbid {
        true
    } else {
        let first = end_of(x, x.seq.ties, found, false).at;
        match x.seq.within {
            Some(within) => match measured(first, Value::Time(end), within) {
                Some(away) => !(against(away, within) is Before),
                None => false,
            },
            None => false,
        }
    }
}

/// Whether nothing rules out a whole occurrence.
pub open spec fn allowed(x: Search, found: Found) -> Fate<bool> {
    if cut_off(x, found) || !has_settled(x, found) {
        Ok(false)
    } else {
        none_forbidden(x, found, x.slots.len())
    }
}

/// "`every`: all occurrences" that begin with these rows.
pub open spec fn every(x: Search, found: Found) -> Fate<Seq<Found>>
    decreases x.wanted.len() - found.len(),
{
    if found.len() >= x.wanted.len() {
        if found.len() == 0 {
            Ok(Seq::empty())
        } else {
            match allowed(x, found) {
                Err(stop) => Err(stop),
                Ok(true) => Ok(seq![found]),
                Ok(false) => Ok(Seq::empty()),
            }
        }
    } else {
        let step = x.slots[x.wanted[found.len() as int]].step;
        let rows = x.tables[step];
        each_row(
            rows.len(),
            |i: int|
                if !extends(x, found, rows[i]) {
                    Ok(Seq::empty())
                } else {
                    match fits(x, step, rows[i], found) {
                        Err(stop) => Err(stop),
                        Ok(false) => Ok(Seq::empty()),
                        Ok(true) => every(x, found.push(rows[i])),
                    }
                },
        )
    }
}

/// The unfinished occurrences: "each key has at most one […] waiting at each
/// step".
pub type Waiting = Map<(Shared, int), Found>;

/// A row under one key as some rows have it: the first of them, which are in
/// the order that the engine picks.
pub open spec fn first_of(rows: Seq<Entry>, row: Entry) -> Option<Entry>
    decreases rows.len(),
{
    if rows.len() == 0 {
        None
    } else if rows[0].who == row.who && rows[0].key == row.key {
        Some(rows[0])
    } else {
        first_of(rows.skip(1), row)
    }
}

/// It is one of them.
pub proof fn lemma_first_of(rows: Seq<Entry>, row: Entry)
    ensures
        first_of(rows, row) matches Some(one) ==> one.who == row.who && one.key == row.key
            && exists|k: int| 0 <= k < rows.len() && #[trigger] rows[k] == one,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let rest = rows.skip(1);
        lemma_first_of(rest, row);
        if rows[0].who != row.who || rows[0].key != row.key {
            if let Some(one) = first_of(rest, row) {
                let k = choose|k: int| 0 <= k < rest.len() && #[trigger] rest[k] == one;
                assert(rows[k + 1] == one);
            }
        }
    }
}

/// A row, under one key, as the step of a wanted slot has it.
pub open spec fn at_slot(x: Search, row: Entry, n: int) -> Option<Entry> {
    first_of(x.tables[x.slots[x.wanted[n]].step], row)
}

/// What one row does "for the steps from the last to the first", those from
/// `n - 1` down: "a row that matches step i and has an occurrence waiting at
/// step i − 1 that it can extend moves it to step i, replacing the one waiting
/// there; a row that matches the first step then starts a new one".
pub open spec fn fed(x: Search, waiting: Waiting, row: Entry, n: nat) -> Fate<(Waiting, Seq<Found>)>
    decreases n,
{
    if n == 0 {
        Ok((waiting, Seq::empty()))
    } else {
        let i = n - 1;
        let from = (row.key, i - 1);
        let found = if i == 0 {
            Some(Seq::empty())
        } else if waiting.contains_key(from) {
            Some(waiting[from])
        } else {
            None
        };
        match (at_slot(x, row, i), found) {
            (Some(row), Some(found)) if extends(x, found, row) => match fits(
                x,
                x.slots[x.wanted[i]].step,
                row,
                found,
            ) {
                Err(stop) => Err(stop),
                Ok(false) => fed(x, waiting, row, i as nat),
                Ok(true) => {
                    let grown = found.push(row);
                    // "Complete and no longer waiting; it is output unless a
                    // forbidden step or `until` rules it out."
                    let (moved, done) = if n == x.wanted.len() {
                        (waiting.remove(from), true)
                    } else {
                        (waiting.remove(from).insert((row.key, i), grown), false)
                    };
                    match if done {
                        allowed(x, grown)
                    } else {
                        Ok(false)
                    } {
                        Err(stop) => Err(stop),
                        Ok(out) => match fed(x, moved, row, i as nat) {
                            Err(stop) => Err(stop),
                            Ok((waiting, more)) => Ok(
                                (
                                    waiting,
                                    if out {
                                        seq![grown] + more
                                    } else {
                                        more
                                    },
                                ),
                            ),
                        },
                    }
                },
            },
            _ => fed(x, waiting, row, i as nat),
        }
    }
}

/// "`pending`: what a state machine finds that reads rows once, in order."
pub open spec fn pending(x: Search, rows: Seq<Entry>) -> Fate<(Waiting, Seq<Found>)>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Ok((Map::empty(), Seq::empty()))
    } else {
        match pending(x, rows.drop_last()) {
            Err(stop) => Err(stop),
            Ok((waiting, done)) => match fed(x, waiting, rows.last(), x.wanted.len()) {
                Err(stop) => Err(stop),
                Ok((waiting, more)) => Ok((waiting, done + more)),
            },
        }
    }
}

/// The rows a state machine reads: each once under each of its keys.
pub open spec fn once_by_key(rows: Seq<Entry>) -> Seq<Entry>
    decreases rows.len(),
{
    if rows.len() == 0 {
        rows
    } else {
        let (before, last) = (once_by_key(rows.drop_last()), rows.last());
        if exists|i: int|
            0 <= i < before.len() && (#[trigger] before[i]).who == last.who && before[i].key
                == last.key {
            before
        } else {
            before.push(last)
        }
    }
}

/// The rows of each step in the order in which the engine reads its copies of
/// one: "where a step has one row more than once under a key, the engine picks
/// which of them it reads".
pub open spec fn copies(e: Env, site: Site, tables: Seq<Seq<Entry>>) -> Seq<Seq<Entry>> {
    tables.map(|i: int, rows: Seq<Entry>| shuffled(e, site.at(Crumb::Part(i as nat)), rows))
}

/// "`one`: per key, one that the engine picks if there is any": the first of
/// each key, in the order it picks.
pub open spec fn one_per_key(all: Seq<Found>) -> Seq<Found>
    decreases all.len(),
{
    if all.len() == 0 {
        all
    } else {
        let before = one_per_key(all.drop_last());
        if exists|i: int|
            0 <= i < before.len() && (#[trigger] before[i])[0].key == all.last()[0].key {
            before
        } else {
            before.push(all.last())
        }
    }
}

/// The names of all columns of some rows.
pub open spec fn all_names(rows: Seq<Record>) -> Record
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        over(
            all_names(rows.drop_last()),
            rows.last().map_values(|c: (Text, Value)| (c.0, Value::Missing)),
        )
    }
}

/// "Each step's columns as `name.column`, lists in order when `times` is above
/// 1."
pub open spec fn step_columns(name: Text, rows: Seq<Record>) -> Record {
    if rows.len() == 1 {
        prefixed(name, rows[0])
    } else {
        over(
            Seq::empty(),
            all_names(rows).map_values(
                |c: (Text, Value)|
                    (under(name, c.0), Value::List(rows.map_values(|r: Record| value_at(r, c.0)))),
            ),
        )
    }
}

/// The output row of an occurrence, for the first `n` steps.
pub open spec fn output(x: Search, found: Found, n: nat) -> Record
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let of_step = Seq::new(found.len(), |i: int| i).filter(
            |i: int| x.slots[x.wanted[i]].step == n - 1,
        ).map_values(|i: int| found[i].tuple.row);
        let before = output(x, found, (n - 1) as nat);
        if of_step.len() == 0 {
            before
        } else {
            over(before, step_columns(x.seq.steps[n - 1].name, of_step))
        }
    }
}

/// The rows of some occurrences: each step's columns, "and `first` and `last`,
/// the times of its first and last row".
pub open spec fn rows_of(x: Search, found: Seq<Found>, n: nat) -> Table {
    found.map_values(
        |f: Found|
            Tuple {
                row: with(
                    with(output(x, f, n), "first"@, end_of(x, x.seq.ties, f, false).at),
                    "last"@,
                    end_of(x, x.seq.ties, f, true).at,
                ),
                behind: behind(f.map_values(|r: Entry| r.tuple)),
            },
    )
}

/// "One row per occurrence."
#[verifier::opaque_outside_module]
pub open spec fn sequence(e: Env, s: SequenceOf, run: Run, at: Scope) -> Fate<Table> {
    let tables = each(
        s.steps.len(),
        |i: int| entries(s, s.steps[i].table, s.steps[i].by, at.part(0).part(i as nat)),
    );
    let until = match s.until {
        Some((table, by, _)) => entries(s, table, by, at.part(1)),
        None => Ok(Seq::empty()),
    };
    match (tables, until) {
        (Err(stop), _) => Err(stop),
        (_, Err(stop)) => Err(stop),
        (Ok(tables), Ok(until)) => {
            let slots = slots(s, s.steps.len());
            let all = tables.flatten();
            let by_place = |a: Entry, b: Entry| places(s.order, a.place, b.place, s.order.len());
            let broken = sorted(
                shuffled(
                    e,
                    at.site.at(Crumb::Part(2)),
                    sorted(once_each(all + until), by_event(e.came)),
                ),
                by_place,
            );
            let x = Search {
                seq: s,
                slots,
                wanted: Seq::new(slots.len(), |i: int| i).filter(|i: int| !slots[i].forbid),
                tables: if s.pick is Pending {
                    copies(e, at.site.at(Crumb::Part(5)), tables)
                } else {
                    tables
                },
                until,
                broken,
                run,
                at: at.part(3),
            };
            let found = if s.pick is Pending {
                let read = sorted(once_by_key(x.tables.flatten()), in_turn(x));
                match pending(x, read) {
                    Err(stop) => Err(stop),
                    Ok((_, found)) => Ok(found),
                }
            } else {
                match every(x, Seq::empty()) {
                    Err(stop) => Err(stop),
                    Ok(found) => if s.pick is One {
                        Ok(one_per_key(shuffled(e, at.site.at(Crumb::Part(4)), found)))
                    } else {
                        Ok(found)
                    },
                }
            };
            match found {
                Err(stop) => Err(stop),
                Ok(found) => Ok(rows_of(x, found, s.steps.len())),
            }
        },
    }
}

} // verus!
