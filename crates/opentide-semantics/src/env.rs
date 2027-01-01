//! What a query runs on: traces, environments, runs, and what a term can read
//! (specs/mir.md, "Traces, rows and environments" and "Meaning").
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

use crate::module::{Choice, Opaque, Open};
use crate::value::{Record, Text, Value};
use crate::words::{Edges, OnFailure, Word};

verus! {

/// "An **event** has an identity, a source, a time it happened, a time it
/// became searchable, and fields."
pub ghost struct Event {
    /// "Equal for two rows exactly when they are the same event."
    pub id: Text,
    /// "The name of the source it is read from."
    pub source: Text,
    /// "When the event happened."
    pub time: int,
    /// "When it became searchable."
    pub arrived: int,
    /// Its fields.
    pub fields: Record,
}

/// "A **trace** is a finite set of events", here in some order, each once. An
/// environment gives every order there is, so which one it is says nothing.
pub ghost struct Trace {
    /// The times at which a scheduled plan runs, in order. A query with no
    /// schedule runs once, at the last, and a `stream` rule at each arrival up
    /// to it: `now` in a trace's JSON form, which has one time.
    pub times: Seq<int>,
    /// The events.
    pub events: Seq<Event>,
}

/// A row, and "the events behind" it ("Provenance").
pub ghost struct Tuple {
    /// Column names to values.
    pub row: Record,
    /// The identities of the events.
    pub behind: Set<Text>,
}

/// "A **table** is a multiset of rows: a table has no order". It is written
/// here as a sequence, whose order nothing may depend on but by way of
/// [`Env::order`].
pub type Table = Seq<Tuple>;

/// A step on the way to a place where a module is evaluated.
pub ghost enum Crumb {
    /// The part of a node, a term or a predicate with this number.
    Part(nat),
    /// The row, or the element, with this number.
    Row(nat),
    /// The named plan. One in `once` starts a way of its own, so that "every
    /// `ref` reads that table".
    Plan(Text),
    /// The aggregate of this name: what it is asked, the order of its values and
    /// its estimate are its own.
    Aggregate(Text),
}

/// Which run it is. One that an event starts goes by the event, so that an
/// event nothing reads changes the name of no other run.
pub ghost enum RunId {
    /// The run of a schedule with this number, from 0.
    Nth(nat),
    /// The run at the arrival of the event with this identity.
    Of(Text),
}

/// The place, and the row, at which something is evaluated. "In any other
/// plan, engine picks and boxes may differ between two `ref`s": they are
/// asked for by their site.
pub ghost struct Site {
    /// The run.
    pub run: RunId,
    /// The way there.
    pub way: Seq<Crumb>,
}

/// The answer for an open value: its candidate's number, or the value when
/// it has none.
pub ghost struct Pick {
    /// Which candidate.
    pub nth: nat,
    /// The value.
    pub value: Value,
}

/// What a box is asked.
pub ghost struct Ask {
    /// The call, with its signature.
    pub call: Opaque,
    /// Its arguments' values.
    pub args: Seq<Value>,
    /// The tables of its inputs.
    pub inputs: Seq<Table>,
    /// Where, and in which run.
    pub site: Site,
}

/// What a box answers.
pub ghost enum Reply {
    /// A value; of a plan, a map or a list of maps.
    Gives(Value),
    /// "What it does when it fails."
    Fails(OnFailure),
}

/// "An **environment** fixes what neither the query nor the trace does." It
/// is total: it answers whatever is asked.
pub ghost struct Env {
    /// "The contents of each reference table."
    pub references: spec_fn(Text) -> Seq<Record>,
    /// "One candidate for each open value", by its `id`: "open values with the
    /// same `id` share one answer".
    pub opened: spec_fn(Text) -> Pick,
    /// The same for an order of which no candidate is known: what it ranks a
    /// row by.
    pub orders: spec_fn(Text, Record) -> Value,
    /// "The answers of each box."
    pub boxes: spec_fn(Ask) -> Reply,
    /// "The engine's pick wherever a node leaves one": an order of so many
    /// rows, as their numbers.
    pub order: spec_fn(Site, nat) -> Seq<int>,
    /// The identities of the events in the order the engine has them, from which
    /// its pick starts where rows of several tables are tied: "`first` and
    /// `last` go by the order of the trace".
    pub came: Seq<Text>,
    /// What an engine gives for an aggregate it estimates, whose exact value
    /// is this one.
    pub estimates: spec_fn(Site, Value) -> Value,
}

/// "Each run fixes `now`, `start` and `end`, and sees the events that had
/// arrived."
pub ghost struct Run {
    /// Which it is.
    pub id: RunId,
    /// The time it runs at.
    pub now: int,
    /// Where the window it reads starts; `None` when it "reads all that came
    /// before".
    pub start: Option<int>,
    /// Where it ends.
    pub end: Option<int>,
    /// "Whether the ends belong to it."
    pub edges: Edges,
    /// The events it sees.
    pub events: Seq<Event>,
    /// The event at whose arrival it runs: it "raises only rows that have the
    /// new event behind them".
    pub started_by: Option<Text>,
}

impl Run {
    /// Its times alone: what a node that has an input may know of the run, whose
    /// events only a source reads.
    pub open spec fn times(self) -> Run {
        Run { events: Seq::empty(), ..self }
    }
}

/// Why a part has no value.
pub ghost enum Stop {
    /// `drop`: the row it was evaluated for goes.
    Row,
    /// "When any part fails the run, the run gives no rows."
    Run,
    /// "The platform turns the rule off."
    Off,
}

/// A value, or why there is none.
pub type Fate<T> = Result<T, Stop>;

/// What a term can read: "the row's value", the rows of the other sides, "a
/// value `apply` or `scalar` passes in", and "the element a list function,
/// `some` or `every` is looking at".
pub ghost struct Scope {
    /// The row.
    pub row: Record,
    /// The rows of the sides `of` names.
    pub of: Map<Text, Record>,
    /// The parameters.
    pub params: Map<Text, Value>,
    /// The elements.
    pub elements: Map<Text, Value>,
    /// Where it is read.
    pub site: Site,
}

impl Site {
    /// One step further.
    pub open spec fn at(self, step: Crumb) -> Site {
        Site { way: self.way.push(step), ..self }
    }
}

impl Scope {
    /// With nothing to read.
    pub open spec fn empty(site: Site) -> Scope {
        Scope {
            row: Seq::empty(),
            of: Map::empty(),
            params: Map::empty(),
            elements: Map::empty(),
            site,
        }
    }

    /// In the part with this number.
    pub open spec fn part(self, n: nat) -> Scope {
        Scope { site: self.site.at(Crumb::Part(n)), ..self }
    }

    /// Reading another row, the one with this number.
    pub open spec fn on(self, n: nat, row: Record) -> Scope {
        Scope { row, site: self.site.at(Crumb::Row(n)), ..self }
    }

    /// With the row of one more side.
    pub open spec fn beside(self, name: Text, row: Record) -> Scope {
        Scope { of: self.of.insert(name, row), ..self }
    }

    /// With an element, the one with this number.
    pub open spec fn element(self, n: nat, name: Text, v: Value) -> Scope {
        Scope { elements: self.elements.insert(name, v), site: self.site.at(Crumb::Row(n)), ..self }
    }

    /// With these parameters more.
    pub open spec fn given(self, params: Record) -> Scope {
        Scope { params: self.params.union_prefer_right(as_map(params)), ..self }
    }
}

/// A record as a map.
pub open spec fn as_map(r: Record) -> Map<Text, Value>
    decreases r.len(),
{
    if r.len() == 0 {
        Map::empty()
    } else {
        as_map(r.drop_last()).insert(r.last().0, r.last().1)
    }
}

/// The candidate an environment picks: "if one is its second candidate, all
/// are, so their lists have the same length".
pub open spec fn candidate<T>(e: Env, open: Open<T>) -> int {
    let nth = (e.opened)(open.id).nth;
    if open.candidates matches Some(of) && nth < of.len() {
        nth as int
    } else {
        0
    }
}

/// An option without its wrapping: the value written, the candidate picked, or
/// for `any` whichever the environment names.
pub open spec fn taken<T: Word>(e: Env, c: Choice<T>) -> T {
    match c {
        Choice::Set(v) => v,
        Choice::Open(open) => match open.candidates {
            Some(of) => of[candidate(e, open)],
            None => choose|v: T| #[trigger] v.word() == (e.opened)(open.id).value,
        },
    }
}

/// The same for an option that may be left out.
pub open spec fn taken_if<T: Word>(e: Env, c: Option<Choice<T>>) -> Option<T> {
    match c {
        Some(c) => Some(taken(e, c)),
        None => None,
    }
}

/// Whether these are the numbers below `n`, each once.
pub open spec fn is_order(s: Seq<int>, n: nat) -> bool {
    &&& s.len() == n
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] s[i] < n
    &&& forall|i: int, j: int| 0 <= i < j < n ==> #[trigger] s[i] != #[trigger] s[j]
}

/// The order the engine picks of `n` rows at a site: any there is.
pub open spec fn picked(e: Env, site: Site, n: nat) -> Seq<int> {
    let s = (e.order)(site, n);
    if is_order(s, n) {
        s
    } else {
        Seq::new(n, |i: int| i)
    }
}

/// The items in the order the engine picks.
pub open spec fn shuffled<T>(e: Env, site: Site, items: Seq<T>) -> Seq<T> {
    picked(e, site, items.len()).map_values(|i: int| items[i])
}

/// Where the first of these events is that stands behind a row; behind them all
/// when none does.
pub open spec fn came_at(came: Seq<Text>, behind: Set<Text>) -> nat
    decreases came.len(),
{
    if came.len() == 0 {
        0
    } else if behind.contains(came[0]) {
        0
    } else {
        1 + came_at(came.skip(1), behind)
    }
}

/// It is the first.
pub proof fn lemma_came_at(came: Seq<Text>, behind: Set<Text>)
    ensures
        came_at(came, behind) <= came.len(),
        came_at(came, behind) < came.len() ==> behind.contains(came[came_at(came, behind) as int]),
        forall|i: int| 0 <= i < came_at(came, behind) ==> !behind.contains(#[trigger] came[i]),
    decreases came.len(),
{
    if came.len() > 0 && !behind.contains(came[0]) {
        let rest = came.skip(1);
        lemma_came_at(rest, behind);
        assert forall|i: int| 0 <= i < came_at(came, behind) implies !behind.contains(
            #[trigger] came[i],
        ) by {
            if i > 0 {
                assert(came[i] == rest[i - 1]);
            }
        }
    }
}

/// What `f` gives for each number below `n`, or why one has nothing. "A part fails the run
/// whatever the parts beside it give", so a failure of the run wins over a row that goes,
/// whichever is written first; of two failures the first does.
pub open spec fn each<T>(n: nat, f: spec_fn(int) -> Fate<T>) -> Fate<Seq<T>>
    decreases n,
{
    if n == 0 {
        Ok(Seq::empty())
    } else {
        match both(each((n - 1) as nat, f), f(n - 1)) {
            Err(stop) => Err(stop),
            Ok((done, v)) => Ok(done.push(v)),
        }
    }
}

/// The same for rows, of which one that stops with [`Stop::Row`] is left out.
pub open spec fn each_row<T>(n: nat, f: spec_fn(int) -> Fate<Seq<T>>) -> Fate<Seq<T>>
    decreases n,
{
    if n == 0 {
        Ok(Seq::empty())
    } else {
        match each_row((n - 1) as nat, f) {
            Err(stop) => Err(stop),
            Ok(done) => match f(n - 1) {
                Err(Stop::Row) => Ok(done),
                Err(stop) => Err(stop),
                Ok(more) => Ok(done + more),
            },
        }
    }
}

/// What comes of a value, when there is one.
pub open spec fn and_then<T, U>(a: Fate<T>, f: spec_fn(T) -> Fate<U>) -> Fate<U> {
    match a {
        Ok(v) => f(v),
        Err(stop) => Err(stop),
    }
}

/// Both of two parts of one row. A failure of the run wins over a row that
/// goes, whichever is written first.
pub open spec fn both<T, U>(a: Fate<T>, b: Fate<U>) -> Fate<(T, U)> {
    match (a, b) {
        (Ok(a), Ok(b)) => Ok((a, b)),
        (Err(Stop::Row), Err(stop)) => Err(stop),
        (Err(stop), _) => Err(stop),
        (_, Err(stop)) => Err(stop),
    }
}

/// The union of the events behind some rows.
pub open spec fn behind(rows: Table) -> Set<Text>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Set::empty()
    } else {
        behind(rows.drop_last()).union(rows.last().behind)
    }
}

} // verus!
