//! What a term can read, and what stays the same during a run (specs/mir.md,
//! "Meaning").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{self as formal, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, holds, place, value_at};
use opentide_semantics::words::Edges;

use crate::budget::Budget;
use crate::columns::find;
use crate::compared::same_text;
#[cfg(verus_keep_ghost)]
use crate::given::given_of;
use crate::given::{Environment, Row};
use crate::module::Module;
use crate::read::characters;
use crate::source::Seen;
#[cfg(verus_keep_ghost)]
use crate::source::seen_of;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of};
#[cfg(verus_keep_ghost)]
use crate::view::module_of;

/// Values by their names, the last bound first: parameters, or elements.
#[verus_verify]
pub(crate) enum Bound<'a> {
    /// None.
    Nothing,
    /// One more than before.
    One(&'a Bound<'a>, &'a str, &'a Value),
    /// All of a record more.
    All(&'a Bound<'a>, &'a Row),
}

/// The rows of the sides that `of` names, the last first.
#[verus_verify]
pub(crate) enum Sides<'a> {
    /// None.
    Nothing,
    /// One more than before.
    One(&'a Sides<'a>, &'a str, &'a Row),
}

/// What a term can read.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Scope<'a> {
    /// The row.
    pub(crate) row: &'a Row,
    /// The rows of the sides.
    pub(crate) of: &'a Sides<'a>,
    /// The parameters.
    pub(crate) params: &'a Bound<'a>,
    /// The elements.
    pub(crate) elements: &'a Bound<'a>,
    /// How many plans, terms and tests it is inside of.
    pub(crate) deep: usize,
}

/// The times of a run, in nanoseconds.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Times {
    /// The time it runs at.
    pub(crate) now: i64,
    /// Where the window it reads starts.
    pub(crate) start: Option<i64>,
    /// Where it ends.
    pub(crate) end: Option<i64>,
}

/// What stays the same during a run.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) struct Here<'a> {
    /// The module.
    pub(crate) module: &'a Module,
    /// The environment.
    pub(crate) env: &'a Environment,
    /// The run's times.
    pub(crate) times: Times,
    /// The events the run sees.
    pub(crate) events: &'a Vec<Seen<'a>>,
    /// Whether the ends of its window belong to it.
    pub(crate) edges: Edges,
    /// How many `ref`s may still be followed.
    pub(crate) left: usize,
    /// The steps it may still take.
    pub(crate) budget: &'a Budget,
}

verus! {

/// The values by their names, to the definition.
pub open(crate) spec fn bound_of(of: Bound) -> Map<Text, Means>
    decreases of,
{
    match of {
        Bound::Nothing => Map::empty(),
        Bound::One(before, name, v) => bound_of(*before).insert(name@, value_of(*v)),
        Bound::All(before, row) => bound_of(*before).union_prefer_right(as_map(record_of(*row))),
    }
}

/// The sides, to the definition.
pub open(crate) spec fn sides_of(of: Sides) -> Map<Text, Record>
    decreases of,
{
    match of {
        Sides::Nothing => Map::empty(),
        Sides::One(before, name, row) => sides_of(*before).insert(name@, record_of(*row)),
    }
}

/// Whether both read the same, wherever that is.
pub open(crate) spec fn scope_is(at: Scope, s: formal::Scope) -> bool {
    &&& s.row == record_of(*at.row)
    &&& s.of == sides_of(*at.of)
    &&& s.params == bound_of(*at.params)
    &&& s.elements == bound_of(*at.elements)
}

/// A time that may not be there, to the definition.
pub open(crate) spec fn time_of(at: Option<i64>) -> Option<int> {
    match at {
        Some(at) => Some(at as int),
        None => None,
    }
}

/// Whether these are the times of a run.
pub open(crate) spec fn times_are(of: Times, run: formal::Run) -> bool {
    &&& run.now == of.now
    &&& run.start == time_of(of.start)
    &&& run.end == time_of(of.end)
}

/// Whether a run's world is this one, in an environment that gives every
/// answer that is known here.
pub open(crate) spec fn suits(w: Here, f: World) -> bool {
    &&& f.module == module_of(*w.module)
    &&& extends(f.env, given_of(*w.env))
    &&& times_are(w.times, f.run)
    &&& f.run.events == seen_of(w.events@)
    &&& f.run.edges == w.edges
    &&& f.left == w.left
}

/// Some run's world is this one.
pub(crate) proof fn lemma_some_world(w: Here) -> (f: World)
    ensures
        suits(w, f),
{
    World {
        module: module_of(*w.module),
        env: crate::given::lemma_some_env(*w.env),
        run: formal::Run {
            id: arbitrary(),
            now: w.times.now as int,
            start: time_of(w.times.start),
            end: time_of(w.times.end),
            edges: w.edges,
            events: seen_of(w.events@),
            started_by: None,
        },
        left: w.left as nat,
    }
}

/// A record as a map has the names of the record.
pub(crate) proof fn lemma_as_map(r: Record, name: Text)
    ensures
        as_map(r).contains_key(name) == holds(r, name),
        holds(r, name) ==> as_map(r)[name] == value_at(r, name),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_as_map(r.drop_last(), name);
        lemma_place_bound(r.drop_last(), name);
    }
}

/// A name's place is in the record.
proof fn lemma_place_bound(r: Record, name: Text)
    ensures
        -1 <= place(r, name) < r.len(),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_place_bound(r.drop_last(), name);
    }
}

} // verus!

#[verus_verify]
impl Bound<'_> {
    /// The value with a name.
    #[verus_spec(r =>
        ensures
            match r {
                Some(v) => bound_of(*self).contains_key(name@) && bound_of(*self)[name@] == value_of(*v),
                None => !bound_of(*self).contains_key(name@),
            },
        decreases *self,
    )]
    pub(crate) fn get(&self, name: &[char]) -> Option<&Value> {
        match self {
            Bound::Nothing => None,
            Bound::One(before, own, v) => {
                if same_text(name, own) {
                    Some(v)
                } else {
                    before.get(name)
                }
            }
            Bound::All(before, row) => {
                proof! {
                    lemma_as_map(record_of(**row), name@);
                }
                match find(row, name) {
                    Some(i) => {
                        proof! { assert(record_of(**row)[i as int].1 == value_of(row@[i as int].1)); }
                        Some(&row[i].1)
                    }
                    None => before.get(name),
                }
            }
        }
    }
}

#[verus_verify]
impl Sides<'_> {
    /// The row of a side.
    #[verus_spec(r =>
        ensures
            match r {
                Some(row) => sides_of(*self).contains_key(name@) && sides_of(*self)[name@] == record_of(*row),
                None => !sides_of(*self).contains_key(name@),
            },
        decreases *self,
    )]
    pub(crate) fn get(&self, name: &[char]) -> Option<&Row> {
        match self {
            Sides::Nothing => None,
            Sides::One(before, own, row) => {
                if same_text(name, own) {
                    Some(row)
                } else {
                    before.get(name)
                }
            }
        }
    }
}

/// The value with a name, or `missing`.
#[verus_spec(r =>
    ensures
        value_of(r) == if bound_of(*of).contains_key(name@) {
            bound_of(*of)[name@]
        } else {
            Means::Missing
        },
)]
pub(crate) fn named(of: &Bound<'_>, name: &str) -> Value {
    match of.get(characters(name).as_slice()) {
        Some(v) => crate::keyed::again(v),
        None => Value::Missing,
    }
}
