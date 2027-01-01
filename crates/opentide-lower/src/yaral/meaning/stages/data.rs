//! The rows a query reads: the UDM events and the detections of the run, the entity graph, the
//! data tables and the rows of the stages before it.
//!
//! - An event's row is the one the MIR's definition gives every event (`nodes::event_row`): its
//!   fields, with its identity under `$id` and its time under `$time`, which is what
//!   `metadata.id` and `metadata.event_timestamp` read (profile, "fields" and "time").
//! - A rule or a search reads the events of its run: those whose time is in the run's window
//!   (`nodes::source` with the run's ends), as every source of the MIR does.
//! - "The entity graph (`graph.`) is a table whose rows hold for an interval" (profile,
//!   "fields"): the rows of the reference `graph`. A data table's rows are those of the
//!   reference of its name. Neither has a time of its own.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Run, Tuple};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::time_or_missing;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::source;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_time;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Clock;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::Typing;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::unspecified;

verus! {

/// A row of a source: its fields, when it was where it has a time, and the identity of the event
/// it is where it is one.
pub ghost struct Source {
    /// Its fields.
    pub record: Record,
    /// Its time, in nanoseconds.
    pub time: Option<int>,
    /// The identity of its event: a row of the graph, of a data table or of a stage has none.
    pub id: Option<Text>,
}

/// The rows a query reads.
pub ghost struct Data {
    /// The UDM events.
    pub events: Seq<Source>,
    /// The detections (`detection.`, "composite detections").
    pub detections: Seq<Source>,
    /// The entity graph.
    pub graph: Seq<Source>,
    /// A data table's rows, by its name without the `%`.
    pub tables: spec_fn(Text) -> Seq<Source>,
    /// The rows of each named stage before this one.
    pub stages: Map<Text, Seq<Source>>,
}

/// A row of the MIR's source as a row of ours: its time and identity are its `$time` and `$id`.
pub open spec fn sourced(t: Tuple) -> Source {
    Source {
        record: t.row,
        time: match value_at(t.row, "$time"@) {
            Value::Time(at) => Some(at),
            _ => None,
        },
        id: match value_at(t.row, "$id"@) {
            Value::Str(id) => Some(id),
            _ => None,
        },
    }
}

/// The events of one source that a run reads: those whose time is in its window.
pub open spec fn of_source(run: Run, name: Text) -> Seq<Source> {
    source(
        run.events,
        seq![name],
        Clock::Time,
        time_or_missing(run.start),
        time_or_missing(run.end),
        run.edges,
    ).map_values(|t: Tuple| sourced(t))
}

/// Records without a time and without an event.
pub open spec fn untimed(rows: Seq<Record>) -> Seq<Source> {
    rows.map_values(|r: Record| Source { record: r, time: None, id: None })
}

/// The rows of a run and of an environment: the UDM events are those of the source `events`,
/// the detections those of `detection`, the entity graph is the reference `graph` and a data
/// table the reference of its name.
pub open spec fn data_of(env: Env, run: Run) -> Data {
    Data {
        events: of_source(run, "events"@),
        detections: of_source(run, "detection"@),
        graph: untimed((env.references)("graph"@)),
        tables: |name: Text| untimed((env.references)(name)),
        stages: Map::empty(),
    }
}

/// Whether a value is the zero value of its type: "\"\" for string, 0 for numbers, false for
/// booleans, the value in position 0 for enumerated types" (match syntax). That is the
/// value with the number 0, which a list has first where it has it (`fields::unspecified`): the
/// list of an entity's type starts with `ASSET`, whose number is 1 (UDM field list), so none of its
/// values is zero. A value that is missing, as an entity's type may be, is none of the listed ones
/// and counts as zero here.
pub open spec fn is_zero(v: Value, of: Typing) -> bool {
    match v {
        Value::Missing => true,
        Value::Bool(b) => !b,
        Value::Int(n) => n == 0,
        Value::Real(bits) => bits == 0 || bits == 0x8000_0000_0000_0000u64,
        Value::Str(s) => s.len() == 0 || (of matches Typing::Enum(names) && names.len() > 0
            && unspecified(names[0]) && s == names[0]),
        _ => false,
    }
}

/// The time that a value says: a time, or the text of one.
pub open spec fn time_in(v: Value) -> Option<int> {
    match v {
        Value::Time(n) => Some(n),
        Value::Str(s) => read_time(s),
        _ => None,
    }
}

} // verus!
