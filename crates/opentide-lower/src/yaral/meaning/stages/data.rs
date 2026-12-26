//! The rows a query reads, and what a record has at a path.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Event};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{joined, read_time};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds as has_name, listed, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Typing, schema_field};

verus! {

/// A row of a source: its fields, and when it was, where it has a time.
pub ghost struct Source {
    /// Its fields.
    pub record: Record,
    /// Its time, in nanoseconds.
    pub time: Option<int>,
}

/// The rows a query reads.
pub ghost struct Data {
    /// The UDM events.
    pub events: Seq<Source>,
    /// The detections (`detection.`, "composite detections").
    pub detections: Seq<Source>,
    /// The entity graph: "a table whose rows hold for an interval" (profile, "fields").
    pub graph: Seq<Source>,
    /// A data table's rows, by its name without the `%`.
    pub tables: spec_fn(Text) -> Seq<Source>,
    /// The rows of each named stage before this one.
    pub stages: Map<Text, Seq<Source>>,
}

/// The events of one source of a trace.
pub open spec fn of_source(trace: Seq<Event>, source: Text) -> Seq<Source> {
    trace.filter(|e: Event| e.source == source).map_values(
        |e: Event| Source { record: e.fields, time: Some(e.time) },
    )
}

/// Records without a time.
pub open spec fn untimed(rows: Seq<Record>) -> Seq<Source> {
    rows.map_values(|r: Record| Source { record: r, time: None })
}

/// The rows of a trace and of an environment: the events by their source, the entity graph and
/// the data tables from the environment's references.
pub open spec fn data_of(env: Env, trace: Seq<Event>) -> Data {
    Data {
        events: of_source(trace, "events"@),
        detections: of_source(trace, "detection"@),
        graph: untimed((env.references)("graph"@)),
        tables: |name: Text| untimed((env.references)(name)),
        stages: Map::empty(),
    }
}

/// The names of a path with dots between them.
pub open spec fn dotted(names: Seq<Text>) -> Text {
    joined(names, seq!['.'])
}

/// How many names, from `k` on, make a field that the record has. A record names a field by its
/// whole path down to the first map or list: `principal.ip`, or `about` and then `ip`.
pub open spec fn first_field(r: Record, names: Seq<Text>, k: nat) -> Option<nat>
    decreases names.len() + 1 - k,
{
    if k == 0 || k > names.len() {
        None
    } else if has_name(r, dotted(names.take(k as int))) {
        Some(k)
    } else {
        first_field(r, names, k + 1)
    }
}

/// Every value at a path, in each element of the lists on the way, in their order.
pub open spec fn under(v: Value, names: Seq<Text>) -> Seq<Value>
    decreases names.len(), v,
{
    if names.len() == 0 {
        seq![v]
    } else {
        match v {
            Value::Map(r) => match first_field(r, names, 1) {
                Some(k) => if 0 < k <= names.len() {
                    under(value_at(r, dotted(names.take(k as int))), names.skip(k as int))
                } else {
                    Seq::empty()
                },
                None => Seq::empty(),
            },
            Value::List(items) => Seq::new(
                items.len(),
                |i: int|
                    if 0 <= i < items.len() {
                        under(items[i], names)
                    } else {
                        Seq::empty()
                    },
            ).flatten(),
            _ => Seq::empty(),
        }
    }
}

/// The whole of what a record has at a path: nothing, one value, or the elements of them all.
/// "Of a map and of a repeated field it is the whole" (profile, "select").
pub open spec fn whole(r: Record, names: Seq<Text>) -> Option<Value> {
    let found = under(Value::Map(r), names);
    if found.len() == 0 {
        None
    } else if found.len() == 1 {
        Some(found[0])
    } else {
        Some(Value::List(found.map_values(|v: Value| listed(v)).flatten()))
    }
}

/// The type of a path that starts in a message of the schema.
pub open spec fn typing_at(message: Text, names: Seq<Text>) -> Typing
    decreases names.len(),
{
    if names.len() == 0 {
        Typing::Message(message)
    } else {
        match schema_field(message, names[0]) {
            None => Typing::Unknown,
            Some((of, _)) => if names.len() == 1 {
                of
            } else {
                match of {
                    Typing::Message(below) => typing_at(below, names.skip(1)),
                    _ => Typing::Unknown,
                }
            },
        }
    }
}

/// Whether a value is the zero value of its type: "\"\" for string, 0 for numbers, false for
/// booleans, the value in position 0 for enumerated types" (match syntax). A value that is
/// missing, as an entity's type may be, is none of the listed ones and counts as zero here.
pub open spec fn is_zero(v: Value, of: Typing) -> bool {
    match v {
        Value::Missing => true,
        Value::Bool(b) => !b,
        Value::Int(n) => n == 0,
        Value::Real(bits) => bits == 0 || bits == 0x8000_0000_0000_0000u64,
        Value::Str(s) => s.len() == 0 || (of matches Typing::Enum(names) && names.len() > 0 && s
            == names[0]),
        Value::Time(n) => n == 0,
        Value::Duration(n) => n == 0,
        _ => false,
    }
}

/// The zero value that a field without a value shows, where its type has one.
pub open spec fn zero_of(of: Typing) -> Option<Value> {
    match of {
        Typing::Text => Some(Value::Str(Seq::empty())),
        Typing::Int => Some(Value::Int(0)),
        Typing::Real => Some(Value::Real(0)),
        Typing::Bool => Some(Value::Bool(false)),
        Typing::Enum(names) => if names.len() > 0 {
            Some(Value::Str(names[0]))
        } else {
            None
        },
        _ => None,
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
