//! What a search of Splunk's means, apart from its lowering: the words that every
//! part of the meaning is said in.
//!
//! A search takes events and gives results. What a condition of `search` holds of is
//! in [`terms`], what an expression of `eval` and `where` gives in [`values`], and
//! what each command gives in [`stages`].
//! They are written from the profile (`data/catalogs/spl/mir/*.toml`), the measured
//! cases (`tests/cases/spl.json`) and Splunk's pages, by authors who had not read the
//! lowering. "Profile" in a comment quotes `profile.toml`.
//!
//! What no page says is one of two things. Where the profile leaves it open, the
//! environment says which candidate is taken. Where a part has no meaning at all, it
//! is a box: Splunk's own answer.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Fraction, Kind as Cast};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::table::{Clock, Column, Kind};
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;

pub mod calls;
pub mod stages;
pub mod terms;
pub mod values;

verus! {

/// What a condition or a value is asked of.
pub ghost struct On {
    /// What Splunk does where nobody says it.
    pub env: Env,
    /// The tokenizers a module declares by itself.
    pub own: Map<Text, Text>,
    /// "`now()` is the time the search started" (profile, "time").
    pub now: int,
    /// The time zone of the user the search runs as, where it is known.
    pub zone: Option<Text>,
    /// The text that was read: the search with its macros expanded. A part that has
    /// no meaning is asked by what is written there.
    pub read: Text,
    /// The columns of the row.
    pub row: Record,
    /// What the stages before have made of them.
    pub cols: Layout,
    /// The value of each element that a list function looks at, by the element's
    /// name in the module.
    pub held: Map<Text, Value>,
}

/// What the stages of a search have made of the columns.
pub ghost struct Layout {
    /// What is known of each column that a stage made, by its name in the search.
    pub known: Map<Text, Column>,
    /// Whether the rows have no other.
    pub closed: bool,
    /// What `_time` is.
    pub clock: Clock,
    /// Whether `_indextime` is the event's own, which no stage has set or taken away: "after
    /// `fields -` or `rename`, the field is not there" (#5604, measured).
    pub arrival: bool,
    /// The names of the search that stand for an element a list function looks at,
    /// each with the element's name in the module.
    pub elements: Map<Text, Text>,
}

// ---- What is left open, and boxes
/// The name of what the profile leaves open.
pub open spec fn open_name(name: Text) -> Text {
    "spl:"@ + name
}

/// "The time zone of the user the search runs as, which is a setting of the user"
/// (profile, `zone`). An environment that opens it with no text is given UTC.
pub open spec fn zone_of(on: On) -> Text {
    match on.zone {
        Some(zone) => zone,
        None => match (on.env.opened)(open_name("zone"@)).value {
            Value::Str(zone) => zone,
            _ => "UTC"@,
        },
    }
}

/// The row as a box is given it: without the module's own columns.
pub open spec fn whole_row(on: On) -> Value {
    Value::Map(visible(on.row))
}

// ---- Fields
/// The column a module has for a field: a module's own columns begin with `$`, so a
/// field of the search whose name begins with one has one more.
pub open spec fn column_of(name: Text) -> Text {
    doubled(name)
}

/// A column of the row.
pub open spec fn read(on: On, at: Text) -> Value {
    one(column(Value::Map(on.row), at))
}

/// Whether the rows may have a field.
pub open spec fn may_have(cols: Layout, name: Text) -> bool {
    !cols.closed || cols.known.contains_key(name) || (name == "_time"@ && cols.clock is Own)
}

/// Whether a name is still the time at which the event was indexed.
pub open spec fn is_arrival(cols: Layout, name: Text) -> bool {
    name == "_indextime"@ && cols.arrival && !cols.closed && !cols.known.contains_key(name)
}

/// Where a module has a field: "`$time` is `_time`, `$arrived` is `_indextime`"
/// (profile, "fields"), until a stage makes a column of that name.
pub open spec fn place_of(cols: Layout, name: Text) -> Text {
    if name == "_time"@ && cols.clock is Own {
        "$time"@
    } else if is_arrival(cols, name) {
        "$arrived"@
    } else {
        column_of(name)
    }
}

/// What a field holds: a text, a number, a time, several of them, or nothing. A time
/// is one here, which Splunk has as a number of seconds: [`plain`] is that.
pub open spec fn field(on: On, name: Text) -> Value {
    if on.cols.elements.contains_key(name) {
        let element = on.cols.elements[name];
        if on.held.contains_key(element) {
            one(on.held[element])
        } else {
            Value::Missing
        }
    } else {
        read(on, place_of(on.cols, name))
    }
}

/// What is known of a field from the search alone.
pub open spec fn known_of(cols: Layout, name: Text) -> Column {
    if cols.elements.contains_key(name) {
        Column { kind: Kind::Text, list: false, evaluated: false }
    } else if name == "_time"@ && cols.clock is Own || is_arrival(cols, name) {
        Column { kind: Kind::Time, list: false, evaluated: false }
    } else if cols.known.contains_key(name) {
        cols.known[name]
    } else {
        Column { kind: Kind::Text, list: true, evaluated: false }
    }
}

/// The seconds since the epoch that a time is.
pub open spec fn seconds_of(time: Value) -> Value {
    cast(time, Cast::Real, Some(1_000_000_000int), Fraction::Cut)
}

/// A value as Splunk has it: a time is its seconds.
pub open spec fn plain(v: Value) -> Value {
    if v is Time {
        seconds_of(v)
    } else {
        v
    }
}

/// A time as a module holds one: its nanoseconds fit 64 bits.
pub open spec fn is_time(v: Value) -> bool {
    v matches Value::Time(n) && -0x8000_0000_0000_0000 <= n <= 0x7fff_ffff_ffff_ffff
}

/// Whether one value, which is no list, is of a kind. Of a text nothing is known but
/// that it is no time: a time is only in a column that is known to be of times.
pub open spec fn is_of(kind: Kind, v: Value) -> bool {
    match kind {
        Kind::Text => !(v is Time),
        Kind::Num => v is Int || v is Real,
        Kind::Time => is_time(v),
        Kind::Str => v is Str,
    }
}

/// Whether a column of which this is known can hold a value.
pub open spec fn can_hold(of: Column, v: Value) -> bool {
    &&& v is List ==> of.list && !(of.kind is Time)
    &&& !(v is Missing) ==> forall|i: int|
        0 <= i < listed(v).len() ==> is_of(of.kind, #[trigger] listed(v)[i])
}

} // verus!
