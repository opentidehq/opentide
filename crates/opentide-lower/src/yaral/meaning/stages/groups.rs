//! `match`: the windows, the key of a group and the zero-value filter.
//!
//! - "`$key over <duration>`: Creates fixed, overlapping time intervals. The system defines the
//!   overlap and alignment to catch events near boundaries" (windowing logic): how far apart they
//!   start is open (`hop_step`), and where the first does (`hop_origin`).
//! - "`by 1h`: Creates windows for each hour (for example, `[00:00:00-00:59:59]`,
//!   `[01:00:00-01:59:59]`)" (windowing logic): blocks that have their start and not their end.
//!   Where those of a size that does not divide a day start is open (`tumbling_origin`).
//! - "`$key over <duration> [before|after] $pivot`: Anchors the window to a specific pivot
//!   event"; "the 1-minute window starts at the `$proc` timestamp", "the 5-minute window ends at
//!   the `$alert` timestamp" (windowing logic). Whether an event at its far end is in it is open
//!   (`window_edges`).
//! - "Google SecOps implicitly filters out zero values for all placeholders that are used in the
//!   `match` section", not "if a placeholder is assigned to a function", and not with
//!   `allow_zero_values` (match syntax). A search does not (profile, "missing").
//! - In Search, string variables of `match` are lowercased where case is ignored (known issues).
//!
//! A rule without `match` gives a row for each event that meets the condition (profile, "empty
//! input"), so its group is the events of a row. "Aggregate searches specify the match keyword or
//! use aggregate functions in the output" (select and unselect): a search with an aggregate and no
//! `match` has one group.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{date, day_number, fold};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Part, Query, Window, WindowKind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::data::{Source, is_zero};
#[cfg(verus_keep_ghost)]
use super::events::{Ctx, Held, Member, asked_of, joined, rows_of};
#[cfg(verus_keep_ghost)]
use super::outcomes::is_aggregated;
#[cfg(verus_keep_ghost)]
use super::reads::{is_table, match_by, once, parts_of, placeholders, sides, variables};
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, Typing};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::functions::search_ignores;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::value;

verus! {

/// A window of time, in nanoseconds.
pub ghost struct Span {
    /// `window_start`.
    pub start: int,
    /// `window_end`.
    pub end: int,
    /// Whether an event at the start is in it.
    pub with_start: bool,
    /// Whether one at the end is.
    pub with_end: bool,
}

/// Whether a time is in a window.
pub open spec fn within(of: Span, at: int) -> bool {
    &&& of.start < at || (of.with_start && of.start == at)
    &&& at < of.end || (of.with_end && at == of.end)
}

/// Nanoseconds of seconds.
pub open spec fn nanos(seconds: int) -> int {
    seconds * 1_000_000_000
}

/// The nanoseconds of a day.
pub open spec fn day() -> int {
    nanos(86_400)
}

/// Where the blocks of a size start: on the day where the size divides it, else open.
pub open spec fn tumbling_origin(env: Env, size: int) -> int {
    if day() % size == 0 {
        0
    } else {
        match (env.opened)("yaral:tumbling_origin"@).value {
            Value::Time(at) => at,
            _ => 0,
        }
    }
}

/// The block that has a time: each has its start and not its end.
pub open spec fn block(at: int, size: int, origin: int) -> Span {
    let start = origin + (at - origin) / size * size;
    Span { start, end: start + size, with_start: true, with_end: false }
}

/// How far apart hop windows start: what the environment says, above nothing and not above the
/// size, else the size.
pub open spec fn hop_step(env: Env, size: int) -> int {
    match (env.opened)("yaral:hop_step"@).value {
        Value::Duration(step) => if 0 < step <= size {
            step
        } else {
            size
        },
        _ => size,
    }
}

/// A time at which a hop window starts.
pub open spec fn hop_origin(env: Env) -> int {
    match (env.opened)("yaral:hop_origin"@).value {
        Value::Time(at) => at,
        _ => 0,
    }
}

/// The hop windows that have a time.
pub open spec fn hops(at: int, size: int, step: int, origin: int) -> Seq<Span> {
    let low = (at - size - origin) / step + 1;
    let high = (at - origin) / step;
    Seq::new(
        if high < low {
            0
        } else {
            (high - low + 1) as nat
        },
        |k: int|
            Span {
                start: origin + (low + k) * step,
                end: origin + (low + k) * step + size,
                with_start: true,
                with_end: false,
            },
    )
}

/// The window before or after the time of a pivot event: the pivot's end of it is in it.
pub open spec fn anchored_at(env: Env, at: int, size: int, before: bool) -> Span {
    let far = !second(env, "yaral:window_edges"@);
    if before {
        Span { start: at - size, end: at, with_start: far, with_end: true }
    } else {
        Span { start: at, end: at + size, with_start: true, with_end: far }
    }
}

/// The calendar month, in GMT, that has a time: `by month` of Search.
pub open spec fn month_of(at: int) -> Span {
    let (year, month, _) = date(at / day());
    let start = day_number(year, month, 1) * day();
    let end = if month == 12 {
        day_number(year + 1, 1, 1) * day()
    } else {
        day_number(year, month + 1, 1) * day()
    };
    Span { start, end, with_start: true, with_end: false }
}

/// The window of `match`.
pub open spec fn window_of(query: Query) -> Option<Window> {
    if query.matched@.len() > 0 {
        query.matched@[0].window
    } else {
        None
    }
}

/// The times of some rows.
pub open spec fn times(rows: Seq<Source>) -> Seq<int>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let before = times(rows.drop_last());
        match rows.last().time {
            Some(at) => before.push(at),
            None => before,
        }
    }
}

/// The times of the rows of every variable.
pub open spec fn all_times(ctx: Ctx) -> Seq<int> {
    variables(ctx.query).map_values(|v: Text| times(rows_of(ctx, v))).flatten()
}

/// The windows of a window of `match` for these events, each once.
pub open spec fn spans_of(ctx: Ctx, window: Window) -> Seq<Span> {
    let env = ctx.base.env;
    match (window.kind, window.seconds) {
        (WindowKind::Tumbling, Some(s)) => {
            let size = nanos(s as int);
            once(all_times(ctx).map_values(|at: int| block(at, size, tumbling_origin(env, size))))
        },
        // A month is the one word with no length.
        (WindowKind::Tumbling, None) => once(all_times(ctx).map_values(|at: int| month_of(at))),
        (WindowKind::Hop, Some(s)) => {
            let size = nanos(s as int);
            once(
                all_times(ctx).map_values(
                    |at: int| hops(at, size, hop_step(env, size), hop_origin(env)),
                ).flatten(),
            )
        },
        (WindowKind::After(pivot), Some(s)) => once(
            times(rows_of(ctx, pivot@)).map_values(
                |at: int| anchored_at(env, at, nanos(s as int), false),
            ),
        ),
        (WindowKind::Before(pivot), Some(s)) => once(
            times(rows_of(ctx, pivot@)).map_values(
                |at: int| anchored_at(env, at, nanos(s as int), true),
            ),
        ),
        _ => Seq::empty(),
    }
}

/// The windows in which the events are joined: one without a bound where `match` has no window.
pub open spec fn spans(ctx: Ctx) -> Seq<Option<Span>> {
    match window_of(ctx.query) {
        Some(window) => spans_of(ctx, window).map_values(|s: Span| Some(s)),
        None => seq![None],
    }
}

/// The rows that a window keeps: those without a time are in every one.
pub open spec fn keeps(span: Option<Span>) -> spec_fn(Source) -> bool {
    |row: Source|
        match (span, row.time) {
            (Some(s), Some(at)) => within(s, at),
            _ => true,
        }
}

/// Whether a row has the pivot event that a window is anchored to: the event at the window's end
/// of it.
pub open spec fn is_anchor(ctx: Ctx, span: Option<Span>, m: Member) -> bool {
    match (window_of(ctx.query), span) {
        (Some(window), Some(s)) => match window.kind {
            WindowKind::After(pivot) => m.picks.contains_key(pivot@) && rows_of(
                ctx,
                pivot@,
            )[m.picks[pivot@].row as int].time == Some(s.start),
            WindowKind::Before(pivot) => m.picks.contains_key(pivot@) && rows_of(
                ctx,
                pivot@,
            )[m.picks[pivot@].row as int].time == Some(s.end),
            _ => false,
        },
        _ => false,
    }
}

/// Whether a group has what its window asks: one anchored to a pivot event is there for a pivot
/// event that is in the group. Its other rows are all those of the window, of other pivot events
/// too: no page says that one window leaves them out.
pub open spec fn has_pivot(ctx: Ctx, g: Group) -> bool {
    match window_of(ctx.query) {
        Some(window) => (window.kind is After || window.kind is Before) ==> exists|i: int|
            0 <= i < g.members.len() && is_anchor(ctx, g.key.span, #[trigger] g.members[i]),
        None => true,
    }
}

/// Whether `options` has `allow_zero_values = true`.
pub open spec fn allows_zero(query: Query) -> bool {
    exists|i: int|
        0 <= i < query.options@.len() && (#[trigger] query.options@[i]).name@
            == "allow_zero_values"@ && (query.options@[i].value matches Some(v) && v.1@ == "true"@)
}

/// Whether a placeholder is assigned what a function gives.
pub open spec fn from_function(query: Query, x: Text) -> bool {
    let parts = parts_of(query.events@);
    exists|i: int, j: int|
        0 <= i < parts.len() && 0 <= j < sides(parts[i]).len() && (#[trigger] sides(parts[i])[j]).0
            == x && sides(parts[i])[j].1.is is Call
}

/// Whether a `match` variable's zero values are filtered out.
pub open spec fn filters_zero(ctx: Ctx, x: Text) -> bool {
    !ctx.base.search && !allows_zero(ctx.query) && !from_function(ctx.query, x)
}

/// Whether no `match` variable that is filtered holds a zero value.
pub open spec fn passes_zero(ctx: Ctx, held: Held) -> bool {
    let by = match_by(ctx.query);
    forall|i: int|
        0 <= i < by.len() ==> match (#[trigger] by[i]).is {
            Kind::Variable(x) => filters_zero(ctx, x@) && held.values.contains_key(x@) ==> !is_zero(
                held.values[x@],
                if held.typed.contains_key(x@) {
                    held.typed[x@]
                } else {
                    Typing::Unknown
                },
            ),
            _ => true,
        }
}

/// A text in lower case where Search ignores case: "When you run a statistical query (using
/// `match:` and `outcome:`) with case-insensitive search enabled, string variables in the
/// `match:` section are automatically lowercased (`strings.to_lower()`)" (known issues). That is
/// where the search's own setting ignores case (open `search_case`), and then in all of Unicode,
/// as `functions::letter_case` has it.
pub open spec fn cased(base: Asked, v: Value) -> Value {
    if search_ignores(base) {
        match v {
            Value::Str(s) => Value::Str(fold(Case::Simple, s)),
            _ => v,
        }
    } else {
        v
    }
}

/// The value that some rows have for a thing that `match` groups by: none where its event, or
/// every event that assigns it, is not there.
pub open spec fn match_value(ctx: Ctx, m: Member, by: Part) -> Option<Value> {
    match by.is {
        Kind::Variable(x) => if m.held.values.contains_key(x@) {
            Some(cased(ctx.base, m.held.values[x@]))
        } else {
            None
        },
        Kind::Field(path) => if m.picks.contains_key(path.of@) {
            Some(cased(ctx.base, value(asked_of(ctx, m), by, 0)))
        } else {
            None
        },
        _ => Some(value(asked_of(ctx, m), by, 0)),
    }
}

/// The values of them all.
pub open spec fn match_values(ctx: Ctx, m: Member) -> Option<Seq<Value>> {
    let by = match_by(ctx.query);
    let found = Seq::new(by.len(), |i: int| match_value(ctx, m, by[i]));
    if forall|i: int| 0 <= i < found.len() ==> (#[trigger] found[i]) is Some {
        Some(found.map_values(|v: Option<Value>| v->Some_0))
    } else {
        None
    }
}

/// What the rows of one group share.
pub ghost struct GroupKey {
    /// The window.
    pub span: Option<Span>,
    /// The values of `match`.
    pub values: Seq<Key>,
    /// The events of a row that no `match` or aggregate groups.
    pub rows: Map<Text, nat>,
    /// Of a search of events, the placeholders: "A search that shows a variable or an outcome
    /// of a repeated field has a row for each of its values" (profile, "lists").
    pub held: Map<Text, Key>,
}

/// Rows that give one row together.
pub ghost struct Group {
    /// What they share.
    pub key: GroupKey,
    /// The values of `match`, as the first has them.
    pub values: Seq<Value>,
    /// The rows.
    pub members: Seq<Member>,
}

/// The events of some rows: a data table's row is none, as "an event that two rows of a data
/// table match" is one detection.
pub open spec fn events_picked(vars: Seq<Text>, m: Member) -> Map<Text, nat>
    decreases vars.len(),
{
    if vars.len() == 0 {
        Map::empty()
    } else {
        let before = events_picked(vars.drop_last(), m);
        let v = vars.last();
        if m.picks.contains_key(v) && !is_table(v) {
            before.insert(v, m.picks[v].row)
        } else {
            before
        }
    }
}

/// What a search of events keeps apart of the placeholders of a row.
pub open spec fn held_keys(query: Query, held: Held) -> Map<Text, Key> {
    Map::new(
        placeholders(query).to_set().filter(|x: Text| held.values.contains_key(x)),
        |x: Text| key(held.values[x]),
    )
}

/// The group that rows are in, and the values of `match` they have; none where they lack one.
/// A rule without `match` "gives a row for each event that meets the condition" (profile,
/// "empty input"): one for each set of events, whatever their copies. "Aggregate searches
/// specify the match keyword or use aggregate functions in the output" (select and unselect):
/// a search with an aggregate and no `match` has one group. A search of events has a row for
/// each set of events and each value of its placeholders.
pub open spec fn key_of(ctx: Ctx, span: Option<Span>, m: Member) -> Option<(GroupKey, Seq<Value>)> {
    if match_by(ctx.query).len() > 0 {
        match match_values(ctx, m) {
            Some(values) => Some(
                (
                    GroupKey {
                        span,
                        values: as_keys(values),
                        rows: Map::empty(),
                        held: Map::empty(),
                    },
                    values,
                ),
            ),
            None => None,
        }
    } else if ctx.base.search && is_aggregated(ctx.query) {
        Some(
            (
                GroupKey { span, values: Seq::empty(), rows: Map::empty(), held: Map::empty() },
                Seq::empty(),
            ),
        )
    } else {
        Some(
            (
                GroupKey {
                    span,
                    values: Seq::empty(),
                    rows: events_picked(variables(ctx.query), m),
                    held: if ctx.base.search {
                        held_keys(ctx.query, m.held)
                    } else {
                        Map::empty()
                    },
                },
                Seq::empty(),
            ),
        )
    }
}

/// With rows added to the group of a key.
pub open spec fn with_member(
    groups: Seq<Group>,
    key: GroupKey,
    values: Seq<Value>,
    m: Member,
) -> Seq<Group>
    decreases groups.len(),
{
    if groups.len() == 0 {
        seq![Group { key, values, members: seq![m] }]
    } else if groups.last().key == key {
        groups.drop_last().push(Group { members: groups.last().members.push(m), ..groups.last() })
    } else {
        with_member(groups.drop_last(), key, values, m).push(groups.last())
    }
}

/// The groups of the rows of one window.
pub open spec fn grouped(ctx: Ctx, span: Option<Span>, members: Seq<Member>) -> Seq<Group>
    decreases members.len(),
{
    if members.len() == 0 {
        Seq::empty()
    } else {
        let before = grouped(ctx, span, members.drop_last());
        let m = members.last();
        match key_of(ctx, span, m) {
            Some((key, values)) => with_member(before, key, values, m),
            None => before,
        }
    }
}

/// The groups of one window.
pub open spec fn groups_in(ctx: Ctx, span: Option<Span>) -> Seq<Group> {
    grouped(ctx, span, joined(ctx, keeps(span))).filter(|g: Group| has_pivot(ctx, g))
}

/// The groups that the events make. A search that aggregates without `match` has a group also
/// where no event meets it, or has none (`empty_search`).
pub open spec fn groups_of(ctx: Ctx) -> Seq<Group> {
    let found = spans(ctx).map_values(|s: Option<Span>| groups_in(ctx, s)).flatten();
    if found.len() == 0 && ctx.base.search && is_aggregated(ctx.query) && match_by(ctx.query).len()
        == 0 && !second(ctx.base.env, "yaral:empty_search"@) {
        seq![
            Group {
                key: GroupKey {
                    span: None,
                    values: Seq::empty(),
                    rows: Map::empty(),
                    held: Map::empty(),
                },
                values: Seq::empty(),
                members: Seq::empty(),
            },
        ]
    } else {
        found
    }
}

/// Whether this is a block with no event for a value of `match` that another block has: "Tumbling
/// windows evaluate fixed time blocks even if zero events occur" (windowing logic). Which blocks
/// the engine looks at, no page says.
pub open spec fn is_empty_block(ctx: Ctx, g: Group) -> bool {
    match window_of(ctx.query) {
        Some(window) => match (window.kind, window.seconds) {
            (WindowKind::Tumbling, Some(s)) => {
                let size = nanos(s as int);
                let origin = tumbling_origin(ctx.base.env, size);
                let groups = groups_of(ctx);
                &&& g.members.len() == 0
                &&& g.key.rows == Map::<Text, nat>::empty()
                &&& g.key.span matches Some(span) && span == block(span.start, size, origin)
                &&& exists|i: int|
                    0 <= i < groups.len() && (#[trigger] groups[i]).key.values == g.key.values
                        && groups[i].values == g.values
                &&& forall|i: int| 0 <= i < groups.len() ==> (#[trigger] groups[i]).key != g.key
            },
            _ => false,
        },
        None => false,
    }
}

} // verus!
