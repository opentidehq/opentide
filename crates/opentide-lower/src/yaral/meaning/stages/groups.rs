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
//! A tumbling window gives one group of all the events of its block for each value of `match`.
//! The page's "First arrival wins: The first events ingested that satisfy the rule conditions
//! for that set of match variables within a specific window triggers the detection" is about
//! when a detection is raised as events arrive, and the same page says that such rules "only
//! trigger at the end of the fixed time block": here a rule is run once over the events of its
//! run, and its outcomes are over every event of the block.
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
use opentide_semantics::value::{Key, Text, Value, key, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Line, Part, Query, Window, WindowKind};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::data::{Source, is_zero, time_in};
#[cfg(verus_keep_ghost)]
use super::events::{Ctx, Held, Member, asked_of, joined, rows_of, source_of};
#[cfg(verus_keep_ghost)]
use super::outcomes::{assign_all, assignment, is_aggregated};
#[cfg(verus_keep_ghost)]
use super::reads::{is_table, match_by, once, parts_of, placeholders, sides, variables};
#[cfg(verus_keep_ghost)]
use crate::told::filled::row_value;
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::asked::{Asked, Defined, From, Typing, defined};
#[cfg(verus_keep_ghost)]
use crate::yaral::meaning::fields::looked;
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

/// The block that has a time: each has its start and not its end, as "`[00:00:00-00:59:59]`,
/// `[01:00:00-01:59:59]`" (windowing logic) draws them.
pub open spec fn block(at: int, size: int, origin: int) -> Span {
    let start = origin + (at - origin) / size * size;
    Span { start, end: start + size, with_start: true, with_end: false }
}

/// The blocks that some time from `from` to `to`, both in it, meets.
pub open spec fn blocks(from: int, to: int, size: int, origin: int) -> Seq<Span> {
    let first = block(from, size, origin).start;
    let last = block(to, size, origin).start;
    Seq::new(
        if to < from || last < first {
            0
        } else {
            ((last - first) / size + 1) as nat
        },
        |k: int|
            Span {
                start: first + k * size,
                end: first + k * size + size,
                with_start: true,
                with_end: false,
            },
    )
}

/// What the environment calls the step of the hop windows of some seconds (open `hop_step`): "the
/// system defines the overlap interval" (windowing logic), and its one example has 3 minutes for
/// windows of 30. Windows of another size may have another step, so each size has its own answer, and
/// two stages with one size share it.
pub open spec fn step_name(seconds: int) -> Text {
    "yaral:hop_step:"@ + opentide_semantics::text::int_text(seconds)
}

/// How far apart hop windows of some seconds start: what the environment says, above nothing and
/// not above the size, else the size.
pub open spec fn hop_step(env: Env, seconds: int) -> int {
    let size = nanos(seconds);
    match (env.opened)(step_name(seconds)).value {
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

/// Which ends of a hop window are in it: "Which of a window's ends is included ... is open"
/// (profile, "time"), and the windowing page writes hops as "`[1:00, 1:30]`, `[1:03, 1:33]`"
/// without saying (open `hop_edges`: the start and not the end, both, the end and not the
/// start, or neither).
pub open spec fn hop_edges(env: Env) -> (bool, bool) {
    let nth = (env.opened)("yaral:hop_edges"@).nth;
    if nth == 1 {
        (true, true)
    } else if nth == 2 {
        (false, true)
    } else if nth == 3 {
        (false, false)
    } else {
        (true, false)
    }
}

/// The hop windows of the grid that may meet some time from `from` to `to`: every one that
/// starts at or before `to` and ends at or after `from`, and perhaps one more of the grid
/// before them, which meets nothing.
pub open spec fn hops(env: Env, from: int, to: int, size: int, step: int, origin: int) -> Seq<
    Span,
> {
    let low = (from - size - origin) / step;
    let high = (to - origin) / step;
    let (with_start, with_end) = hop_edges(env);
    Seq::new(
        if to < from || high < low {
            0
        } else {
            (high - low + 1) as nat
        },
        |k: int|
            Span {
                start: origin + (low + k) * step,
                end: origin + (low + k) * step + size,
                with_start,
                with_end,
            },
    )
}

/// The window before or after the time of a pivot event: "`$proc` is the pivot; the 1-minute
/// window starts at the `$proc` timestamp" (windowing logic), so the pivot's end of it is in it.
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

/// The months that some time from `from` to `to` meets, at most `fuel` of them.
pub open spec fn months(from: int, to: int, fuel: nat) -> Seq<Span>
    decreases fuel,
{
    if fuel == 0 || to < from {
        Seq::empty()
    } else {
        let m = month_of(from);
        if from < m.end && m.end <= to {
            seq![m] + months(m.end, to, (fuel - 1) as nat)
        } else {
            seq![m]
        }
    }
}

/// The window of `match`.
pub open spec fn window_of(query: Query) -> Option<Window> {
    if query.matched@.len() > 0 {
        query.matched@[0].window
    } else {
        None
    }
}

/// Whether a window of `match` is a hop window.
pub open spec fn is_hop(window: Option<Window>) -> bool {
    window matches Some(w) && w.kind is Hop
}

/// The instant that a value of a time field says: a time, the text of one, or a message of
/// `seconds` and `nanos`.
pub open spec fn instant_of(v: Value) -> Option<int> {
    match v {
        Value::Map(entries) => match (value_at(entries, "seconds"@), value_at(entries, "nanos"@)) {
            (Value::Int(s), Value::Int(n)) => Some(nanos(s) + n),
            (Value::Int(s), _) => Some(nanos(s)),
            _ => None,
        },
        _ => time_in(v),
    }
}

/// When a row is, as the first and last instant of it, both in it; none where it has no time,
/// and is then in every window.
///
/// - A UDM event is at its time.
/// - A detection is over its time window: "Composite rules match detections and events against a
///   time interval rather than a single point in time. They match a composite hop window if the
///   input detection time window overlaps with that hop window"; "`detection.time_window.
///   start_time.seconds` to access the detection's start timestamp" (composite detection rules).
///   Whether the ends of the detection's window are in it no page says (open
///   `detection_edges`: they are, or they are not). A detection without a time window is at its
///   time.
/// - The page says that of hop windows, and says of a tumbling one that "Each event's timestamp
///   falls into exactly one window" (windowing). Whether a detection is over its time window in
///   the other windows too, or is at its time there, no page says (open `detection_windows`).
/// - The entity graph, a data table and a stage have no time here. The graph's rows are held to
///   the times of the events they join ([`super::events::times_fit`]); a search that windows them
///   is the vendor's ([`super::after::is_vendors`]).
pub open spec fn during(ctx: Ctx, var: Text, row: Source) -> Option<(int, int)> {
    let point = match row.time {
        Some(at) => Some((at, at)),
        None => None,
    };
    match source_of(ctx, var) {
        From::Events => point,
        From::Detections => if !is_hop(window_of(ctx.query)) && second(
            ctx.base.env,
            "yaral:detection_windows"@,
        ) {
            point
        } else {
            let record = Value::Map(row.record);
            match (
                instant_of(looked(record, "time_window.start_time"@)),
                instant_of(looked(record, "time_window.end_time"@)),
            ) {
                (Some(from), Some(to)) => if second(ctx.base.env, "yaral:detection_edges"@) {
                    Some((from + 1, to - 1))
                } else {
                    Some((from, to))
                },
                _ => point,
            }
        },
        _ => None,
    }
}

/// Whether a window and the instants from `from` to `to` have one in common.
pub open spec fn meets(of: Span, from: int, to: int) -> bool {
    let low = if of.with_start {
        of.start
    } else {
        of.start + 1
    };
    let high = if of.with_end {
        of.end
    } else {
        of.end - 1
    };
    from <= to && low <= high && from <= high && low <= to
}

/// When the rows of a variable are.
pub open spec fn intervals(ctx: Ctx, var: Text, rows: Seq<Source>) -> Seq<(int, int)>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Seq::empty()
    } else {
        let before = intervals(ctx, var, rows.drop_last());
        match during(ctx, var, rows.last()) {
            Some(at) => before.push(at),
            None => before,
        }
    }
}

/// When the rows of every variable are.
pub open spec fn all_intervals(ctx: Ctx) -> Seq<(int, int)> {
    variables(ctx.query).map_values(|v: Text| intervals(ctx, v, rows_of(ctx, v))).flatten()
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

/// The windows of a window of `match` that the rows meet, each once.
pub open spec fn spans_of(ctx: Ctx, window: Window) -> Seq<Span> {
    let env = ctx.base.env;
    let all = all_intervals(ctx);
    match (window.kind, window.seconds) {
        (WindowKind::Tumbling, Some(s)) => {
            let size = nanos(s as int);
            once(
                all.map_values(
                    |at: (int, int)| blocks(at.0, at.1, size, tumbling_origin(env, size)),
                ).flatten(),
            )
        },
        // A month is the one word with no length.
        (WindowKind::Tumbling, None) => once(
            all.map_values(
                |at: (int, int)| months(at.0, at.1, ((at.1 - at.0) / day() + 2) as nat),
            ).flatten(),
        ),
        (WindowKind::Hop, Some(s)) => {
            let size = nanos(s as int);
            once(
                all.map_values(
                    |at: (int, int)|
                        hops(env, at.0, at.1, size, hop_step(env, s as int), hop_origin(env)),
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

/// Whether a row is of a detection that a window is anchored to. Its window starts or ends at the
/// time of the detection, which may be after all of the detection's own time window.
pub open spec fn is_own_pivot(ctx: Ctx, span: Span, var: Text, row: Source) -> bool {
    source_of(ctx, var) is Detections && match window_of(ctx.query) {
        Some(window) => match window.kind {
            WindowKind::After(pivot) => var == pivot@ && row.time == Some(span.start),
            WindowKind::Before(pivot) => var == pivot@ && row.time == Some(span.end),
            _ => false,
        },
        None => false,
    }
}

/// The rows of a variable that a window keeps: those that meet it, those without a time, and the
/// detection that it is anchored to.
pub open spec fn keeps(ctx: Ctx, span: Option<Span>) -> spec_fn(Text, Source) -> bool {
    |var: Text, row: Source|
        match (span, during(ctx, var, row)) {
            (Some(s), Some(at)) => meets(s, at.0, at.1) || is_own_pivot(ctx, s, var, row),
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

/// Whether `options` has `allow_zero_values = true`: "The valid values for `allow_zero_values`
/// option are true and false (default)" (options syntax), and "Keywords are not case-sensitive"
/// (expressions), so `TRUE` is that value too. A text in quotes is none of the two.
pub open spec fn allows_zero(query: Query) -> bool {
    exists|i: int|
        0 <= i < query.options@.len() && (#[trigger] query.options@[i]).name@
            == "allow_zero_values"@ && (query.options@[i].value matches Some(v) && fold(
            Case::Ascii,
            v.1@,
        ) == "true"@)
}

/// Whether a part assigns a placeholder what a function gives: it is an `=` of the two, or an
/// `and` of parts of which one is. Such an `=` below an `or` or a `not` need not hold, so it
/// gives the placeholder no value: it compares with the one that it has.
pub open spec fn gives_call(part: Part, x: Text) -> bool
    decreases part,
{
    match part.is {
        Kind::And(of) => exists|i: int| 0 <= i < of@.len() && gives_call(#[trigger] of@[i], x),
        _ => exists|j: int|
            0 <= j < sides(part).len() && (#[trigger] sides(part)[j]).0 == x && sides(
                part,
            )[j].1.is is Call,
    }
}

/// Whether a placeholder is assigned what a function gives.
pub open spec fn from_function(query: Query, x: Text) -> bool {
    let parts = parts_of(query.events@);
    exists|i: int| 0 <= i < parts.len() && gives_call(#[trigger] parts[i], x)
}

/// Whether a `match` variable's zero values are filtered out: "Google SecOps implicitly filters
/// out zero values for all placeholders that are used in the `match` section", "if a placeholder
/// is assigned to a function, queries don't", and "The `allow_zero_values` option is only
/// available in Rules" (match syntax). Whether a search filters them no page says (open
/// `search_zero_values`: it does not, or it does).
pub open spec fn filters_zero(ctx: Ctx, x: Text) -> bool {
    &&& !ctx.base.search || second(ctx.base.env, "yaral:search_zero_values"@)
    &&& ctx.base.search || !allows_zero(ctx.query)
    &&& !from_function(ctx.query, x)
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
/// where the search's own setting ignores case (open `search_case`), and the text is what the
/// profile's row of `strings.to_lower` makes of it.
pub open spec fn cased(base: Asked, v: Value) -> Value {
    if search_ignores(base) && v is Str {
        match defined("strings.to_lower"@) {
            Some(Defined::Value(row)) => row_value(base.env, base.own, base.now, row, seq![v]),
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
    /// Of a search of events, its placeholders and outcome variables: "A search that shows a
    /// variable of a repeated field has a row for each of its values" (profile, "lists").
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

/// The rows of some variables that a row of a rule without `match` is of. Whether two rows of a
/// data table that one event meets give one detection or two, no page says (open `table_rows`:
/// one, or one for each row of the table).
pub open spec fn events_picked(env: Env, vars: Seq<Text>, m: Member) -> Map<Text, nat>
    decreases vars.len(),
{
    if vars.len() == 0 {
        Map::empty()
    } else {
        let before = events_picked(env, vars.drop_last(), m);
        let v = vars.last();
        if m.picks.contains_key(v) && (!is_table(v) || second(env, "yaral:table_rows"@)) {
            before.insert(v, m.picks[v].row)
        } else {
            before
        }
    }
}

/// The names that a line of `outcome` assigns, in their order.
pub open spec fn outcome_names(lines: Seq<Line>) -> Seq<Text>
    decreases lines.len(),
{
    if lines.len() == 0 {
        Seq::empty()
    } else {
        let before = outcome_names(lines.drop_last());
        match assignment(lines.last()) {
            Some((x, _)) => before.push(x),
            None => before,
        }
    }
}

/// What a search of events keeps apart of a row: the value of each placeholder and of each
/// outcome variable there, the outcomes read on the row's copy. Without `match`, "Repeated event
/// fields when the query doesn't use a `match` section" and "Repeated event placeholders when
/// the query doesn't use a `match` section" "must be aggregated" (outcome syntax), so an outcome
/// that the vendor takes here is the same on every copy and keying by it splits nothing: the
/// outcomes make this wider than the vendor only on queries that the vendor does not take.
pub open spec fn held_keys(ctx: Ctx, m: Member) -> Map<Text, Key> {
    let held = assign_all(asked_of(ctx, m), ctx.query.outcome@);
    let names = placeholders(ctx.query) + outcome_names(ctx.query.outcome@);
    Map::new(names.to_set().filter(|x: Text| held.contains_key(x)), |x: Text| key(held[x]))
}

/// The group that rows are in, and the values of `match` they have; none where they lack one.
/// A rule without `match` "gives a row for each event that meets the condition" (profile,
/// "empty input"): one for each set of events, whatever their copies. "Aggregate searches
/// specify the match keyword or use aggregate functions in the output" (select and unselect):
/// a search with an aggregate and no `match` has one group. A search of events has a row for
/// each set of events and each value of its placeholders (and of its outcomes, see
/// [`held_keys`]).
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
                    rows: events_picked(ctx.base.env, variables(ctx.query), m),
                    held: if ctx.base.search {
                        held_keys(ctx, m)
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
    grouped(ctx, span, joined(ctx, keeps(ctx, span))).filter(|g: Group| has_pivot(ctx, g))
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
