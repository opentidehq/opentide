//! What the commands that go row by row, or keep the rows and change their order or
//! columns, give: `search`, `where`, `eval`, `table`, `fields`, `rename`, `fillnull`,
//! `head`, `tail`, `reverse`, `sort`, `dedup`, `convert`, `strcat`, `regex`, `rex`,
//! `erex`, `makemv`, `nomv`, `mvexpand`, `spath`, and those that only change how
//! results are shown ([`shown_only`](super::shown_only)).
//!
//! Each command is a relation between the table before it and the table after it
//! ([`super::command`]). A form of a command that this file does not say is a box:
//! [`boxed`](super::boxed), and [`stops`] holds of it. "Splunk:" quotes what Splunk
//! Enterprise 10.6.1 answered (#5244, T5a of the SPL plan; the cases are in
//! [`checks::rows`](super::checks::rows)).
//!
//! # Rows
//!
//! A row is a module's row: the fields of the search under their columns
//! ([`column_of`]), with `$time` and `$arrived` where `_time` and `_indextime` are still
//! the event's own ([`place_of`]). Two rows are the same to a search ([`same_row`])
//! where they have the same fields with the same values, one value being the same as a
//! list of it alone, and the same `$time` and `$arrived` where those are read: a column
//! without a value is one the row lacks, and the module's columns that no search reads
//! (`$id`, `$source`) are no part of it. A field that holds a list of no value is
//! there: Splunk: after `makemv` of `""`, `mvexpand` drops the row, where it keeps one
//! that lacks the field.
//!
//! # Options
//!
//! A command that the profile gives options (`options.toml`) is a box where it has
//! one that is not read here, one with a connective in it, or one twice. `eval`,
//! `where`, `regex`, `search`, `table`, `fields` and `rename` are read whole, so their
//! `name=value` parts are not taken for options; `tail`, `reverse`, `nomv` and
//! `strcat` have none, so one makes them a box.
//!
//! # What this leaves out
//!
//! - Where the order of `sort` of three values goes round (`+5`, `,`, `-3`; `10`, `10 a`, `10.0`;
//!   two addresses and a text such as `10.15:80`), any order is allowed. It reads no fraction or
//!   power of a hexadecimal number (`0x1p3` is 8 to Splunk), `1e400` as 1e40, and `inf`, which is
//!   infinite to Splunk, as a text.
//! - `sort` compares two numbers as doubles, so it ties 9007199254740992 and 9007199254740993. Here
//!   whole numbers of any size are compared as they are, which is right below 2^53.
//! - Splunk keeps the digits of a number that is written (`eval x=2.50` is `2.50`),
//!   and a module has a double (2.5): `regex`, `rex` and `strcat` read its text.
//! - `convert num` reads `0x1A` as 0 where Splunk keeps it, and `ctime` gives nothing
//!   of `-4`, where Splunk gives a date before 1970.
//! - `nomv` of a list that `eval` did not make, `fillnull` of `_time`, `rex` and `sed`
//!   of `_time` while it is the event's own, and `strcat` of a field of several values
//!   are boxes, or say nothing of that field.
//! - `erex` and `spath` are boxes (`commands.toml`), and so is every function of
//!   `convert` but `ctime` and `num`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::super::table::{Clock, Column, Kind};
#[cfg(verus_keep_ghost)]
use super::super::calls::texts::{read_anew, rewritten, taken};
#[cfg(verus_keep_ghost)]
use super::super::calls::times::{dated, instant};
#[cfg(verus_keep_ghost)]
use super::super::terms::{later_search_holds, name_of, search_holds, text_of, window_fails};
#[cfg(verus_keep_ghost)]
use super::super::values::typing::{Checked, checked, known, refused};
#[cfg(verus_keep_ghost)]
use super::super::values::{Made, Ty, as_number, truth, value};
#[cfg(verus_keep_ghost)]
use super::super::{Layout, On, column_of, field, is_arrival, known_of, open_name, place_of};
#[cfg(verus_keep_ghost)]
use super::joined::flat;
#[cfg(verus_keep_ghost)]
use super::{Flow, Searched, boxed, of_events, on_row, shown_only};
#[cfg(verus_keep_ghost)]
use opentide_core::duration::decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::fits_name;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks, Match, digits_value, find, joined, leading, no_match_of, read_number, regex_matches,
    split, unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, Text, Value, column, key, keys, listed, one, own, texts, then, turned, with,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Fraction, Kind as Cast};
use vstd::prelude::*;

verus! {

// ---- Rows
/// What a row holds under a column of the module's: one value where a list holds one.
pub open spec fn at(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// A row with one column written: a column with no value is one the row lacks.
pub open spec fn put(row: Record, name: Text, v: Value) -> Record {
    if v is Missing {
        row.filter(|c: (Text, Value)| c.0 != name)
    } else {
        with(row, name, v)
    }
}

/// A row without a column.
pub open spec fn without(row: Record, name: Text) -> Record {
    row.filter(|c: (Text, Value)| c.0 != name)
}

/// What a search sees of a row's fields: each that has a value, one value being the
/// same as a list of it alone.
pub open spec fn shown(row: Record) -> Record {
    visible(row).map_values(|c: (Text, Value)| (c.0, one(c.1)))
}

/// Whether two rows are the same to a search, where its columns are `cols`: the same
/// fields, and the same `$time` and `$arrived` where those are still `_time` and
/// `_indextime`.
pub open spec fn same_row(cols: Layout, a: Record, b: Record) -> bool {
    &&& shown(a) == shown(b)
    &&& cols.clock is Own ==> at(a, "$time"@) == at(b, "$time"@)
    &&& is_arrival(cols, "_indextime"@) ==> at(a, "$arrived"@) == at(b, "$arrived"@)
}

/// Whether two lists of rows are the same, row by row.
pub open spec fn same_rows(cols: Layout, a: Seq<Record>, b: Seq<Record>) -> bool {
    a.len() == b.len() && forall|i: int| 0 <= i < a.len() ==> same_row(cols, #[trigger] a[i], b[i])
}

/// Whether `rows` are rows of `from` at these places, each place once.
pub open spec fn picks(
    cols: Layout,
    from: Seq<Record>,
    rows: Seq<Record>,
    places: Seq<int>,
) -> bool {
    &&& places.len() == rows.len()
    &&& places.no_duplicates()
    &&& forall|i: int| 0 <= i < places.len() ==> 0 <= #[trigger] places[i] < from.len()
    &&& forall|i: int| 0 <= i < places.len() ==> same_row(cols, #[trigger] rows[i], from[places[i]])
}

/// Whether `rows` are all the rows of `from`, in some order.
pub open spec fn rearranged(cols: Layout, from: Seq<Record>, rows: Seq<Record>) -> bool {
    rows.len() == from.len() && exists|places: Seq<int>| #[trigger] picks(cols, from, rows, places)
}

/// Whether each row of `after` is the row of `before` at its place as `f` makes it.
pub open spec fn each_row(before: Flow, after: Flow, f: spec_fn(Record) -> Record) -> bool {
    same_rows(after.cols, after.rows, before.rows.map_values(f))
}

/// Whether `after` has the rows of `before` that `keep` keeps, in their order, and the
/// same columns.
pub open spec fn kept(before: Flow, after: Flow, keep: spec_fn(Record) -> bool) -> bool {
    after.cols == before.cols && same_rows(after.cols, after.rows, before.rows.filter(keep))
}

/// What a row is asked of in a table whose columns are `cols`.
pub open spec fn on_of(s: Searched, cols: Layout, row: Record) -> On {
    on_row(s, cols, row)
}

/// What a field of a row holds.
pub open spec fn field_of(s: Searched, cols: Layout, row: Record, name: Text) -> Value {
    field(on_row(s, cols, row), name)
}

// ---- What is written
/// The number some digits write, where the text is only digits.
pub open spec fn whole(t: Text) -> Option<nat> {
    if t.len() > 0 && leading(t) == t.len() {
        Some(digits_value(t))
    } else {
        None
    }
}

/// A yes or a no as an option writes it: `t`, `true` and `1`, or `f`, `false` and `0`.
pub open spec fn flag(t: Text) -> Option<bool> {
    if t == "t"@ || t == "true"@ || t == "1"@ {
        Some(true)
    } else if t == "f"@ || t == "false"@ || t == "0"@ {
        Some(false)
    } else {
        None
    }
}

/// Whether a text holds a `*`.
pub open spec fn starred(t: Text) -> bool {
    t.contains('*')
}

/// Whether a name is one of some names, where a `*` is any run of characters.
pub open spec fn listed_name(names: Seq<Text>, name: Text) -> bool {
    exists|i: int| 0 <= i < names.len() && fits_name(#[trigger] names[i], name)
}

/// The texts of some names of the plain tree.
pub open spec fn texts_of(names: Seq<String>) -> Seq<Text> {
    names.map_values(|n: String| n@)
}

/// A text as a pattern of `rex` and `regex` is written: `\\` and `\"` are one
/// character, and every other backslash stays (cases "two backslashes without quotes
/// are one", "three backslashes without quotes are a backslash", "sed with three
/// backslashes").
pub open spec fn unslashed(t: Text) -> Text
    decreases t.len(),
{
    if t.len() >= 2 && t[0] == '\\' && (t[1] == '\\' || t[1] == '"') {
        seq![t[1]] + unslashed(t.skip(2))
    } else if t.len() == 0 {
        t
    } else {
        seq![t[0]] + unslashed(t.skip(1))
    }
}

/// A text without the double quotes around it, where it has them.
pub open spec fn unquoted(t: Text) -> Text {
    if t.len() >= 2 && t[0] == '"' && t[t.len() - 1] == '"' {
        t.subrange(1, t.len() - 1)
    } else {
        t
    }
}

// ---- Options
/// Whether each option of a stage is one of these names, once, without a connective.
pub(in crate::spl) open spec fn options_in(of: plain::Stage, names: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < of.options@.len() ==> {
            let o = #[trigger] of.options@[i];
            &&& !o.joins
            &&& names.contains(o.name@)
            &&& forall|j: int|
                0 <= j < of.options@.len() && j != i ==> (#[trigger] of.options@[j]).name@
                    != o.name@
        }
}

/// The value of a stage's option, where it has it.
pub(in crate::spl) open spec fn option(of: plain::Stage, name: Text) -> Option<Text> {
    if exists|i: int| 0 <= i < of.options@.len() && (#[trigger] of.options@[i]).name@ == name {
        let i = choose|i: int|
            0 <= i < of.options@.len() && (#[trigger] of.options@[i]).name@ == name;
        Some(of.options@[i].value@)
    } else {
        None
    }
}

/// Whether a stage's option is written, and says yes.
pub(in crate::spl) open spec fn option_says(of: plain::Stage, name: Text) -> bool {
    option(of, name) matches Some(v) && flag(v) == Some(true)
}

/// Whether a stage's option is not written, or is written as a yes or a no.
pub(in crate::spl) open spec fn option_flag(of: plain::Stage, name: Text) -> bool {
    option(of, name) matches Some(v) ==> flag(v) is Some
}

// ---- search
/// Whether Splunk fails the search for the window that a command sets, at the start of the
/// search ([`window_fails`]): it is asked once, not of a row, and no row changes it.
/// `last` is for `tstats`.
pub(in crate::spl) open spec fn window_refused(s: Searched, of: plain::Search, last: bool) -> bool {
    window_fails(on_row(s, of_events(), Seq::empty()), of, last)
}

/// Whether `search` keeps a row: at the start, an event of its source (`events`, the
/// profile's) in its window, or the run's where it sets none, that its terms hold of;
/// further down, a row that its terms hold of.
pub(in crate::spl) open spec fn finds(
    s: Searched,
    cols: Layout,
    of: plain::Search,
    first: bool,
    row: Record,
) -> bool {
    let on = on_row(s, cols, row);
    if first {
        at(row, "$source"@) == Value::Str("events"@) && search_holds(on, s.run, of)
    } else {
        later_search_holds(on, of)
    }
}

/// The time of an event's row.
pub open spec fn instant_of(row: Record) -> int {
    match at(row, "$time"@) {
        Value::Time(n) => n,
        _ => 0,
    }
}

/// Whether rows run newest first: "Events run newest first … ties are the engine's"
/// (profile, "order").
pub open spec fn newest_first(rows: Seq<Record>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < rows.len() ==> instant_of(#[trigger] rows[i]) >= instant_of(#[trigger] rows[j])
}

/// Whether `rows` are the events that `search` finds at the start, each once.
pub(in crate::spl) open spec fn events_found(
    s: Searched,
    cols: Layout,
    of: plain::Search,
    rows: Seq<Record>,
    places: Seq<int>,
) -> bool {
    &&& picks(cols, s.events, rows, places)
    &&& forall|k: int|
        0 <= k < s.events.len() ==> (places.contains(k) <==> finds(
            s,
            cols,
            of,
            true,
            #[trigger] s.events[k],
        ))
}

/// `search`: at the start, the events it finds, newest first; further down, the rows
/// it keeps, in their order. The columns are as they were. Which stages see that order,
/// [`step`](super::step) says.
pub(in crate::spl) open spec fn search_command(
    s: Searched,
    of: plain::Stage,
    search: Option<plain::Search>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match search {
        None => boxed(before, after),
        Some(search) => if first {
            &&& after.cols == before.cols
            &&& newest_first(after.rows)
            &&& exists|places: Seq<int>| #[trigger]
                events_found(s, before.cols, search, after.rows, places)
        } else {
            kept(before, after, |row: Record| finds(s, before.cols, search, false, row))
        },
    }
}

// ---- where
/// What Splunk's type check refuses of `where`: what it refuses of any expression, and
/// one that is not a condition (`values::typing::refused`: "`where` takes nothing
/// else").
pub(in crate::spl) open spec fn where_refused(cols: Layout, of: plain::Expr) -> bool {
    refused(cols, of) || !(checked(of).0 is Bool || checked(of).0 is Any)
}

/// `where`: the rows for which its condition is true, in their order; "a comparison
/// with nothing is false, and `NOT` of it true" (`commands.toml`), which
/// [`truth`] says.
pub(in crate::spl) open spec fn where_command(
    s: Searched,
    of: plain::Stage,
    condition: Option<plain::Expr>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match condition {
        Some(c) if !where_refused(before.cols, c) => kept(
            before,
            after,
            |row: Record| truth(on_row(s, before.cols, row), c),
        ),
        _ => boxed(before, after),
    }
}

// ---- eval
/// Whether an assignment of `eval` is `name=value`.
pub(in crate::spl) open spec fn is_assignment(a: plain::Assigned) -> bool {
    !a.minus && a.name@.len() > 0 && a.value is Some
}

/// What Splunk's type check refuses of an assignment: what it refuses of any
/// expression, and a condition: "Fields cannot be assigned a boolean result"
/// (`values::typing::refused`).
pub(in crate::spl) open spec fn eval_refused(cols: Layout, of: plain::Expr) -> bool {
    refused(cols, of) || checked(of).0 is Bool
}

/// What is known of the columns after one assignment: the column it sets is of what
/// [`known`] says of the value. `_time` is that column from then on, and `_indextime`
/// is no longer the event's own.
pub(in crate::spl) open spec fn assigned_layout(
    cols: Layout,
    name: Text,
    of: plain::Expr,
) -> Layout {
    Layout {
        known: cols.known.insert(name, known(cols, of)),
        clock: if name == "_time"@ {
            Clock::Column
        } else {
            cols.clock
        },
        arrival: cols.arrival && name != "_indextime"@,
        ..cols
    }
}

/// What is known of the columns after the first `n` assignments.
pub(in crate::spl) open spec fn eval_layout(
    cols: Layout,
    parts: Seq<plain::Assigned>,
    n: nat,
) -> Layout
    decreases n,
{
    if n == 0 || n > parts.len() {
        cols
    } else {
        let before = eval_layout(cols, parts, (n - 1) as nat);
        let a = parts[n - 1];
        assigned_layout(before, a.name@, a.value->0)
    }
}

/// A row after the first `n` assignments: "each reading the one before", and "an
/// assignment of nothing takes the field away" (`commands.toml`).
pub(in crate::spl) open spec fn eval_row(
    s: Searched,
    cols: Layout,
    parts: Seq<plain::Assigned>,
    n: nat,
    row: Record,
) -> Record
    decreases n,
{
    if n == 0 || n > parts.len() {
        row
    } else {
        let row = eval_row(s, cols, parts, (n - 1) as nat, row);
        let layout = eval_layout(cols, parts, (n - 1) as nat);
        let a = parts[n - 1];
        put(row, column_of(a.name@), value(on_row(s, layout, row), a.value->0))
    }
}

/// Whether every part of an `eval` is an assignment that Splunk's check takes, each
/// with what is known after those before it.
pub(in crate::spl) open spec fn eval_said(cols: Layout, parts: Seq<plain::Assigned>) -> bool {
    &&& parts.len() > 0
    &&& forall|i: int| 0 <= i < parts.len() ==> is_assignment(#[trigger] parts[i])
    &&& forall|i: int|
        0 <= i < parts.len() ==> !eval_refused(
            eval_layout(cols, parts, i as nat),
            (#[trigger] parts[i]).value->0,
        )
}

/// `eval`: each assignment in order, row by row.
pub(in crate::spl) open spec fn eval_command(
    s: Searched,
    of: plain::Stage,
    assigned: Option<Vec<plain::Assigned>>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match assigned {
        Some(parts) if eval_said(before.cols, parts@) => {
            let n = parts@.len();
            &&& after.cols == eval_layout(before.cols, parts@, n)
            &&& each_row(before, after, |row: Record| eval_row(s, before.cols, parts@, n, row))
        },
        _ => boxed(before, after),
    }
}

// ---- table and fields
/// Whether a column of the module's stays where the names a stage keeps are `keep`.
/// The module's own columns stay: a search reads `$time` and `$arrived` only where the
/// layout says.
pub open spec fn column_stays(keep: spec_fn(Text) -> bool, c: (Text, Value)) -> bool {
    own(c.0) || keep(name_of(c.0))
}

/// A row with the columns whose names `keep` keeps.
pub open spec fn kept_columns(row: Record, keep: spec_fn(Text) -> bool) -> Record {
    row.filter(|c: (Text, Value)| column_stays(keep, c))
}

/// What is known of the columns whose names `keep` keeps.
pub open spec fn known_kept(known: Map<Text, Column>, keep: spec_fn(Text) -> bool) -> Map<
    Text,
    Column,
> {
    known.restrict(known.dom().filter(|name: Text| keep(name)))
}

/// What is known of the listed names, each as it was: the columns of a `table` that
/// lists no pattern. `_time` stays the event's own where it was.
pub open spec fn known_listed(cols: Layout, names: Seq<Text>) -> Map<Text, Column> {
    Map::new(
        names.to_set().filter(|name: Text| !(name == "_time"@ && cols.clock is Own)),
        |name: Text| known_of(cols, name),
    )
}

/// What is known after `table`: "the rows with these columns alone" (`commands.toml`).
/// Where it lists no pattern, the rows have no other column; `_time` is there where it
/// is listed. `_indextime` is a column of its own from then on, where the rows have no
/// other.
pub open spec fn table_layout(cols: Layout, names: Seq<Text>) -> Layout {
    let starred_names = exists|i: int| 0 <= i < names.len() && starred(#[trigger] names[i]);
    let closed = cols.closed || !starred_names;
    Layout {
        known: if starred_names {
            known_kept(cols.known, |name: Text| listed_name(names, name))
        } else {
            known_listed(cols, names)
        },
        closed,
        clock: if listed_name(names, "_time"@) {
            cols.clock
        } else {
            Clock::Gone
        },
        arrival: cols.arrival && listed_name(names, "_indextime"@) && !closed,
        elements: cols.elements,
    }
}

/// A row of `table`: its listed columns, `_indextime` moved to a column of its own
/// where the layout after says so.
pub open spec fn table_row(cols: Layout, names: Seq<Text>, row: Record) -> Record {
    let after = table_layout(cols, names);
    let row_kept = kept_columns(row, |name: Text| listed_name(names, name));
    if is_arrival(cols, "_indextime"@) && listed_name(names, "_indextime"@) && !is_arrival(
        after,
        "_indextime"@,
    ) {
        put(row_kept, "_indextime"@, at(row, "$arrived"@))
    } else {
        row_kept
    }
}

/// `table`: the rows with the columns it lists, in its patterns too. `table -` is no
/// form Splunk has.
pub(in crate::spl) open spec fn table_command(
    s: Searched,
    of: plain::Stage,
    columns: plain::Columns,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match columns.names {
        Some(names) if !columns.minus && names@.len() > 0 => {
            let names = texts_of(names@);
            &&& after.cols == table_layout(before.cols, names)
            &&& each_row(before, after, |row: Record| table_row(before.cols, names, row))
        },
        _ => boxed(before, after),
    }
}

/// Whether `fields` keeps a field without being asked: one whose name begins with `_`.
/// Splunk: `fields id` keeps `_time`, `_raw`, `_indextime` and a `_x` that `eval` set;
/// "The fields command does not remove internal fields unless you explicitly specify
/// that the fields should not appear in the output" (page "fields").
pub open spec fn internal(name: Text) -> bool {
    name.len() > 0 && name[0] == '_'
}

/// What `fields` keeps of the names: those it lists, and the internal ones; or, with
/// `-`, all but those it lists.
pub open spec fn fields_keeps(minus: bool, names: Seq<Text>, name: Text) -> bool {
    if minus {
        !listed_name(names, name)
    } else {
        listed_name(names, name) || internal(name)
    }
}

/// What is known after `fields`: the columns it keeps, as they were. `_time` and
/// `_indextime` go where it takes them away (#5604, measured).
pub open spec fn fields_layout(cols: Layout, minus: bool, names: Seq<Text>) -> Layout {
    Layout {
        known: known_kept(cols.known, |name: Text| fields_keeps(minus, names, name)),
        clock: if fields_keeps(minus, names, "_time"@) {
            cols.clock
        } else {
            Clock::Gone
        },
        arrival: cols.arrival && fields_keeps(minus, names, "_indextime"@),
        ..cols
    }
}

/// `fields`: "the rows with these columns, `_time` and `_raw`, or without them"
/// (`commands.toml`).
pub(in crate::spl) open spec fn fields_command(
    s: Searched,
    of: plain::Stage,
    columns: plain::Columns,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match columns.names {
        Some(names) if names@.len() > 0 => {
            let names = texts_of(names@);
            &&& after.cols == fields_layout(before.cols, columns.minus, names)
            &&& each_row(
                before,
                after,
                |row: Record|
                    kept_columns(row, |name: Text| fields_keeps(columns.minus, names, name)),
            )
        },
        _ => boxed(before, after),
    }
}

// ---- rename
/// The name a pattern of one `*` gives a name that the pattern `from` matches: what the
/// `*` stands for, put where the `*` of `to` is.
pub open spec fn moved_name(from: Text, to: Text, name: Text) -> Option<Text> {
    match (find(from, "*"@, 0), find(to, "*"@, 0)) {
        (Some(a), Some(b)) => {
            let (head, tail) = (from.take(a as int), from.skip(a + 1int));
            if name.len() >= head.len() + tail.len() && name.take(head.len() as int) == head
                && name.skip(name.len() - tail.len()) == tail {
                let middle = name.subrange(head.len() as int, name.len() - tail.len());
                Some(to.take(b as int) + middle + to.skip(b + 1int))
            } else {
                None
            }
        },
        _ => if name == from {
            Some(to)
        } else {
            None
        },
    }
}

/// The name a pattern of one `*` comes from, for a name that `to` matches.
pub open spec fn source_name(from: Text, to: Text, name: Text) -> Option<Text> {
    moved_name(to, from, name)
}

/// Whether a text has at most one `*`.
pub open spec fn one_star(t: Text) -> bool {
    match find(t, "*"@, 0) {
        Some(a) => !t.skip(a + 1int).contains('*'),
        None => true,
    }
}

/// Whether an item of `rename` is read: two names, or two patterns of one `*` each,
/// neither of which touches `_time` or `_indextime` while they are the event's own.
pub open spec fn rename_said(cols: Layout, from: Text, to: Text) -> bool {
    &&& from.len() > 0 && to.len() > 0
    &&& starred(from) == starred(to)
    &&& one_star(from) && one_star(to)
    &&& starred(from) ==> !(fits_name(from, "_time"@) || fits_name(to, "_time"@) || fits_name(
        from,
        "_indextime"@,
    ) || fits_name(to, "_indextime"@))
}

/// What is known after one item of `rename`. A name: the new column is what the old
/// one was, and the old one is gone; `_time` is gone or a column from then on, and
/// `_indextime` no longer the event's own ("after `fields -` or `rename`, the field is
/// not there", #5604, measured). A pattern: each known column it matches goes to its
/// new name; one that the new pattern matches is no longer known where the rows may
/// have other columns, which may come to that name.
pub open spec fn renamed_layout(cols: Layout, from: Text, to: Text) -> Layout {
    if !starred(from) {
        let was = known_of(cols, from);
        Layout {
            known: cols.known.remove(from).insert(to, was),
            clock: if to == "_time"@ {
                Clock::Column
            } else if from == "_time"@ {
                Clock::Gone
            } else {
                cols.clock
            },
            arrival: cols.arrival && from != "_indextime"@ && to != "_indextime"@,
            ..cols
        }
    } else {
        Layout {
            known: Map::new(
                cols.known.dom().filter(
                    |name: Text| !fits_name(from, name) && (cols.closed || !fits_name(to, name)),
                ) + cols.known.dom().filter(|name: Text| fits_name(from, name)).map(
                    |name: Text| moved_name(from, to, name)->0,
                ),
                |name: Text|
                    match source_name(from, to, name) {
                        Some(source) if cols.known.contains_key(source) => cols.known[source],
                        _ => cols.known[name],
                    },
            ),
            ..cols
        }
    }
}

/// The columns of a row that a pattern matches, with their new names.
pub open spec fn moved_columns(row: Record, from: Text, to: Text) -> Record {
    row.filter(|c: (Text, Value)| !own(c.0) && fits_name(from, name_of(c.0))).map_values(
        |c: (Text, Value)|
            (
                column_of(
                    match moved_name(from, to, name_of(c.0)) {
                        Some(n) => n,
                        None => name_of(c.0),
                    },
                ),
                c.1,
            ),
    )
}

/// A row with some columns written, in order.
pub open spec fn put_all(row: Record, columns: Record) -> Record
    decreases columns.len(),
{
    if columns.len() == 0 {
        row
    } else {
        put_all(put(row, columns[0].0, columns[0].1), columns.skip(1))
    }
}

/// A row after one item of `rename`: a column by another name, "One of that name is
/// replaced, also by nothing" (`commands.toml`).
pub open spec fn renamed_row(cols: Layout, from: Text, to: Text, row: Record) -> Record {
    if !starred(from) {
        let place = place_of(cols, from);
        put(without(row, place), column_of(to), at(row, place))
    } else {
        put_all(
            row.filter(|c: (Text, Value)| own(c.0) || !fits_name(from, name_of(c.0))),
            moved_columns(row, from, to),
        )
    }
}

/// Whether an item of `rename` comes again later with the same old name: then the
/// later one is the one that counts. Splunk: `rename a as x, a as y` gives `y` alone.
pub open spec fn renamed_again(items: Seq<(Text, Text)>, i: int) -> bool {
    exists|j: int| i < j < items.len() && (#[trigger] items[j]).0 == items[i].0
}

/// What is known after the first `n` items of `rename`, each reading the one before.
pub open spec fn rename_layout(cols: Layout, items: Seq<(Text, Text)>, n: nat) -> Layout
    decreases n,
{
    if n == 0 || n > items.len() {
        cols
    } else {
        let before = rename_layout(cols, items, (n - 1) as nat);
        if renamed_again(items, n - 1) {
            before
        } else {
            renamed_layout(before, items[n - 1].0, items[n - 1].1)
        }
    }
}

/// A row after the first `n` items of `rename`.
pub open spec fn rename_row(cols: Layout, items: Seq<(Text, Text)>, n: nat, row: Record) -> Record
    decreases n,
{
    if n == 0 || n > items.len() {
        row
    } else {
        let row = rename_row(cols, items, (n - 1) as nat, row);
        if renamed_again(items, n - 1) {
            row
        } else {
            renamed_row(
                rename_layout(cols, items, (n - 1) as nat),
                items[n - 1].0,
                items[n - 1].1,
                row,
            )
        }
    }
}

/// The items of a `rename` as texts.
pub open spec fn rename_items(renames: Seq<(String, String)>) -> Seq<(Text, Text)> {
    renames.map_values(|r: (String, String)| (r.0@, r.1@))
}

/// Whether every item of a `rename` is read, each with what is known after those
/// before it.
pub open spec fn renames_said(cols: Layout, items: Seq<(Text, Text)>) -> bool {
    &&& items.len() > 0
    &&& forall|i: int|
        0 <= i < items.len() ==> rename_said(
            rename_layout(cols, items, i as nat),
            (#[trigger] items[i]).0,
            items[i].1,
        )
}

/// `rename`: each item in order.
pub(in crate::spl) open spec fn rename_command(
    s: Searched,
    of: plain::Stage,
    renames: Option<Vec<(String, String)>>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match renames {
        Some(r) if renames_said(before.cols, rename_items(r@)) => {
            let items = rename_items(r@);
            &&& after.cols == rename_layout(before.cols, items, items.len())
            &&& each_row(
                before,
                after,
                |row: Record| rename_row(before.cols, items, items.len(), row),
            )
        },
        _ => boxed(before, after),
    }
}

// ---- Regular expressions
/// The matches of a pattern of `rex` or `regex` in a text, Perl's: where "it is not
/// read", none.
pub open spec fn found(pattern: Text, asks: Asks, s: Text) -> Option<Seq<Match>> {
    regex_matches(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, asks, s)
}

/// Whether a pattern is read.
pub open spec fn pattern_read(pattern: Text) -> bool {
    found(pattern, Asks::Part, Seq::empty()) is Some
}

/// The text of each value of a field, a number as its text; none where one has none.
pub open spec fn texts_held(v: Value) -> Seq<Option<Text>> {
    listed(one(v)).map_values(|x: Value| text_of(x))
}

/// The text `regex` tests of a field: of several values, each with a line feed between
/// them (Splunk: of ab, cd, `d` and `b\ncd` match and `b$` does not); none where it
/// has no value.
pub open spec fn tested_text(v: Value) -> Option<Text> {
    let items = texts_held(v);
    if v is Missing || items.len() == 0 || exists|i: int|
        0 <= i < items.len() && (#[trigger] items[i]) is None {
        None
    } else {
        Some(joined(items.map_values(|t: Option<Text>| t->0), seq!['\n']))
    }
}

/// Whether a field matches a pattern.
pub open spec fn some_match(pattern: Text, v: Value) -> bool {
    tested_text(v) matches Some(t) && found(pattern, Asks::Part, t) matches Some(m) && m.len() > 0
}

// ---- regex
/// What `regex` tests: the field, `!=`, and the pattern. A text alone is of `_raw`.
pub(in crate::spl) open spec fn regex_parts(tested: plain::Tested) -> Option<(Text, bool, Text)> {
    match tested {
        plain::Tested::Text(t) => Some(("_raw"@, false, unslashed(unquoted(t@)))),
        plain::Tested::Compared(t) => match find(t@, "="@, 0) {
            Some(at) if at > 0 => {
                let not = t@[at - 1] == '!';
                let name = unquoted(
                    t@.take(
                        if not {
                            at - 1
                        } else {
                            at as int
                        },
                    ),
                );
                Some((name, not, unslashed(unquoted(t@.skip(at + 1int)))))
            },
            _ => None,
        },
    }
}

/// `regex`: "a filter by a `pcre` test; with `!=`, a row without the field stays"
/// (`commands.toml`). A field of several values is tested with a line feed between
/// them.
pub(in crate::spl) open spec fn regex_command(
    s: Searched,
    of: plain::Stage,
    tested: Option<plain::Tested>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match tested {
        Some(t) => match regex_parts(t) {
            Some((name, not, pattern)) if name.len() > 0 && pattern_read(pattern) => kept(
                before,
                after,
                |row: Record| some_match(pattern, field_of(s, before.cols, row, name)) != not,
            ),
            _ => boxed(before, after),
        },
        None => boxed(before, after),
    }
}

// ---- rex
/// The value of a named group of a match, where it took part.
pub open spec fn group_of(m: Match, name: Text) -> Option<Text> {
    if exists|i: int| 0 <= i < m.names.len() && (#[trigger] m.names[i]).0 == name {
        let i = choose|i: int| 0 <= i < m.names.len() && (#[trigger] m.names[i]).0 == name;
        let n = m.names[i].1;
        if n < m.groups.len() {
            m.groups[n as int]
        } else {
            None
        }
    } else {
        None
    }
}

/// The names of a pattern's named groups.
pub open spec fn group_names(pattern: Text) -> Seq<Text> {
    no_match_of(Dialect::Pcre, pattern, Seq::empty(), Case::Exact, Asks::Groups).names.map_values(
        |n: (Text, nat)| n.0,
    )
}

/// How many matches `rex` takes: `max_match`, 1 where it is not written, every one for 0.
pub(in crate::spl) open spec fn most_matches(of: plain::Stage) -> Option<nat> {
    match option(of, "max_match"@) {
        Some(t) => whole(t),
        None => Some(1),
    }
}

/// The values a named group of `rex` gives over some matches: "each group from the
/// first match on" (case "all matches over a field"), where the first match keeps
/// what the field had where the group took no part in it, and a later one adds
/// nothing then.
pub open spec fn group_values(old: Value, matches: Seq<Match>, name: Text) -> Seq<Value> {
    let first = match group_of(matches[0], name) {
        Some(t) => seq![Value::Str(t)],
        None => if old is Missing {
            Seq::empty()
        } else {
            listed(one(old))
        },
    };
    first + matches.skip(1).filter(|m: Match| group_of(m, name) is Some).map_values(
        |m: Match| Value::Str(group_of(m, name)->0),
    )
}

/// One value, or a list of several.
pub open spec fn gathered(items: Seq<Value>) -> Value {
    if items.len() == 0 {
        Value::Missing
    } else if items.len() == 1 {
        items[0]
    } else {
        Value::List(items)
    }
}

/// What a named group of `rex` writes over a match or matches: where it took part in
/// none, the field as it was. Splunk: "without a match the field stays", "a group that
/// did not match leaves its field".
pub open spec fn group_written(old: Value, matches: Seq<Match>, most: nat, name: Text) -> Value {
    let taken = if most == 0 || matches.len() <= most {
        matches
    } else {
        matches.take(most as int)
    };
    if taken.len() == 0 {
        old
    } else if most == 1 {
        match group_of(taken[0], name) {
            Some(t) => Value::Str(t),
            None => old,
        }
    } else {
        gathered(group_values(old, taken, name))
    }
}

/// A row after `rex` of a text: each named group written.
pub open spec fn rex_written(
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    matches: Seq<Match>,
    most: nat,
) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        let name = names[0];
        let place = place_of(cols, name);
        rex_written(
            cols,
            put(row, place, group_written(at(row, place), matches, most, name)),
            names.skip(1),
            matches,
            most,
        )
    }
}

/// Whether two rows are alike but for some columns.
pub open spec fn alike_but(cols: Layout, a: Record, b: Record, names: Seq<Text>) -> bool {
    &&& shown(a).filter(|c: (Text, Value)| !names.contains(c.0)) == shown(b).filter(
        |c: (Text, Value)| !names.contains(c.0),
    )
    &&& cols.clock is Own ==> at(a, "$time"@) == at(b, "$time"@)
    &&& is_arrival(cols, "_indextime"@) ==> at(a, "$arrived"@) == at(b, "$arrived"@)
}

/// The first `most` matches of a pattern in each of some texts, every one for 0: of a
/// field of several values. None where a value has no text.
pub open spec fn first_matches(pattern: Text, most: nat, texts: Seq<Option<Text>>) -> Option<
    Seq<Match>,
>
    decreases texts.len(),
{
    if texts.len() == 0 {
        Some(Seq::empty())
    } else {
        match (texts[0], first_matches(pattern, most, texts.skip(1))) {
            (Some(t), Some(rest)) => match found(pattern, Asks::Groups, t) {
                Some(m) => Some(
                    (if most == 0 || m.len() <= most {
                        m
                    } else {
                        m.take(most as int)
                    }) + rest,
                ),
                None => None,
            },
            _ => None,
        }
    }
}

/// What a named group writes over a field of several values, of the first match in
/// each: what the field had, and then the value of the group in each match where it
/// took part. Where it took part in none, the field as it was. Splunk: `rex field=f
/// "a=(?<x>\d)"` of `a=1`, `b`, `a=3` gives 1, 3, and old, 1, 3 where `x` was old;
/// with `max_match=0`, of `a=1 a=2`, `b`, `a=3` old, 1, 2, 3.
pub open spec fn added(old: Value, matches: Seq<Match>, name: Text) -> Value {
    let new = matches.filter(|m: Match| group_of(m, name) is Some).map_values(
        |m: Match| Value::Str(group_of(m, name)->0),
    );
    if new.len() == 0 {
        old
    } else {
        gathered(
            (if old is Missing {
                Seq::empty()
            } else {
                listed(one(old))
            }) + new,
        )
    }
}

/// A row after `rex` of a field of several values: each named group added to.
pub open spec fn rex_added(
    cols: Layout,
    row: Record,
    names: Seq<Text>,
    matches: Seq<Match>,
) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        let place = place_of(cols, names[0]);
        rex_added(
            cols,
            put(row, place, added(at(row, place), matches, names[0])),
            names.skip(1),
            matches,
        )
    }
}

/// What `rex` may give of a row: where the field holds one value, each group written;
/// where it holds none, the row as it was; where it holds several, each group added to.
pub open spec fn rex_row(
    s: Searched,
    cols: Layout,
    source: Text,
    pattern: Text,
    most: nat,
    row: Record,
    after: Record,
) -> bool {
    let v = field_of(s, cols, row, source);
    let names = group_names(pattern);
    if v is Missing {
        same_row(cols, after, row)
    } else if listed(one(v)).len() == 1 && text_of(v) is Some {
        match found(pattern, Asks::Groups, text_of(v)->0) {
            Some(matches) => same_row(cols, after, rex_written(cols, row, names, matches, most)),
            None => true,
        }
    } else if first_matches(pattern, most, texts_held(v)) is Some {
        same_row(
            cols,
            after,
            rex_added(cols, row, names, first_matches(pattern, most, texts_held(v))->0),
        )
    } else {
        alike_but(cols, after, row, names.map_values(|n: Text| place_of(cols, n)))
    }
}

/// What is known of a column that a command may write a text in, beside what it held.
pub open spec fn with_text(was: Column, list: bool) -> Column {
    Column {
        kind: if was.kind is Str {
            Kind::Str
        } else {
            Kind::Text
        },
        list: was.list || list,
        evaluated: was.evaluated,
    }
}

/// What is known after some columns may be given a text.
pub open spec fn texts_written(cols: Layout, names: Seq<Text>, list: bool) -> Layout
    decreases names.len(),
{
    if names.len() == 0 {
        cols
    } else {
        let name = names[0];
        texts_written(
            Layout {
                known: cols.known.insert(name, with_text(known_of(cols, name), list)),
                ..cols
            },
            names.skip(1),
            list,
        )
    }
}

/// Whether a field that a command writes a text in is one it can: no time, and not
/// `_time` or `_indextime` while they are the event's own.
pub open spec fn writable(cols: Layout, name: Text) -> bool {
    !(known_of(cols, name).kind is Time) && !(name == "_time"@ && cols.clock is Own) && !is_arrival(
        cols,
        name,
    )
}

/// `rex` with `mode=sed`: `s/pattern/new/` of the first match, `s/…/…/g` of every one,
/// or `s/…/…/n` of the n-th; `y` is a box.
pub open spec fn sed_parts(t: Text) -> Option<(Text, Text, Text)> {
    if t.len() >= 2 && t[0] == 's' && t[1] == '/' {
        let parts = split(t.skip(2), "/"@);
        if parts.len() == 3 {
            Some((parts[0], parts[1], parts[2]))
        } else {
            None
        }
    } else {
        None
    }
}

/// The matches that `sed` replaces: those of a flag, of `replace` where it is `g`.
pub open spec fn sed_matches(all: Seq<Match>, how: Text) -> Option<Seq<Match>> {
    if how == "g"@ {
        Some(all)
    } else if how.len() == 0 {
        Some(
            all.take(
                if all.len() > 0 {
                    1int
                } else {
                    0int
                },
            ),
        )
    } else {
        match whole(how) {
            Some(n) if n > 0 => Some(
                if n <= all.len() {
                    seq![all[n - 1]]
                } else {
                    Seq::empty()
                },
            ),
            _ => None,
        }
    }
}

/// What `sed` gives of a text: where nothing is matched, none, and the field stays.
pub open spec fn sedded(pattern: Text, new: Text, how: Text, s: Text) -> Option<Option<Text>> {
    match found(pattern, Asks::Groups, s) {
        Some(all) => match sed_matches(taken(all, s.len()), how) {
            Some(chosen) => Some(
                if chosen.len() == 0 {
                    None
                } else {
                    Some(rewritten(s, chosen, new, 0))
                },
            ),
            None => None,
        },
        None => None,
    }
}

/// What `sed` gives of each value of a field: each with what is put for each match,
/// one with none as it was. None where a value has no text or is a box.
pub open spec fn sedded_all(pattern: Text, new: Text, how: Text, items: Seq<Value>) -> Option<
    Seq<Value>,
>
    decreases items.len(),
{
    if items.len() == 0 {
        Some(Seq::empty())
    } else {
        match (text_of(items[0]), sedded_all(pattern, new, how, items.skip(1))) {
            (Some(t), Some(rest)) => match sedded(pattern, new, how, t) {
                Some(Some(changed)) => Some(seq![Value::Str(changed)] + rest),
                Some(None) => Some(seq![items[0]] + rest),
                None => None,
            },
            _ => None,
        }
    }
}

/// What `rex mode=sed` may give of a row: the field with what is put for each match in
/// each value (Splunk: of a list ab, cb, `s/b/x/` gives ax, cx), as it was where nothing
/// is matched; nothing where it holds a list of no value (Splunk: `isnull` of it is
/// true then).
pub open spec fn sed_row(
    s: Searched,
    cols: Layout,
    source: Text,
    pattern: Text,
    new: Text,
    how: Text,
    row: Record,
    after: Record,
) -> bool {
    let v = field_of(s, cols, row, source);
    let place = place_of(cols, source);
    if v is Missing {
        same_row(cols, after, row)
    } else {
        match sedded_all(pattern, new, how, listed(one(v))) {
            Some(items) => same_row(
                cols,
                after,
                if items == listed(one(v)) && items.len() > 0 {
                    row
                } else {
                    put(row, place, gathered(items))
                },
            ),
            None => alike_but(cols, after, row, seq![place]),
        }
    }
}

/// Whether each row of `after` is one that `may` allows of the row of `before` at its
/// place.
pub open spec fn each_may(before: Flow, after: Flow, may: spec_fn(Record, Record) -> bool) -> bool {
    after.rows.len() == before.rows.len() && forall|i: int|
        0 <= i < after.rows.len() ==> may(#[trigger] before.rows[i], after.rows[i])
}

/// `rex`: "a column for each named group, of each value. A match writes over what the
/// field had … `mode=sed` with `s` is a `replace`" (`commands.toml`). It reads
/// `field=`, or `_raw`.
pub(in crate::spl) open spec fn rex_command(
    s: Searched,
    of: plain::Stage,
    pattern: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let source = match option(of, "field"@) {
        Some(f) => f,
        None => "_raw"@,
    };
    let said = options_in(of, seq!["field"@, "mode"@, "max_match"@]) && source.len() > 0;
    match pattern {
        Some(p) if said && option(of, "mode"@) is None => {
            let pattern = unslashed(p@);
            let names = group_names(pattern);
            if pattern_read(pattern) && most_matches(of) is Some && names.len() > 0 && forall|
                i: int,
            |
                0 <= i < names.len() ==> writable(before.cols, #[trigger] names[i]) {
                let most = most_matches(of)->0;
                &&& after.cols == texts_written(before.cols, names, most != 1)
                &&& each_may(
                    before,
                    after,
                    |row: Record, out: Record|
                        rex_row(s, before.cols, source, pattern, most, row, out),
                )
            } else {
                boxed(before, after)
            }
        },
        Some(p) if said && option(of, "mode"@) == Some("sed"@) && option(
            of,
            "max_match"@,
        ) is None => match sed_parts(unslashed(p@)) {
            Some((pattern, new, how)) if pattern_read(pattern) && !read_anew(pattern)
                && !new.contains('&') && writable(before.cols, source) && sed_matches(
                Seq::empty(),
                how,
            ) is Some => {
                &&& after.cols == texts_written(before.cols, seq![source], false)
                &&& each_may(
                    before,
                    after,
                    |row: Record, out: Record|
                        sed_row(s, before.cols, source, pattern, new, how, row, out),
                )
            },
            _ => boxed(before, after),
        },
        _ => boxed(before, after),
    }
}

/// `erex`: a box (`commands.toml`: "unsupported"): it learns a pattern from examples.
pub(in crate::spl) open spec fn erex_command(
    s: Searched,
    of: plain::Stage,
    pattern: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    boxed(before, after)
}

// ---- fillnull
/// The text that `fillnull` puts: `value=`, or `0`.
pub(in crate::spl) open spec fn fill_value(of: plain::Stage) -> Text {
    match option(of, "value"@) {
        Some(v) => v,
        None => "0"@,
    }
}

/// A row with a value put in a field it lacks. `""` is a value (case "fillnull: an
/// empty text stays").
pub open spec fn filled(cols: Layout, row: Record, name: Text, v: Text) -> Record {
    let place = place_of(cols, name);
    if at(row, place) is Missing {
        put(row, place, Value::Str(v))
    } else {
        row
    }
}

/// A row with a value put in each of some fields that it lacks.
pub open spec fn filled_all(cols: Layout, row: Record, names: Seq<Text>, v: Text) -> Record
    decreases names.len(),
{
    if names.len() == 0 {
        row
    } else {
        filled_all(cols, filled(cols, row, names[0], v), names.skip(1), v)
    }
}

/// Whether some row has a value in a column. An empty text is one, and so is a list of no value
/// (Splunk 10.6.1, cases "mvexpand: an empty text is a value", "a list of no value is a value").
pub open spec fn some_has(rows: Seq<Record>, place: Text) -> bool {
    exists|i: int| 0 <= i < rows.len() && !(at(#[trigger] rows[i], place) is Missing)
}

/// What a stage leaves open of a field: whether Splunk still has the field as a column of its
/// results though no row has a value in it now.
pub open spec fn stays_name(what: Text, starts: u64, name: Text) -> Text {
    open_name(what + seq![':'] + decimal_text(starts as nat) + seq![':'] + name)
}

/// Whether Splunk has a field as a column of its results at a stage. Once a row had a value in it,
/// it is one to the end, also after the rows with a value are gone and after it is set to null
/// (Splunk 10.6.1, cases "fillnull: the rows with a value are gone", "fillnull: a field that is
/// set to null"). So where a row has a value it is one. Where none has, what came before says it,
/// and the order in which Splunk runs the stages, which its optimizer changes: `eval a=… | where
/// n>1` has the column where the `where` runs second. The environment says it of each stage and
/// field: its second candidate is that it has.
pub(in crate::spl) open spec fn has_column(
    s: Searched,
    of: plain::Stage,
    what: Text,
    rows: Seq<Record>,
    place: Text,
    name: Text,
) -> bool {
    some_has(rows, place) || (s.env.opened)(stays_name(what, of.starts, name)).nth == 1
}

/// The columns that `fillnull` fills: those that it names, and of all those that the results have.
pub(in crate::spl) open spec fn columns_filled(
    s: Searched,
    of: plain::Stage,
    cols: Layout,
    listed: Seq<Text>,
    named: bool,
    rows: Seq<Record>,
) -> Seq<Text> {
    listed.filter(
        |name: Text| named || has_column(s, of, "fillnull"@, rows, place_of(cols, name), name),
    )
}

/// The known columns of a table, which has no other.
pub open spec fn known_names(cols: Layout) -> Seq<Text> {
    cols.known.dom().to_seq()
}

/// Whether `fillnull` can fill each of these names: it is no pattern and not `_time`, and it can
/// be written. It is a function of its own: where `names` is bound by an `if`, the trigger would
/// hold that `if`, and Z3 drops such a trigger.
pub(in crate::spl) open spec fn all_fillable(cols: Layout, names: Seq<Text>) -> bool {
    forall|i: int|
        0 <= i < names.len() ==> !starred(#[trigger] names[i]) && names[i] != "_time"@ && writable(
            cols,
            names[i],
        )
}

/// `fillnull`: "`coalesce` of the fields named, or of all where the search says which
/// there are" (`commands.toml`). A pattern among the names, a column of times, `_time`
/// (Splunk: `eval _time=null() | fillnull _time` shows no `_time`), or `_indextime`
/// while it is the event's own, is a box. A field that holds a list of no value is
/// there, and stays so (Splunk: `mvcount` of it is 0 after `fillnull`).
pub(in crate::spl) open spec fn fillnull_command(
    s: Searched,
    of: plain::Stage,
    names: Option<Vec<String>>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let v = fill_value(of);
    match names {
        Some(names) if options_in(of, seq!["value"@]) => {
            let listed = if names@.len() > 0 {
                texts_of(names@)
            } else {
                known_names(before.cols)
            };
            let filled = columns_filled(s, of, before.cols, listed, names@.len() > 0, before.rows);
            if (names@.len() > 0 || before.cols.closed) && all_fillable(before.cols, listed) {
                &&& after.cols == texts_written(before.cols, listed, false)
                &&& each_row(before, after, |row: Record| filled_all(before.cols, row, filled, v))
            } else {
                boxed(before, after)
            }
        },
        _ => boxed(before, after),
    }
}

// ---- head, tail and reverse
/// How many rows `head` or `tail` takes: `limit=`, the number, or 10 (`commands.toml`,
/// "10 without a number"). Both is no form Splunk has (Splunk: `head 3 limit=2` gives
/// nothing), and neither is a number that is not whole digits (`head 2.5`, `head -1`,
/// `head 1e1`). Nor is 0 one: Splunk: "The number of results must be a positive number"
/// of `head 0`, `head limit=0`, `tail 0` and `tail limit=0`.
pub(in crate::spl) open spec fn how_many(of: plain::Stage, cut: plain::Cut) -> Option<nat> {
    let n = match option(of, "limit"@) {
        Some(t) => if cut.number is Some {
            None
        } else {
            whole(t)
        },
        None => match cut.number {
            Some(n) => whole(n@),
            None => Some(10),
        },
    };
    if n == Some(0nat) {
        None
    } else {
        n
    }
}

/// Whether a `head` or `tail` is read: no condition and nothing else but its number
/// and the options it has.
pub(in crate::spl) open spec fn cut_said(
    of: plain::Stage,
    cut: plain::Cut,
    options: Seq<Text>,
) -> bool {
    !cut.other && options_in(of, options) && how_many(of, cut) is Some
}

/// `head`: "the first rows in the running order, 10 without a number" (`commands.toml`).
pub(in crate::spl) open spec fn head_command(
    s: Searched,
    of: plain::Stage,
    cut: plain::Cut,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    if cut_said(of, cut, seq!["limit"@]) {
        let n = how_many(of, cut)->0;
        &&& after.cols == before.cols
        &&& same_rows(
            after.cols,
            after.rows,
            before.rows.take(
                if n <= before.rows.len() {
                    n as int
                } else {
                    before.rows.len() as int
                },
            ),
        )
    } else {
        boxed(before, after)
    }
}

/// `tail`: "the last rows, the last one first" (`commands.toml`). It takes `limit=`
/// as `head` does (Splunk: `tail limit=2`).
pub(in crate::spl) open spec fn tail_command(
    s: Searched,
    of: plain::Stage,
    cut: plain::Cut,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    if cut_said(of, cut, seq!["limit"@]) {
        let n = how_many(of, cut)->0;
        let len = before.rows.len();
        &&& after.cols == before.cols
        &&& same_rows(
            after.cols,
            after.rows,
            before.rows.reverse().take(
                if n <= len {
                    n as int
                } else {
                    len as int
                },
            ),
        )
    } else {
        boxed(before, after)
    }
}

/// `reverse`: "the running order turned round" (`commands.toml`).
pub(in crate::spl) open spec fn reverse_command(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    if of.options@.len() == 0 {
        &&& after.cols == before.cols
        &&& same_rows(after.cols, after.rows, before.rows.reverse())
    } else {
        boxed(before, after)
    }
}

/// A command that only changes how results are shown or where the search runs: "it
/// changes how results are shown or where the search runs" (`commands.toml`), so the
/// table stays as it was.
pub(in crate::spl) open spec fn shown_command(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    after == before
}

// ---- sort
/// Whether a character is white space to C: a blank, a tab, the ends of lines and pages.
pub open spec fn is_blank(c: char) -> bool {
    c == ' ' || '\t' <= c && c <= '\r'
}

/// How many characters of a text are blanks at its start.
pub open spec fn blanks(t: Text) -> nat
    decreases t.len(),
{
    if t.len() > 0 && is_blank(t[0]) {
        1 + blanks(t.skip(1))
    } else {
        0
    }
}

/// How long the number is that a text starts with: of its first `n` characters, the
/// longest start that reads as a number; 0 where none does.
pub open spec fn number_length(t: Text, n: nat) -> nat
    decreases n,
{
    if n == 0 || n > t.len() {
        0
    } else if read_number(t.take(n as int)) is Some {
        n
    } else {
        number_length(t, (n - 1) as nat)
    }
}

/// The number a text starts with, after the blanks at its start: `9:30` is 9, `5 a` is
/// 5 and ` 7` is 7 (Splunk: `sort 0 num(v)` and `convert num(v)`).
pub open spec fn number_start(t: Text) -> Option<Text> {
    let rest = t.skip(blanks(t) as int);
    let n = number_length(rest, rest.len());
    if n == 0 {
        None
    } else {
        Some(rest.take(n as int))
    }
}

/// The four numbers of an address, `10.0.0.9`: digits, four times, with points between.
pub open spec fn octets(t: Text) -> Option<Seq<nat>> {
    let parts = split(t, "."@);
    if parts.len() == 4 && forall|i: int| 0 <= i < 4 ==> whole(#[trigger] parts[i]) is Some {
        Some(parts.map_values(|p: Text| whole(p)->0))
    } else {
        None
    }
}

/// How two lists of numbers stand: by the first in which they differ.
pub open spec fn sizes_order(a: Seq<nat>, b: Seq<nat>) -> Order
    decreases a.len(),
{
    if a.len() == 0 || a.len() != b.len() {
        Order::Tied
    } else if a[0] < b[0] {
        Order::Before
    } else if a[0] > b[0] {
        Order::After
    } else {
        sizes_order(a.skip(1), b.skip(1))
    }
}

/// What a hexadecimal digit counts.
pub open spec fn hex_digit(c: char) -> Option<nat> {
    if '0' <= c && c <= '9' {
        Some((c as nat - 48) as nat)
    } else if 'a' <= c && c <= 'f' {
        Some((c as nat - 87) as nat)
    } else if 'A' <= c && c <= 'F' {
        Some((c as nat - 55) as nat)
    } else {
        None
    }
}

/// How many hexadecimal digits a text starts with.
pub open spec fn hex_length(t: Text) -> nat
    decreases t.len(),
{
    if t.len() > 0 && hex_digit(t[0]) is Some {
        1 + hex_length(t.skip(1))
    } else {
        0
    }
}

/// The number that hexadecimal digits write.
pub open spec fn hex_value(t: Text) -> nat
    decreases t.len(),
{
    if t.len() == 0 {
        0
    } else {
        16 * hex_value(t.drop_last()) + hex_digit(t.last()).unwrap_or(0)
    }
}

/// Whether a text is `0x` and a hexadecimal digit, and what it goes on with.
pub open spec fn is_hex(t: Text) -> bool {
    t.len() > 2 && t[0] == '0' && (t[1] == 'x' || t[1] == 'X') && hex_length(t.skip(2)) > 0
}

/// The number that `sort` reads at the start of a text, after the blanks there, and whether the
/// text is that number and nothing else. Splunk: `sort 0 v` has `0x1A` between 25 and 27, `-0x10`
/// before -3, and `0xg` is 0 with a text after it.
pub open spec fn sort_number(t: Text) -> Option<(Value, bool)> {
    let rest = t.skip(blanks(t) as int);
    let body = unsigned(rest);
    if is_hex(body) {
        let n = hex_length(body.skip(2));
        let size = hex_value(body.skip(2).take(n as int)) as int;
        Some(
            (
                Value::Int(
                    if rest[0] == '-' {
                        -size
                    } else {
                        size
                    },
                ),
                n + 2 == body.len(),
            ),
        )
    } else {
        match number_start(t) {
            Some(x) => Some((read_number(x)->0, x.len() == rest.len())),
            None => None,
        }
    }
}

/// How two texts stand in `sort`: two addresses by their four numbers (Splunk: 10.0.0.9,
/// 10.0.0.10, 10.2.0.1, 10.10.0.1; 10.0.0.010 is tied with 10.0.0.10). Else "A text goes by the number it starts with, or else as
/// a text" (`commands.toml`), where both start with one; else "Lexicographical order
/// sorts items based on the values used to encode the items in computer memory"
/// (page "sort"). Two texts of the same number are tied where both are a number and nothing
/// else, and stand as texts where one is not. Splunk, `sort 0 v` of each two of 40 texts: 10, 010,
/// 10.0, 1e1 and 0xA are tied; `10 a` is after 10 and before 10.0 and `10 b`; 10.1 is before
/// 10.2.0.1, and that before 10.3.
pub open spec fn text_order(a: Text, b: Text) -> Order {
    if octets(a) is Some && octets(b) is Some {
        sizes_order(octets(a)->0, octets(b)->0)
    } else {
        match (sort_number(a), sort_number(b)) {
            (Some(x), Some(y)) => then(
                keys(key(x.0), key(y.0)),
                if x.1 && y.1 {
                    Order::Tied
                } else {
                    texts(a, b)
                },
            ),
            _ => texts(a, b),
        }
    }
}

/// The text a field gives `sort`; none where it has no value. Several values are one text,
/// a line feed between them. Splunk: `sort 0 l` gives a, then the list of a and b, then
/// that of a and c, then `a a`.
pub open spec fn sort_text(v: Value) -> Option<Text> {
    if v is Missing || listed(one(v)).len() == 0 {
        None
    } else {
        flat(one(v))
    }
}

/// How two rows stand by one key of `sort`, a field and whether it goes down: "without
/// the field, last" (`commands.toml`), both ways.
pub open spec fn key_order(a: Option<Text>, b: Option<Text>, down: bool) -> Order {
    match (a, b) {
        (Some(x), Some(y)) => if down {
            turned(text_order(x, y))
        } else {
            text_order(x, y)
        },
        (Some(_), None) => Order::Before,
        (None, Some(_)) => Order::After,
        (None, None) => Order::Tied,
    }
}

/// How two rows stand by the first `n` keys of `sort`.
pub open spec fn rows_order(
    s: Searched,
    cols: Layout,
    keys_of: Seq<(Text, bool)>,
    n: nat,
    a: Record,
    b: Record,
) -> Order
    decreases n,
{
    if n == 0 || n > keys_of.len() {
        Order::Tied
    } else {
        let (name, down) = keys_of[n - 1];
        then(
            rows_order(s, cols, keys_of, (n - 1) as nat, a, b),
            key_order(
                sort_text(field_of(s, cols, a, name)),
                sort_text(field_of(s, cols, b, name)),
                down,
            ),
        )
    }
}

/// Whether rows are in the order of some keys: no row comes after one that goes after
/// it. Ties are in any order.
pub open spec fn in_order(
    s: Searched,
    cols: Layout,
    keys_of: Seq<(Text, bool)>,
    rows: Seq<Record>,
) -> bool {
    forall|i: int, j: int|
        0 <= i < j < rows.len() ==> !(rows_order(
            s,
            cols,
            keys_of,
            keys_of.len(),
            #[trigger] rows[i],
            #[trigger] rows[j],
        ) is After)
}

/// Whether rows are all those of a table in the order of some keys.
pub open spec fn sorted_from(
    s: Searched,
    cols: Layout,
    keys_of: Seq<(Text, bool)>,
    from: Seq<Record>,
    rows: Seq<Record>,
) -> bool {
    rearranged(cols, from, rows) && in_order(s, cols, keys_of, rows)
}

/// Whether the keys go round among three rows: the first does not go after the second, nor
/// that after the third, but the first goes after the third. Splunk: so do 10.2.0.1,
/// 10.10.0.1 and `10.15:80`, of which the first two are addresses.
pub open spec fn goes_round(
    s: Searched,
    cols: Layout,
    keys_of: Seq<(Text, bool)>,
    rows: Seq<Record>,
    i: int,
    j: int,
    k: int,
) -> bool {
    let order = |a: int, b: int| rows_order(s, cols, keys_of, keys_of.len(), rows[a], rows[b]);
    &&& 0 <= i < rows.len() && 0 <= j < rows.len() && 0 <= k < rows.len()
    &&& !(order(i, j) is After) && !(order(j, k) is After) && order(i, k) is After
}

/// Whether rows are all those of a table: in the order of some keys, or in any order where
/// the keys go round among three of them.
pub open spec fn sorts(
    s: Searched,
    cols: Layout,
    keys_of: Seq<(Text, bool)>,
    from: Seq<Record>,
    rows: Seq<Record>,
) -> bool {
    ||| sorted_from(s, cols, keys_of, from, rows)
    ||| rearranged(cols, from, rows) && exists|i: int, j: int, k: int| #[trigger]
        goes_round(s, cols, keys_of, from, i, j, k)
}

/// The direction of the nearest key before `i` whose sign stands apart: down for `-`.
pub(in crate::spl) open spec fn sign_before(keys_of: Seq<Option<plain::SortKey>>, i: int) -> bool
    decreases i + 1,
{
    if i < 0 || i >= keys_of.len() {
        false
    } else {
        match keys_of[i] {
            Some(k) if k.sign is Some && k.apart => k.sign->0,
            _ => sign_before(keys_of, i - 1),
        }
    }
}

/// Whether a key goes down: by its own sign, or by the nearest sign before it that
/// stands apart, which holds for every key after it that has none. Splunk: `sort 0 - k
/// +u w` goes down by `k` and `w` and up by `u`, `sort 0 + k - u w` up by `k` and down
/// by `u` and `w`, and `sort 0 -k u` up by `u`.
pub(in crate::spl) open spec fn goes_down(keys_of: Seq<Option<plain::SortKey>>, i: int) -> bool {
    0 <= i < keys_of.len() && match keys_of[i] {
        Some(k) => match k.sign {
            Some(down) => down,
            None => sign_before(keys_of, i - 1),
        },
        None => false,
    }
}

/// The keys of a `sort` or of `dedup … sortby`: each field, and whether it goes down,
/// all turned round by a `desc` at the end. None where a key is not read: of another
/// shape, or with a function around its name but `auto`.
pub(in crate::spl) open spec fn sort_keys(
    keys_of: Seq<Option<plain::SortKey>>,
    turned_round: bool,
) -> Option<Seq<(Text, bool)>> {
    if keys_of.len() > 0 && forall|i: int|
        0 <= i < keys_of.len() ==> (#[trigger] keys_of[i] matches Some(k) && (k.how is None || (
        k.how matches Some(h) && h@ == "auto"@))) {
        Some(
            Seq::new(
                keys_of.len(),
                |i: int|
                    (
                        match keys_of[i] {
                            Some(k) => k.name@,
                            None => Seq::empty(),
                        },
                        goes_down(keys_of, i) != turned_round,
                    ),
            ),
        )
    } else {
        None
    }
}

/// How many rows `sort` keeps: "the first 10000 rows, or as many as it says; 0 is all"
/// (`commands.toml`), `limit=` before the number (cases "sort: limit wins over the
/// number").
pub(in crate::spl) open spec fn sort_count(of: plain::Stage, sort: plain::Sort) -> Option<nat> {
    match option(of, "limit"@) {
        Some(t) => whole(t),
        None => match sort.number {
            Some(n) => whole(n@),
            None => Some(10000),
        },
    }
}

/// The first `n` rows, all of them for 0.
pub open spec fn first_rows(rows: Seq<Record>, n: nat) -> Seq<Record> {
    if n == 0 || n >= rows.len() {
        rows
    } else {
        rows.take(n as int)
    }
}

/// `sort`: "the running order, and the first 10000 rows, or as many as it says; 0 is
/// all" (`commands.toml`). Ties come in any order.
pub(in crate::spl) open spec fn sort_command(
    s: Searched,
    of: plain::Stage,
    sort: plain::Sort,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match (sort_keys(sort.keys@, sort.turned), sort_count(of, sort)) {
        (Some(keys_of), Some(n)) if options_in(of, seq!["limit"@]) => {
            &&& after.cols == before.cols
            &&& exists|all: Seq<Record>| #[trigger]
                sorts(s, before.cols, keys_of, before.rows, all) && same_rows(
                    after.cols,
                    after.rows,
                    first_rows(all, n),
                )
        },
        _ => boxed(before, after),
    }
}

// ---- dedup
/// What a row has of a field as a key of `dedup`: the text of each value, a list being
/// one key (profile, "lists"); none where it has no value.
pub open spec fn key_of(v: Value) -> Option<Seq<Option<Text>>> {
    if v is Missing {
        None
    } else {
        Some(texts_held(v))
    }
}

/// A row's key of some fields: none where it lacks one of them.
pub open spec fn row_key(s: Searched, cols: Layout, names: Seq<Text>, row: Record) -> Option<
    Seq<Seq<Option<Text>>>,
> {
    if exists|i: int|
        0 <= i < names.len() && key_of(field_of(s, cols, row, #[trigger] names[i])) is None {
        None
    } else {
        Some(names.map_values(|n: Text| key_of(field_of(s, cols, row, n))->0))
    }
}

/// Whether `dedup` keeps the row at a place: one of the first `n` of its key, or, with
/// `keepempty=t`, one that has no key.
pub open spec fn deduped(
    s: Searched,
    cols: Layout,
    names: Seq<Text>,
    n: nat,
    empty: bool,
    rows: Seq<Record>,
    i: int,
) -> bool {
    match row_key(s, cols, names, rows[i]) {
        None => empty,
        Some(k) => rows.take(i).filter(|r: Record| row_key(s, cols, names, r) == Some(k)).len() < n,
    }
}

/// The rows that `dedup` keeps, in their order.
pub open spec fn dedup_rows(
    s: Searched,
    cols: Layout,
    names: Seq<Text>,
    n: nat,
    empty: bool,
    rows: Seq<Record>,
) -> Seq<Record> {
    Seq::new(rows.len(), |i: int| (i, rows[i])).filter(
        |p: (int, Record)| deduped(s, cols, names, n, empty, rows, p.0),
    ).map_values(|p: (int, Record)| p.1)
}

/// How many rows of each key `dedup` keeps: the number, or 1.
pub(in crate::spl) open spec fn dedup_count(dedup: plain::Dedup) -> Option<nat> {
    match dedup.number {
        Some(n) => match whole(n@) {
            Some(k) if k > 0 => Some(k),
            _ => None,
        },
        None => Some(1),
    }
}

/// `dedup`: "the first rows of each key in the running order; a row without a key is
/// dropped, or kept with `keepempty=t`. `consecutive` and `keepevents` are a box"
/// (`commands.toml`). With `sortby`, the rows are sorted first, and then the first of
/// each key taken (case "dedup: after a sort").
pub(in crate::spl) open spec fn dedup_command(
    s: Searched,
    of: plain::Stage,
    dedup: plain::Dedup,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let names = texts_of(dedup.names@);
    let said = !dedup.other && names.len() > 0 && options_in(
        of,
        seq!["keepevents"@, "keepempty"@, "consecutive"@],
    ) && option_flag(of, "keepempty"@) && !option_says(of, "keepevents"@) && option_flag(
        of,
        "keepevents"@,
    ) && !option_says(of, "consecutive"@) && option_flag(of, "consecutive"@);
    match dedup_count(dedup) {
        Some(n) if said => {
            let empty = option_says(of, "keepempty"@);
            &&& after.cols == before.cols
            &&& if dedup.keys@.len() == 0 {
                same_rows(
                    after.cols,
                    after.rows,
                    dedup_rows(s, before.cols, names, n, empty, before.rows),
                )
            } else {
                match sort_keys(dedup.keys@, false) {
                    Some(keys_of) => exists|all: Seq<Record>| #[trigger]
                        sorts(s, before.cols, keys_of, before.rows, all) && same_rows(
                            after.cols,
                            after.rows,
                            dedup_rows(s, before.cols, names, n, empty, all),
                        ),
                    None => true,
                }
            }
        },
        _ => boxed(before, after),
    }
}

// ---- makemv, nomv and mvexpand
/// The values of a field as `makemv` splits them: "`split` by `delim`, without the
/// empty values" (`commands.toml`), of each value with a line feed between them.
pub open spec fn split_values(v: Value, by: Text) -> Value {
    let texts = texts_held(v).filter(|t: Option<Text>| t is Some).map_values(
        |t: Option<Text>| t->0,
    );
    Value::List(
        split(joined(texts, seq!['\n']), by).filter(|t: Text| t.len() > 0).map_values(
            |t: Text| Value::Str(t),
        ),
    )
}

/// `makemv`: "`split` by `delim`, without the empty values. `tokenizer`, `allowempty`
/// and `setsv` are a box" (`commands.toml`). A field that is not there stays so; one
/// that leaves no value is there with none (Splunk: `isnull` of it is false). A list of
/// several values is read as one text with what the command that made it put between them:
/// a line feed, but for one of `stats` and of an earlier `makemv`, which is a box
/// (`makemv.joined`; Splunk: `stats values(x)` then `makemv x` splits by blanks).
pub(in crate::spl) open spec fn makemv_command(
    s: Searched,
    of: plain::Stage,
    makemv: plain::Makemv,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let by = match makemv.by {
        Some(t) => t@,
        None => " "@,
    };
    match makemv.field {
        Some(name) if !makemv.joined && options_in(of, seq!["delim"@]) && by.len() > 0 && writable(
            before.cols,
            name@,
        ) => {
            let place = place_of(before.cols, name@);
            &&& after.cols == Layout {
                known: before.cols.known.insert(
                    name@,
                    Column { kind: Kind::Text, list: true, evaluated: false },
                ),
                ..before.cols
            }
            &&& each_row(
                before,
                after,
                |row: Record|
                    if at(row, place) is Missing {
                        row
                    } else {
                        put(row, place, split_values(at(row, place), by))
                    },
            )
        },
        _ => boxed(before, after),
    }
}

/// A row after `nomv` of a column: the values of a list with a line feed between them,
/// a list of none being the empty text (Splunk: "makemv: no value nomv"); one value as
/// it is (Splunk: `nomv` of 5 is the number 5).
pub open spec fn nomv_row(place: Text, row: Record) -> Record {
    let v = at(row, place);
    if v is List {
        put(
            row,
            place,
            Value::Str(
                joined(
                    texts_held(v).map_values(
                        |t: Option<Text>|
                            match t {
                                Some(t) => t,
                                None => Seq::empty(),
                            },
                    ),
                    seq!['\n'],
                ),
            ),
        )
    } else {
        row
    }
}

/// `nomv`: "the values with a line feed between them" (`commands.toml`), of a list
/// that `eval` made (`table::Column::evaluated`); of another, what the command that
/// made it says, which is a box (Splunk: of a list that `makemv delim=","` made, `x,y`;
/// of `stats values`, `1 2`).
pub(in crate::spl) open spec fn nomv_command(
    s: Searched,
    of: plain::Stage,
    field_name: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match field_name {
        Some(name) if of.options@.len() == 0 && writable(before.cols, name@) && (known_of(
            before.cols,
            name@,
        ).evaluated || !known_of(before.cols, name@).list) => {
            let place = place_of(before.cols, name@);
            let was = known_of(before.cols, name@);
            &&& after.cols == Layout {
                known: before.cols.known.insert(
                    name@,
                    Column {
                        kind: if was.list {
                            Kind::Text
                        } else {
                            was.kind
                        },
                        list: false,
                        ..was
                    },
                ),
                ..before.cols
            }
            &&& each_row(before, after, |row: Record| nomv_row(place, row))
        },
        _ => boxed(before, after),
    }
}

/// What a row without the field holds there after `mvexpand`: an empty text where the results have
/// the field as a column (`has_column`), and else no value (Splunk 10.6.1, cases "mvexpand: a
/// field in quotes", "two fields, one that no row has a value in"). `_time` never holds an empty
/// text: a row without it still has no value after.
///
/// Splunk takes the rows a batch at a time, and those of the batches before the first value have
/// none: with one value at row 30,000 of 230,086 events, the rows up to 29,297 had no value and
/// all after them an empty text. All rows are one batch here, as they are where they are few.
pub open spec fn expanded_missing(some: bool, place: Text) -> Value {
    if place != "_time"@ && some {
        Value::Str(Seq::empty())
    } else {
        Value::Missing
    }
}

/// The rows `mvexpand` makes of one: one for each value, the first `most` of them where
/// it is not 0; the row as it is where it lacks the field, with an empty text where `some` other
/// has it; and none where the field holds a list of no value.
pub open spec fn expanded(some: bool, place: Text, most: nat, row: Record) -> Seq<Record> {
    let v = at(row, place);
    if v is Missing {
        seq![put(row, place, expanded_missing(some, place))]
    } else {
        let items = listed(v);
        let items = if most == 0 || items.len() <= most {
            items
        } else {
            items.take(most as int)
        };
        items.map_values(|x: Value| put(row, place, x))
    }
}

/// The rows `mvexpand` makes of all, one row's after another's.
pub open spec fn all_expanded(some: bool, rows: Seq<Record>, place: Text, most: nat) -> Seq<
    Record,
> {
    rows.map_values(|row: Record| expanded(some, place, most, row)).flatten()
}

/// What is known of a column after `mvexpand`: one value, and an empty text is no number.
pub open spec fn expanded_column(was: Column) -> Column {
    Column {
        kind: if was.kind is Num {
            Kind::Text
        } else {
            was.kind
        },
        list: false,
        ..was
    }
}

/// `mvexpand`: "`expand`; a row without the field stays" (`commands.toml`). `limit=`
/// takes the first values, every one for 0.
pub(in crate::spl) open spec fn mvexpand_command(
    s: Searched,
    of: plain::Stage,
    field_name: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let most = match option(of, "limit"@) {
        Some(t) => whole(t),
        None => Some(0),
    };
    match (field_name, most) {
        (Some(name), Some(most)) if options_in(of, seq!["limit"@]) => {
            let place = place_of(before.cols, name@);
            let was = known_of(before.cols, name@);
            &&& after.cols == if before.cols.known.contains_key(name@) {
                Layout {
                    known: before.cols.known.insert(name@, expanded_column(was)),
                    ..before.cols
                }
            } else {
                before.cols
            }
            &&& same_rows(
                after.cols,
                after.rows,
                all_expanded(
                    has_column(s, of, "mvexpand"@, before.rows, place, name@),
                    before.rows,
                    place,
                    most,
                ),
            )
        },
        _ => boxed(before, after),
    }
}

// ---- convert
/// One function of `convert`: what it is, the field it reads, and the field it writes.
pub ghost struct Converted {
    /// Whether the function is `ctime`; else it is `num`.
    pub ctime: bool,
    /// The field that the function reads.
    pub from: Text,
    /// The field that it writes: the one behind `as`, else the one it reads.
    pub to: Text,
}

/// The functions of a `convert`, from the words after it: each `ctime(x)` or `num(x)`,
/// with `as y` after it where it writes another field. None where a word is of another
/// shape, a function is another, or a name has a `*`.
pub(in crate::spl) open spec fn conversions(words: Seq<plain::Word>) -> Option<Seq<Converted>>
    decreases words.len(),
{
    if words.len() == 0 {
        Some(Seq::empty())
    } else {
        match words[0].kind {
            plain::WordKind::Call(Some((f, x))) if (f@ == "ctime"@ || f@ == "num"@) && !starred(
                x@,
            ) => {
                let named = words.len() >= 3 && words[1].kind is Name && words[1].name@ == "as"@
                    && words[2].kind is Name && !starred(words[2].name@);
                let rest = if named {
                    words.skip(3)
                } else {
                    words.skip(1)
                };
                match conversions(rest) {
                    Some(more) => Some(
                        seq![
                            Converted {
                                ctime: f@ == "ctime"@,
                                from: x@,
                                to: if named {
                                    words[2].name@
                                } else {
                                    x@
                                },
                            },
                        ] + more,
                    ),
                    None => None,
                }
            },
            _ => None,
        }
    }
}

/// The format of `ctime`: `timeformat=`, or "`%m/%d/%Y %H:%M:%S`" (page "convert").
pub(in crate::spl) open spec fn time_format(of: plain::Stage) -> Text {
    match option(of, "timeformat"@) {
        Some(t) => t,
        None => "%m/%d/%Y %H:%M:%S"@,
    }
}

/// What `num` gives of a text: the number it starts with, as it is written there; none
/// where it starts with none. Splunk: `convert num(v)` of `5 a` is 5, of `+5`, `010` and
/// ` 7` themselves, of `a` and `,` nothing.
pub open spec fn number_text(x: Value) -> Option<Value> {
    match text_of(x) {
        Some(t) => match number_start(t) {
            Some(n) => Some(Value::Str(t.take(blanks(t) + n.len() as int))),
            None => None,
        },
        None => None,
    }
}

/// What one function of `convert` gives of a value: `ctime` its time as a text in the
/// user's zone, `num` the number each value starts with (Splunk: of 1, a, 3 it is 1,
/// 3); nothing where it is none. None where it is a box: `ctime` of a time with a
/// fraction of a second, which Splunk writes after the seconds (`00:00:01.5`).
pub open spec fn convert_value(on: On, c: Converted, format: Text, v: Value) -> Option<Value> {
    let made = Made { v, ty: Ty::Field };
    if c.ctime {
        match instant(made) {
            Some(Some(at)) if at % 1_000_000_000 != 0 => None,
            _ => match dated(on, made, format) {
                Some(m) => Some(m.v),
                None => None,
            },
        }
    } else {
        let items = listed(one(v)).filter(|x: Value| number_text(x) is Some).map_values(
            |x: Value| number_text(x)->0,
        );
        Some(gathered(items))
    }
}

/// A row after the first `n` functions of a `convert`, or none where one is a box. A
/// function that gives nothing takes the field away (`commands.toml`: "`num("abc")` →
/// no field").
pub open spec fn converted(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    n: nat,
    row: Record,
) -> Option<Record>
    decreases n,
{
    if n == 0 || n > cs.len() {
        Some(row)
    } else {
        match converted(s, cols, cs, format, (n - 1) as nat, row) {
            Some(row) => {
                let c = cs[n - 1];
                let on = on_row(s, cols, row);
                match convert_value(on, c, format, field(on, c.from)) {
                    Some(v) => Some(put(row, place_of(cols, c.to), v)),
                    None => None,
                }
            },
            None => None,
        }
    }
}

/// What is known after `convert`: each field it writes holds a text (`ctime`), the
/// texts of numbers (`num`), or what it held.
pub open spec fn converted_layout(cols: Layout, cs: Seq<Converted>, n: nat) -> Layout
    decreases n,
{
    if n == 0 || n > cs.len() {
        cols
    } else {
        let before = converted_layout(cols, cs, (n - 1) as nat);
        let c = cs[n - 1];
        let was = known_of(before, c.to);
        Layout {
            known: before.known.insert(
                c.to,
                Column {
                    kind: if c.ctime && c.from != c.to {
                        Kind::Str
                    } else {
                        Kind::Text
                    },
                    list: !c.ctime || c.from == c.to && was.list,
                    evaluated: c.from == c.to && was.evaluated,
                },
            ),
            ..before
        }
    }
}

/// Whether no field is read twice. Splunk refuses one that is, "specified multiple times".
pub open spec fn read_once(cs: Seq<Converted>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < cs.len() ==> (#[trigger] cs[i]).from != (#[trigger] cs[j]).from
}

/// Whether what `convert` makes of a row, and of each before it, is said. After a time with
/// a fraction of a second, Splunk writes one with every later time too (`00:00:07.0`).
pub open spec fn said_up_to(
    s: Searched,
    cols: Layout,
    cs: Seq<Converted>,
    format: Text,
    rows: Seq<Record>,
    i: int,
) -> bool {
    forall|j: int|
        0 <= j <= i < rows.len() ==> converted(
            s,
            cols,
            cs,
            format,
            cs.len(),
            #[trigger] rows[j],
        ) is Some
}

/// `convert`: "`ctime` and `num`; the others are a box" (`commands.toml`).
pub(in crate::spl) open spec fn convert_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let format = time_format(of);
    match conversions(words@) {
        Some(cs) if cs.len() > 0 && options_in(of, seq!["timeformat"@]) && read_once(cs) && forall|
            i: int,
        |
            0 <= i < cs.len() ==> writable(before.cols, (#[trigger] cs[i]).to) => {
            &&& after.cols == converted_layout(before.cols, cs, cs.len())
            &&& after.rows.len() == before.rows.len()
            &&& forall|i: int|
                0 <= i < before.rows.len() && said_up_to(s, before.cols, cs, format, before.rows, i)
                    ==> same_row(
                    after.cols,
                    after.rows[i],
                    converted(s, before.cols, cs, format, cs.len(), #[trigger] before.rows[i])->0,
                )
        },
        _ => boxed(before, after),
    }
}

// ---- strcat
/// What a word of `strcat` puts: the text of a field, `""` where it is not there
/// (`commands.toml`), or a text in quotes. None for a word of another kind.
pub(in crate::spl) open spec fn strcat_part(
    s: Searched,
    cols: Layout,
    row: Record,
    w: plain::Word,
) -> Option<Text> {
    match w.kind {
        plain::WordKind::Name => match text_of(field_of(s, cols, row, w.name@)) {
            Some(t) => Some(t),
            None => Some(Seq::empty()),
        },
        plain::WordKind::Quoted => Some(w.name@),
        _ => None,
    }
}

/// The text of the first `n` words of `strcat`.
pub(in crate::spl) open spec fn strcat_text(
    s: Searched,
    cols: Layout,
    row: Record,
    words: Seq<plain::Word>,
    n: nat,
) -> Text
    decreases n,
{
    if n == 0 || n > words.len() {
        Seq::empty()
    } else {
        strcat_text(s, cols, row, words, (n - 1) as nat) + match strcat_part(
            s,
            cols,
            row,
            words[n - 1],
        ) {
            Some(t) => t,
            None => Seq::empty(),
        }
    }
}

/// Whether the words of `strcat` are read: two names or texts or more, then the name
/// of the field it writes (Splunk: `strcat a s` gives nothing). An empty text is no
/// form it takes (Splunk: `strcat _time "" s` gives nothing).
pub(in crate::spl) open spec fn strcat_said(cols: Layout, words: Seq<plain::Word>) -> bool {
    &&& words.len() >= 3
    &&& words.last().kind is Name && writable(cols, words.last().name@)
    &&& forall|i: int|
        0 <= i < words.len() - 1 ==> ((#[trigger] words[i]).kind is Name || words[i].kind is Quoted
            && words[i].name@.len() > 0)
}

/// Whether a field that `strcat` reads holds several values in a row: then what it puts
/// is not said (Splunk: `strcat a "-" b s` of a list x, y puts `x\ny-5`).
pub(in crate::spl) open spec fn strcat_many(
    s: Searched,
    cols: Layout,
    row: Record,
    words: Seq<plain::Word>,
) -> bool {
    exists|i: int|
        0 <= i < words.len() && (#[trigger] words[i]).kind is Name && listed(
            one(field_of(s, cols, row, words[i].name@)),
        ).len() != 1 && !(field_of(s, cols, row, words[i].name@) is Missing)
}

/// Whether a field that `strcat` reads is not there.
pub(in crate::spl) open spec fn strcat_lacks(
    s: Searched,
    cols: Layout,
    row: Record,
    words: Seq<plain::Word>,
) -> bool {
    exists|i: int|
        0 <= i < words.len() && (#[trigger] words[i]).kind is Name && field_of(
            s,
            cols,
            row,
            words[i].name@,
        ) is Missing
}

/// `strcat`: "`concat`, with `""` for a field that is not there" (`commands.toml`);
/// with `allrequired=t`, nothing where one is not there (Splunk: `strcat allrequired=t a
/// m s` gives no `s`).
pub(in crate::spl) open spec fn strcat_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let w = words@;
    if options_in(of, seq!["allrequired"@]) && option_flag(of, "allrequired"@) && strcat_said(
        before.cols,
        w,
    ) {
        let target = w.last().name@;
        let parts = w.drop_last();
        let place = place_of(before.cols, target);
        let all = option_says(of, "allrequired"@);
        &&& after.cols == Layout {
            known: before.cols.known.insert(
                target,
                Column { kind: Kind::Str, list: false, evaluated: false },
            ),
            ..before.cols
        }
        &&& each_may(
            before,
            after,
            |row: Record, out: Record|
                if strcat_many(s, before.cols, row, parts) {
                    alike_but(after.cols, out, row, seq![place])
                } else {
                    same_row(
                        after.cols,
                        out,
                        put(
                            row,
                            place,
                            if all && strcat_lacks(s, before.cols, row, parts) {
                                Value::Missing
                            } else {
                                Value::Str(strcat_text(s, before.cols, row, parts, parts.len()))
                            },
                        ),
                    )
                },
        )
    } else {
        boxed(before, after)
    }
}

// ---- spath
/// `spath`: a box (`commands.toml`): "a column for each path of the JSON, whose names
/// the search does not say".
pub(in crate::spl) open spec fn spath_command(
    s: Searched,
    of: plain::Stage,
    path: Option<String>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    boxed(before, after)
}

// ---- Where Splunk fails the search
/// Whether a stage of these commands is a box: what its command says of no table but
/// that it may be any.
pub(in crate::spl) open spec fn boxes(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
) -> bool {
    forall|after: Flow| #[trigger]
        super::a_table(after) ==> super::command(s, of, first, before, after)
}

/// Whether Splunk may fail a subsearch somewhere in a condition of `search`. Splunk: the
/// search fails with `[… | nosuchcmd]` in it; without the file of `[| inputlookup …]` it
/// says so, and goes on as if the subsearch gave no row.
pub(in crate::spl) open spec fn terms_stop(s: Searched, of: plain::Asked) -> bool
    decreases of, 0nat,
{
    match of.asks {
        plain::Asks::All(parts) => exists|i: int|
            0 <= i < parts@.len() && terms_stop(s, #[trigger] parts@[i]),
        plain::Asks::Any(parts) => exists|i: int|
            0 <= i < parts@.len() && terms_stop(s, #[trigger] parts@[i]),
        plain::Asks::Not(part) => terms_stop(s, *part),
        plain::Asks::Rows(Some(p), _) => super::pipeline_stops(s, p),
        plain::Asks::Rows(None, _) => true,
        _ => false,
    }
}

/// Whether Splunk may fail the search at one of these commands, where the table before
/// it is `before`: at a form that is a box; where its check refuses an expression of
/// `where` or `eval`; at a `search` that begins the search with a window that Splunk refuses
/// ([`window_refused`]); where it may fail a subsearch of one ([`terms_stop`]); and at
/// `require` without rows ("`require` fails a search that has
/// no rows", `commands.toml`).
pub(in crate::spl) open spec fn stops(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
) -> bool
    decreases of, 0nat,
{
    ||| boxes(s, of, first, before)
    ||| of.name@ == "require"@ && of.does is Unread && before.rows.len() == 0
    ||| first && (of.does matches plain::Does::Search(Some(search)) && window_refused(
        s,
        search,
        false,
    ))
    ||| of.does matches plain::Does::Search(Some(search)) && (search.terms matches Some(terms)
        && terms_stop(s, terms))
}

} // verus!
