//! What the commands that bring rows from elsewhere give: `append`, `join`,
//! `multisearch`, `lookup`, `inputlookup`, `makeresults`, the commands that write the
//! rows somewhere, and what a subsearch gives a condition of `search`.
//!
//! Each command is a relation between the table before it and the table after it
//! ([`super::command`]); one with a subsearch is given its table by the dispatcher
//! ([`super::ran`]). A form of a command that this file does not say is a box:
//! [`boxed`](super::boxed), and [`stops`] holds of it. "Splunk:" quotes what Splunk
//! Enterprise 10.6.1 answered (#5244, T5c of the SPL plan; the cases are in
//! [`checks::joined`](super::checks::joined)).
//!
//! # Tables put together
//!
//! Where a table is made of several ([`mixed_cols`]), it has the columns of each, and
//! `_time` and `_indextime` stay the event's own only where they are in each of them:
//! else they are columns, a time being its seconds. What is known of a column is any
//! [`Column`](super::super::super::table::Column) that all its values keep to
//! ([`honest`]).
//!
//! # What this leaves out
//!
//! - That a lookup file is there, and has the columns that are asked of it, is a premise:
//!   without them Splunk fails the search ([`stops`]). A name that does not end in `.csv`
//!   is a definition's, which "says how it matches in transforms.conf" (profile,
//!   `[[open]] lookup`): a box.
//! - `inputlookup` gives every column of its file. A row here may lack one that the
//!   search never names (`plain::Inputlookup::columns`), since only the file has its name.
//! - A subsearch that runs longer than Splunk lets it is cut short there; here it ends.
//! - Which rows `multisearch` and a streaming `append` give first where one of its searches has set, cut or taken
//!   away `_time`, or where two events have one time, is Splunk's.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::super::super::table::{Clock, Column};
#[cfg(verus_keep_ghost)]
use super::super::terms::{later_holds, text_of, to_second};
#[cfg(verus_keep_ghost)]
use super::super::{Layout, column_of, is_arrival, known_of, may_have, place_of};
#[cfg(verus_keep_ghost)]
use super::rows::{
    alike_but, at, boxes, field_of, flag, gathered, internal, newest_first, option, option_flag,
    option_says, options_in, same_row, same_rows, shown, starred, whole, writable,
};
#[cfg(verus_keep_ghost)]
use super::statistics::{binned, honest, like, values_of, written_over};
#[cfg(verus_keep_ghost)]
use super::{Flow, Searched, boxed, on_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ends, fold, joined};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use vstd::prelude::*;

verus! {

// ---- Tables put together
/// Whether some of the tables a table is made of know a column.
pub open spec fn some_knows(parts: Seq<Layout>, name: Text) -> bool {
    exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).known.contains_key(name)
}

/// Whether a column holds a text that something made in every table that may have it.
pub open spec fn text_in_all(parts: Seq<Layout>, name: Text) -> bool {
    forall|i: int|
        0 <= i < parts.len() && may_have(#[trigger] parts[i], name) ==> known_of(
            parts[i],
            name,
        ).kind is Str
}

/// Whether `eval` made a column in some table.
pub open spec fn made_in_some(parts: Seq<Layout>, name: Text) -> bool {
    exists|i: int| 0 <= i < parts.len() && known_of(#[trigger] parts[i], name).evaluated
}

/// What is known of a table that has the rows of several.
pub open spec fn mixed_cols(parts: Seq<Layout>, after: Flow) -> bool {
    let cols = after.cols;
    let some_own = exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).clock is Own;
    let some_arrival = exists|i: int|
        0 <= i < parts.len() && is_arrival(#[trigger] parts[i], "_indextime"@);
    &&& parts.len() > 0 && cols.elements == parts[0].elements
    &&& cols.closed <==> forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).closed
    &&& cols.clock is Own <==> forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i]).clock is Own
    &&& cols.clock is Gone <==> forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i]).clock is Gone
    &&& cols.arrival <==> forall|i: int|
        0 <= i < parts.len() ==> is_arrival(#[trigger] parts[i], "_indextime"@)
    &&& forall|name: Text| #[trigger]
        cols.known.contains_key(name) <==> (some_knows(parts, name) || name == "_time"@ && some_own
            && cols.clock is Column || name == "_indextime"@ && some_arrival && !cols.arrival)
    &&& forall|name: Text| #[trigger]
        cols.known.contains_key(name) ==> honest(
            cols.known[name],
            text_in_all(parts, name),
            made_in_some(parts, name),
            after.rows,
            column_of(name),
        )
}

/// Whether a field is the same in two rows, of tables with different columns: a time is
/// its seconds.
pub open spec fn same_field(
    from: Layout,
    was: Record,
    to: Layout,
    row: Record,
    name: Text,
) -> bool {
    let (old, new) = (at(was, place_of(from, name)), at(row, place_of(to, name)));
    new == old || !(old is Missing) && like(new, old)
}

/// Whether a row is one of a table with other columns: the same fields, `_time` and
/// `_indextime` wherever each table has them.
pub open spec fn same_fields(from: Layout, was: Record, to: Layout, row: Record) -> bool {
    let clocks = seq![column_of("_time"@), column_of("_indextime"@)];
    &&& shown(row).filter(|c: (Text, Value)| !clocks.contains(c.0)) == shown(was).filter(
        |c: (Text, Value)| !clocks.contains(c.0),
    )
    &&& same_field(from, was, to, row, "_time"@)
    &&& same_field(from, was, to, row, "_indextime"@)
}

/// The most rows of a subsearch that `append` and `join` take: Splunk: `append` of 60000
/// after one row counts 50001 (`limits.conf`, `maxresultrows`).
pub open spec fn most_rows() -> int {
    50000
}

/// The rows that `append` and `join` take of a subsearch.
pub open spec fn taken_rows(sub: Flow) -> Seq<Record> {
    if sub.rows.len() > most_rows() {
        sub.rows.take(most_rows())
    } else {
        sub.rows
    }
}

// ---- append
/// Whether each stage of a pipeline leaves `_time` whole: none is a `bin` of it.
pub(in crate::spl) open spec fn whole_times(stages: Seq<plain::Stage>, n: int) -> bool {
    forall|i: int|
        0 <= i < n && i < stages.len() ==> !((#[trigger] stages[i]).does matches plain::Does::Bin(
            words,
        ) && (binned(stages[i], words@) matches Some(b) ==> b.1 == "_time"@))
}

/// `append` where all before it, and all of its subsearch, only stream events
/// ([`all_stream`](super::all_stream)): Splunk runs both as one search over the events, so
/// the rows run newest first through both, as many as there are. Splunk: over events 1 to
/// 7, `h=a | append [search h!=a] | head 3` gives 7, 6, 5, where h=a has 6, 3, 1; and with
/// 60000 events in the subsearch all are counted. `timed` says that `_time` is whole in
/// both: `bin` cuts it, and the order is still that of the events.
pub(in crate::spl) open spec fn append_streams(
    timed: bool,
    sub: Flow,
    before: Flow,
    after: Flow,
) -> bool {
    let both = seq![before, sub];
    &&& mixed_cols(seq![before.cols, sub.cols], after)
    &&& timed && after.cols.clock is Own ==> newest_first(after.rows)
    &&& exists|whence: Seq<(int, int)>| #[trigger] woven(both, after.cols, after.rows, whence)
}

/// `append` in every other search ([`append_streams`]): "a `union` with the subsearch's first 50000 rows" (`commands.toml`), behind
/// the others and in their order. Its options are boxes, and so is one at the start: "The
/// 'append' command cannot be the first command in a search".
pub(in crate::spl) open spec fn append_command(
    s: Searched,
    of: plain::Stage,
    pipeline: Option<plain::Pipeline>,
    sub: Flow,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let more = taken_rows(sub);
    let n = before.rows.len();
    if pipeline is None || first || of.options@.len() > 0 {
        boxed(before, after)
    } else {
        &&& mixed_cols(seq![before.cols, sub.cols], after)
        &&& after.rows.len() == n + more.len()
        &&& forall|i: int|
            0 <= i < after.rows.len() ==> if i < n {
                same_fields(before.cols, before.rows[i], after.cols, #[trigger] after.rows[i])
            } else {
                same_fields(sub.cols, more[i - n], after.cols, after.rows[i])
            }
    }
}

// ---- multisearch
/// Whether a stage may stand in a search of `multisearch`. Splunk: "'multisearch'
/// subsearches can contain only streaming commands"; `table`, `fillnull` without names,
/// `sort`, `dedup`, `head`, `stats`, `eventstats`, `streamstats`, `append`, `join`, `bin`
/// without a span, `noop` and `require` are refused.
pub(in crate::spl) open spec fn streams(of: plain::Stage) -> bool {
    match of.does {
        plain::Does::Search(_)
        | plain::Does::Where(_)
        | plain::Does::Eval(_)
        | plain::Does::Rename(_)
        | plain::Does::Regex(_)
        | plain::Does::Rex(_)
        | plain::Does::Makemv(_)
        | plain::Does::Nomv(_)
        | plain::Does::Mvexpand(_)
        | plain::Does::Strcat(_)
        | plain::Does::Convert(_)
        | plain::Does::Spath(_)
        | plain::Does::Lookup(_) => true,
        plain::Does::Columns(_) => of.name@ == "fields"@,
        plain::Does::Fill(names) => names matches Some(names) && names@.len() > 0,
        plain::Does::Bin(_) => option(of, "span"@) is Some,
        plain::Does::Unread => of.name@ == "fieldformat"@ || of.name@ == "highlight"@,
        _ => false,
    }
}

/// Whether a search may stand in `multisearch`: it begins with `search`, and each stage
/// [`streams`].
pub(in crate::spl) open spec fn streaming(of: Option<plain::Pipeline>) -> bool {
    of matches Some(p) && p.stages@.len() > 0 && p.stages@[0].does is Search && forall|i: int|
        0 <= i < p.stages@.len() ==> streams(#[trigger] p.stages@[i])
}

/// Whether rows are those of several tables, each once and each table's in its order.
/// `whence` says of each the table and the place in it.
pub open spec fn woven(
    subs: Seq<Flow>,
    cols: Layout,
    rows: Seq<Record>,
    whence: Seq<(int, int)>,
) -> bool {
    &&& whence.len() == rows.len() && whence.no_duplicates()
    &&& forall|k: int|
        0 <= k < whence.len() ==> {
            let (j, i) = #[trigger] whence[k];
            &&& 0 <= j < subs.len() && 0 <= i < subs[j].rows.len()
            &&& same_fields(subs[j].cols, subs[j].rows[i], cols, rows[k])
        }
    &&& forall|j: int, i: int|
        0 <= j < subs.len() && 0 <= i < subs[j].rows.len() ==> #[trigger] whence.contains((j, i))
    &&& forall|k: int, l: int|
        0 <= k < l < whence.len() && (#[trigger] whence[k]).0 == (#[trigger] whence[l]).0
            ==> whence[k].1 < whence[l].1
}

/// `multisearch`: "a `union` of its searches" (`commands.toml`), of two or more, at the
/// start. Where `_time` is the events' own in each, and no `bin` cuts it, the rows run newest
/// first through all of them. Further down it is a box.
pub(in crate::spl) open spec fn multisearch_command(
    s: Searched,
    of: plain::Stage,
    parts: Option<Vec<Option<plain::Pipeline>>>,
    subs: Seq<Flow>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match parts {
        Some(parts) if first && of.options@.len() == 0 && parts@.len() >= 2 && forall|i: int|
            0 <= i < parts@.len() ==> streaming(#[trigger] parts@[i]) => {
            &&& mixed_cols(subs.map_values(|f: Flow| f.cols), after)
            &&& after.cols.clock is Own && (forall|i: int|
                0 <= i < parts@.len() ==> ((#[trigger] parts@[i]) matches Some(p) ==> whole_times(
                    p.stages@,
                    p.stages@.len() as int,
                ))) ==> newest_first(after.rows)
            &&& exists|whence: Seq<(int, int)>| #[trigger]
                woven(subs, after.cols, after.rows, whence)
        },
        _ => boxed(before, after),
    }
}

// ---- join
/// What a `join` is asked.
pub ghost struct Joining {
    /// Whether a row without a partner stays: `type=left` and `type=outer`.
    pub left: bool,
    /// How many partners a row has at most; 0 is all.
    pub most: nat,
    /// Whether the subsearch's values replace those of the row.
    pub over: bool,
}

/// What a `join` is asked, where that is said. Splunk: `type` is read in any case, of
/// `right` "Invalid join type", and `max` is "a non-negative integer". `usetime`, `left`,
/// `right` and `where` are boxes.
pub(in crate::spl) open spec fn joining(of: plain::Stage) -> Option<Joining> {
    let kind = match option(of, "type"@) {
        Some(t) => fold(Case::Ascii, t),
        None => "inner"@,
    };
    let most = match option(of, "max"@) {
        Some(t) => whole(t),
        None => Some(1),
    };
    if options_in(of, seq!["type"@, "max"@, "overwrite"@]) && option_flag(of, "overwrite"@) && (kind
        == "inner"@ || kind == "left"@ || kind == "outer"@) && most is Some {
        Some(
            Joining {
                left: kind != "inner"@,
                most: most->0,
                over: option(of, "overwrite"@) is None || option_says(of, "overwrite"@),
            },
        )
    } else {
        None
    }
}

/// A field as one text: of several values, a line feed between them. Splunk: `join` on a
/// list finds the list of the same values in the same order, and both come out as `a`, a
/// line feed and `b`.
pub open spec fn flat(v: Value) -> Option<Text> {
    if v is Missing {
        None
    } else if v is List {
        if exists|i: int| 0 <= i < listed(v).len() && text_of(#[trigger] listed(v)[i]) is None {
            None
        } else {
            Some(joined(listed(v).map_values(|x: Value| text_of(x)->0), "\n"@))
        }
    } else {
        text_of(v)
    }
}

/// The key of a row by one field: "a missing key is equal to a missing one and to `""`;
/// keys are compared in exact case" (`commands.toml`). Splunk: 10, 010 and 10.0 are three.
pub open spec fn join_key(v: Value) -> Text {
    match flat(v) {
        Some(t) => t,
        None => Seq::empty(),
    }
}

/// Whether two rows are partners.
pub open spec fn partners(
    s: Searched,
    left: Layout,
    right: Layout,
    fields: Seq<Text>,
    a: Record,
    b: Record,
) -> bool {
    forall|i: int|
        0 <= i < fields.len() ==> join_key(field_of(s, left, a, #[trigger] fields[i])) == join_key(
            field_of(s, right, b, fields[i]),
        )
}

/// The partners of a row that `join` takes: the first `most`, all for 0.
pub open spec fn partners_of(
    s: Searched,
    left: Layout,
    sub: Flow,
    fields: Seq<Text>,
    most: nat,
    a: Record,
) -> Seq<Record> {
    super::rows::first_rows(
        taken_rows(sub).filter(|b: Record| partners(s, left, sub.cols, fields, a, b)),
        most,
    )
}

/// Whether a field of a joined row is what it should be. "The subsearch's columns replace
/// those of the same name" where they have a value, and its values come as one text each
/// ([`flat`]); with `overwrite=f` the row's own value stays where it has one. A field
/// whose name begins with `_` is never the subsearch's (Splunk: `_time`, `_raw`,
/// `_indextime` and a `_x` that `eval` set). A key that is a list is one text too, where the
/// subsearch's replaces it, and with `overwrite=f` the list it was.
pub open spec fn joined_field(
    s: Searched,
    left: Layout,
    right: Layout,
    fields: Seq<Text>,
    over: bool,
    a: Record,
    b: Record,
    name: Text,
    v: Value,
) -> bool {
    let (mine, other) = (field_of(s, left, a, name), field_of(s, right, b, name));
    let from_sub = !internal(name) && !(other is Missing) && (over || mine is Missing);
    if from_sub {
        flat(other) is Some ==> like(v, Value::Str(flat(other)->0))
    } else {
        v == mine
    }
}

/// Whether a row is a row of the table with a partner.
pub open spec fn joined_row(
    s: Searched,
    left: Layout,
    right: Layout,
    fields: Seq<Text>,
    over: bool,
    a: Record,
    b: Record,
    to: Layout,
    row: Record,
) -> bool {
    &&& to.clock is Own ==> at(row, "$time"@) == at(a, "$time"@)
    &&& same_field(left, a, to, row, "_indextime"@)
    &&& forall|name: Text|
        name != "_time"@ && name != "_indextime"@ || name == "_time"@ && !(to.clock is Own)
            ==> joined_field(
            s,
            left,
            right,
            fields,
            over,
            a,
            b,
            name,
            #[trigger] at(row, column_of(name)),
        )
}

/// The place in a joined table of the `i`th partner of a row: after those of the rows
/// before it. A row without a partner has one place with `left`, and none without.
pub open spec fn join_start(
    s: Searched,
    before: Flow,
    sub: Flow,
    fields: Seq<Text>,
    how: Joining,
    n: int,
) -> int
    decreases n,
{
    if n <= 0 || n > before.rows.len() {
        0
    } else {
        join_start(s, before, sub, fields, how, n - 1) + join_many(
            partners_of(s, before.cols, sub, fields, how.most, before.rows[n - 1]).len(),
            how.left,
        )
    }
}

/// How many rows a row with so many partners becomes.
pub open spec fn join_many(partners: nat, left: bool) -> nat {
    if partners == 0 && left {
        1
    } else {
        partners
    }
}

/// What is known of a joined table: the columns of the first, and those of the subsearch
/// that do not begin with `_`.
pub open spec fn joined_cols(left: Layout, right: Layout, after: Flow) -> bool {
    let cols = after.cols;
    let both = seq![left, right];
    &&& cols == (Layout {
        known: cols.known,
        closed: left.closed && right.closed,
        arrival: is_arrival(left, "_indextime"@),
        ..left
    })
    &&& forall|name: Text| #[trigger]
        cols.known.contains_key(name) <==> (left.known.contains_key(name) || !internal(name)
            && right.known.contains_key(name))
    &&& forall|name: Text| #[trigger]
        cols.known.contains_key(name) ==> honest(
            cols.known[name],
            text_in_all(both, name),
            made_in_some(both, name),
            after.rows,
            column_of(name),
        )
}

/// `join`: "a `join` with the first row, or the first `max`, of each key"
/// (`commands.toml`), in the order of the rows, and for each in that of its partners.
/// Without field names ("Without field names, a box"), with one twice ("should not be
/// specified more than once"), with a `*` in one, and at the start of a search, it is a
/// box.
pub(in crate::spl) open spec fn join_command(
    s: Searched,
    of: plain::Stage,
    pipeline: Option<plain::Pipeline>,
    fields: Vec<String>,
    sub: Flow,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    let fields = super::rows::texts_of(fields@);
    match joining(of) {
        Some(how) if pipeline is Some && !first && fields.len() > 0 && super::statistics::keys_said(
            fields,
        ) => {
            &&& joined_cols(before.cols, sub.cols, after)
            &&& after.rows.len() == join_start(
                s,
                before,
                sub,
                fields,
                how,
                before.rows.len() as int,
            )
            &&& forall|n: int, k: int|
                0 <= n < before.rows.len() ==> {
                    let a = before.rows[n];
                    let found = partners_of(s, before.cols, sub, fields, how.most, a);
                    let row = after.rows[#[trigger] join_place(s, before, sub, fields, how, n, k)];
                    if 0 <= k < found.len() {
                        joined_row(
                            s,
                            before.cols,
                            sub.cols,
                            fields,
                            how.over,
                            a,
                            found[k],
                            after.cols,
                            row,
                        )
                    } else {
                        k == 0 && how.left ==> same_fields(before.cols, a, after.cols, row)
                    }
                }
        },
        _ => boxed(before, after),
    }
}

/// The place of the `k`th partner of the `n`th row.
pub open spec fn join_place(
    s: Searched,
    before: Flow,
    sub: Flow,
    fields: Seq<Text>,
    how: Joining,
    n: int,
    k: int,
) -> int {
    join_start(s, before, sub, fields, how, n) + k
}

// ---- lookup
/// Whether a name is that of a lookup file.
pub open spec fn is_file(name: Text) -> bool {
    name.len() > 4 && ends(name, ".csv"@)
}

/// What a row of a lookup file has under a column: an empty cell is no value. Splunk:
/// `lookup` with an empty key finds no row with an empty cell, and `inputlookup` shows no
/// field for one.
pub open spec fn cell(row: Record, name: Text) -> Value {
    let v = at(row, column_of(name));
    if v == Value::Str(Seq::empty()) {
        Value::Missing
    } else {
        v
    }
}

/// The text of the value that a pick has of a field.
pub open spec fn picked_text(v: Value, i: int) -> Option<Text> {
    let items = values_of(v);
    if 0 <= i < items.len() {
        text_of(items[i])
    } else {
        None
    }
}

/// Whether a row of the file matches one value of each key: "A file compares in exact
/// case" (`commands.toml`), text by text. `pick` says which value of each.
pub open spec fn matches_pick(
    row: Record,
    columns: Seq<Text>,
    held: Seq<Value>,
    pick: Seq<int>,
) -> bool {
    forall|j: int|
        0 <= j < columns.len() ==> {
            let c = cell(row, #[trigger] columns[j]);
            !(c is Missing) && text_of(c) == picked_text(held[j], pick[j])
        }
}

/// Every pick of one value of each key, the first key's values the slowest.
pub open spec fn picks_of(held: Seq<Value>) -> Seq<Seq<int>>
    decreases held.len(),
{
    if held.len() == 0 {
        seq![Seq::empty()]
    } else {
        let n = values_of(held.last()).len();
        picks_of(held.drop_last()).map_values(
            |p: Seq<int>| Seq::new(n, |i: int| p.push(i)),
        ).flatten()
    }
}

/// The values of a key, each text once, at the first place it has.
pub open spec fn each_once(v: Value) -> Value {
    let items = values_of(v);
    Value::List(
        Seq::new(items.len(), |i: int| (i, items[i])).filter(
            |p: (int, Value)|
                forall|j: int| 0 <= j < p.0 ==> text_of(#[trigger] items[j]) != text_of(p.1),
        ).map_values(|p: (int, Value)| p.1),
    )
}

/// The keys that a row looks up, by whether it is with `OUTPUTNEW`.
pub open spec fn keys_asked(only_new: bool, held: Seq<Value>) -> Seq<Value> {
    if only_new {
        held.map_values(|v: Value| each_once(v))
    } else {
        held
    }
}

/// The rows of the file that a row finds: for each pick of its keys' values the rows that
/// match, in the file's order, at most 100 in all. Splunk: with k of db1, web1 the rows of
/// db1 come first; of 1500 rows it gives 100.
pub open spec fn found_rows(table: Seq<Record>, columns: Seq<Text>, held: Seq<Value>) -> Seq<
    Record,
> {
    let all = picks_of(held).map_values(
        |p: Seq<int>| table.filter(|row: Record| matches_pick(row, columns, held, p)),
    ).flatten();
    if all.len() > 100 {
        all.take(100)
    } else {
        all
    }
}

/// What the rows found give a field: "each output column as a list" (`commands.toml`), a
/// value as often as it is there, without the empty cells.
pub open spec fn found_values(found: Seq<Record>, name: Text) -> Value {
    gathered(found.map_values(|row: Record| cell(row, name)).filter(|v: Value| !(v is Missing)))
}

/// The columns and the fields of some pairs.
pub(in crate::spl) open spec fn pair(p: (String, String)) -> (Text, Text) {
    (p.0@, p.1@)
}

/// Whether a `lookup` is said: a file, one key at least and one output at least. Without
/// a key Splunk refuses it, and "Without output fields, a box".
pub(in crate::spl) open spec fn lookup_said(cols: Layout, of: plain::Lookup) -> bool {
    &&& of.name matches Some(name) && is_file(name@)
    &&& of.keys@.len() > 0 && of.outputs@.len() > 0
    &&& forall|i: int|
        0 <= i < of.keys@.len() ==> {
            let (column, name) = pair(#[trigger] of.keys@[i]);
            column.len() > 0 && name.len() > 0 && !starred(column) && !starred(name)
        }
    &&& forall|i: int|
        0 <= i < of.outputs@.len() ==> {
            let (column, name) = pair(#[trigger] of.outputs@[i]);
            &&& column.len() > 0 && name.len() > 0 && !starred(column) && !starred(name)
            &&& writable(cols, name)
        }
    &&& forall|i: int, j: int|
        0 <= i < j < of.outputs@.len() ==> pair(#[trigger] of.outputs@[i]).1 != pair(
            #[trigger] of.outputs@[j],
        ).1
}

/// Whether a row is one after a `lookup`. A row that lacks a key, or has a list of no
/// value there, stays as it was; else each output field has what was found, and is taken
/// away where nothing was. `OUTPUTNEW` writes a field only where the row lacks it (Splunk:
/// not over `""`), each field on its own, and a value that its key has twice finds its rows
/// once (Splunk: with k of x, x `OUTPUT` gives 6, 6 and `OUTPUTNEW` 6).
pub(in crate::spl) open spec fn looked_up(
    s: Searched,
    cols: Layout,
    of: plain::Lookup,
    was: Record,
    to: Layout,
    row: Record,
) -> bool {
    let held = of.keys@.map_values(|p: (String, String)| field_of(s, cols, was, pair(p).1));
    let names = of.outputs@.map_values(|p: (String, String)| column_of(pair(p).1));
    if exists|i: int| 0 <= i < held.len() && values_of(#[trigger] held[i]).len() == 0 {
        same_row(to, row, was)
    } else {
        let table = (s.env.references)(of.name->0@);
        let found = found_rows(
            table,
            of.keys@.map_values(|p: (String, String)| pair(p).0),
            keys_asked(of.only_new, held),
        );
        &&& alike_but(to, row, was, names)
        &&& forall|i: int|
            0 <= i < of.outputs@.len() ==> {
                let (column, name) = pair(#[trigger] of.outputs@[i]);
                let old = at(was, column_of(name));
                at(row, column_of(name)) == if of.only_new && !(old is Missing) {
                    old
                } else {
                    one(found_values(found, column))
                }
            }
    }
}

/// `lookup`: "an `apply` that gives each output column as a list" (`commands.toml`), row
/// by row. `local` and `update` say how it runs.
pub(in crate::spl) open spec fn lookup_command(
    s: Searched,
    of: plain::Stage,
    lookup: Option<plain::Lookup>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match lookup {
        Some(asks) if options_in(of, seq!["local"@, "update"@]) && lookup_said(
            before.cols,
            asks,
        ) => {
            &&& written_over(
                before.cols,
                after.cols,
                asks.outputs@.map_values(|p: (String, String)| pair(p).1),
                |name: Text, c: Column|
                    honest(
                        c,
                        false,
                        known_of(before.cols, name).evaluated,
                        after.rows,
                        column_of(name),
                    ),
            )
            &&& after.rows.len() == before.rows.len()
            &&& forall|i: int|
                0 <= i < before.rows.len() ==> looked_up(
                    s,
                    before.cols,
                    asks,
                    #[trigger] before.rows[i],
                    after.cols,
                    after.rows[i],
                )
        },
        _ => boxed(before, after),
    }
}

// ---- inputlookup
/// What is known of the columns of a lookup file before anything is: `_time` is a column
/// like the others, and there may be any.
pub open spec fn file_cols() -> Layout {
    Layout {
        known: Map::empty(),
        closed: false,
        clock: Clock::Column,
        arrival: false,
        elements: Map::empty(),
    }
}

/// Whether the terms after `where` are said: comparisons and lists of values, and `AND`,
/// `OR` and `NOT` of them. Splunk: a word, `TERM(…)` and `earliest=` are no such test there
/// (`where web1` keeps every row): boxes.
pub(in crate::spl) open spec fn terms_said(of: plain::Asked) -> bool
    decreases of,
{
    match of.asks {
        plain::Asks::All(items) => forall|i: int|
            0 <= i < items@.len() ==> terms_said(#[trigger] items@[i]),
        plain::Asks::Any(items) => forall|i: int|
            0 <= i < items@.len() ==> terms_said(#[trigger] items@[i]),
        plain::Asks::Not(inner) => terms_said(*inner),
        plain::Asks::Compare(c) => !c.is_time && c.field is Some && c.sign is Some
            && c.value matches Some(plain::Given::Written(_)),
        plain::Asks::Among(a) => a.field is Some && a.values is Some,
        _ => false,
    }
}

/// Whether the `where` of an `inputlookup` is said, where it has one: Splunk: "The 'WHERE'
/// keyword must be followed by a search clause."
pub(in crate::spl) open spec fn where_said(of: Option<plain::Search>) -> bool {
    match of {
        None => true,
        Some(search) => search.times@.len() == 0 && match search.terms {
            Some(terms) => terms_said(terms),
            None => false,
        },
    }
}

/// Whether `inputlookup` keeps a row of its file: its terms hold of it as those of a
/// later `search` do (Splunk: `where k=web1` keeps WEB1 too, `where v=4.0` keeps 4, and
/// `where NOT v<3` drops a row without v, as it drops every row of a file without the
/// column). An empty cell of a reference is one written without quotes, which is no value.
/// Splunk reads a quoted one (`""`) as an empty text, which is there (`v<3` holds of it):
/// a reference does not tell the two apart.
pub(in crate::spl) open spec fn file_keeps(
    s: Searched,
    of: plain::Inputlookup,
    row: Record,
) -> bool {
    match of.terms {
        Some(search) => search.terms matches Some(terms) ==> later_holds(
            on_row(s, file_cols(), row),
            terms,
        ),
        None => true,
    }
}

/// A row of a lookup file without its empty cells.
pub open spec fn file_row(row: Record) -> Record {
    row.filter(|c: (Text, Value)| c.1 != Value::Str(Seq::empty()))
}

/// Whether a row is a row of the file: every column that the search names is as the file
/// has it, and so is every column the row has.
pub(in crate::spl) open spec fn from_file(names: Seq<String>, was: Record, row: Record) -> bool {
    let cells = shown(file_row(was));
    &&& forall|i: int| 0 <= i < shown(row).len() ==> cells.contains(#[trigger] shown(row)[i])
    &&& forall|i: int|
        0 <= i < names.len() ==> at(row, column_of(#[trigger] names[i]@)) == at(
            file_row(was),
            column_of(names[i]@),
        )
}

/// `inputlookup`: the rows of its file, in its order, those that the terms after `where`
/// keep. Every option is a box, and so is one further down ("This command must be the
/// first command of a search").
pub(in crate::spl) open spec fn inputlookup_command(
    s: Searched,
    of: plain::Stage,
    input: Option<plain::Inputlookup>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match input {
        Some(asks) if first && of.options@.len() == 0 && is_file(asks.name@) && where_said(
            asks.terms,
        ) => {
            let rows = (s.env.references)(asks.name@).filter(
                |row: Record| file_keeps(s, asks, file_row(row)),
            );
            &&& after.cols == (Layout { known: after.cols.known, ..file_cols() })
            &&& forall|name: Text| #[trigger]
                after.cols.known.contains_key(name) ==> honest(
                    after.cols.known[name],
                    false,
                    false,
                    after.rows,
                    column_of(name),
                )
            &&& after.rows.len() == rows.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> from_file(asks.columns@, #[trigger] rows[i], after.rows[i])
        },
        _ => boxed(before, after),
    }
}

// ---- makeresults
/// How many rows `makeresults` gives: one, or `count=`, at most 50000 (`limits.conf`,
/// `maxresultrows`).
pub(in crate::spl) open spec fn made_count(of: plain::Stage) -> Option<nat> {
    match option(of, "count"@) {
        None => Some(1),
        Some(t) => match whole(t) {
            Some(n) => Some(
                if n > most_rows() {
                    most_rows() as nat
                } else {
                    n
                },
            ),
            None => None,
        },
    }
}

/// `makeresults`: "rows with the run's time as `_time`; with data of its own, a box"
/// (`commands.toml`), and no other field. Splunk: `_time` is `now()`, a whole second. The
/// options but `count` are boxes, and so is one further down.
pub(in crate::spl) open spec fn makeresults_command(
    s: Searched,
    of: plain::Stage,
    more: bool,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    match made_count(of) {
        Some(n) if first && !more && options_in(of, seq!["count"@]) => {
            let time = Value::Time(to_second(s.now));
            let cols = after.cols;
            &&& cols == (Layout {
                known: cols.known,
                closed: true,
                clock: cols.clock,
                arrival: false,
                elements: Map::empty(),
            })
            &&& cols.clock is Own && cols.known.dom() == Set::<Text>::empty()
                || cols.clock is Column && cols.known.dom() == set!["_time"@] && honest(
                cols.known["_time"@],
                false,
                false,
                after.rows,
                column_of("_time"@),
            )
            &&& after.rows.len() == n
            &&& forall|i: int|
                0 <= i < n ==> {
                    let row = #[trigger] after.rows[i];
                    &&& like(at(row, place_of(cols, "_time"@)), time)
                    &&& forall|j: int|
                        0 <= j < shown(row).len() ==> (#[trigger] shown(row)[j]).0 == column_of(
                            "_time"@,
                        )
                }
        },
        _ => boxed(before, after),
    }
}

// ---- The commands that write the rows
/// Whether a command that writes the rows is said: "the rows, which are also written,
/// whatever its options say of the target. `collect testmode=` is a box"
/// (`commands.toml`). Splunk: `outputlookup` without a table is refused, and so is one of
/// a definition that is not there, `key_field=` with a file, an option it does not have,
/// and a word after `collect`; `outputcsv` without a file gives one row of its own.
pub(in crate::spl) open spec fn writes_said(of: plain::Stage, writes: plain::Writes) -> bool {
    let name = of.name@;
    !writes.joins && if name == "outputlookup"@ {
        writes.table matches Some(table) && is_file(table@) && options_in(
            of,
            seq![
                "append"@,
                "create_empty"@,
                "createinapp"@,
                "max"@,
                "output_format"@,
                "override_if_empty"@,
            ],
        )
    } else if name == "outputcsv"@ {
        writes.argument is Some
    } else if name == "sendemail"@ {
        true
    } else {
        writes.argument is None && (option(of, "testmode"@) matches Some(t) ==> flag(t) == Some(
            false,
        ))
    }
}

/// A command that writes the rows somewhere, `outputlookup`, `outputcsv`, `collect`,
/// `summaryindex`, `sumindex`, `stash` or `sendemail`: the rows go on as they were, in
/// their order.
pub(in crate::spl) open spec fn writes_command(
    s: Searched,
    of: plain::Stage,
    writes: plain::Writes,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool {
    if writes_said(of, writes) {
        after.cols == before.cols && same_rows(after.cols, after.rows, before.rows)
    } else {
        boxed(before, after)
    }
}

// ---- Where Splunk fails the search
/// Whether no row of a lookup file has a column.
pub(in crate::spl) open spec fn lacks(s: Searched, table: Text, name: Text) -> bool {
    forall|i: int|
        0 <= i < (s.env.references)(table).len() ==> at(
            #[trigger] (s.env.references)(table)[i],
            column_of(name),
        ) is Missing
}

/// Whether Splunk may fail a `lookup` for its file: where that is not there, which has no
/// row here, or lacks a column that is asked of it ("Cannot find the source field").
pub(in crate::spl) open spec fn lookup_fails(s: Searched, of: plain::Lookup) -> bool {
    of.name matches Some(table) && {
        ||| exists|i: int|
            0 <= i < of.keys@.len() && lacks(s, table@, pair(#[trigger] of.keys@[i]).0)
        ||| exists|i: int|
            0 <= i < of.outputs@.len() && lacks(s, table@, pair(#[trigger] of.outputs@[i]).0)
    }
}

/// Whether Splunk may fail the search at one of these commands, where the table before
/// it is `before`: at a form that is a box, among them all that it refuses; where it may
/// fail a subsearch of it (Splunk: an `append` or a `join` fails with its subsearch); at a
/// lookup file that is not there or lacks a column; and at `sendemail`, where no mail goes
/// out.
pub(in crate::spl) open spec fn stops(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
) -> bool
    decreases of, 0nat,
{
    ||| boxes(s, of, first, before)
    ||| match of.does {
        plain::Does::Append(Some(p)) => super::pipeline_stops(s, p),
        plain::Does::Join(Some(p), ..) => super::pipeline_stops(s, p),
        plain::Does::Multisearch(Some(parts)) => exists|i: int|
            0 <= i < parts@.len() && part_stops(s, #[trigger] parts@[i]),
        plain::Does::Lookup(Some(asks)) => lookup_fails(s, asks),
        plain::Does::Inputlookup(Some(asks)) => (s.env.references)(asks.name@).len() == 0,
        plain::Does::Writes(_) => of.name@ == "sendemail"@,
        _ => false,
    }
}

/// Whether Splunk may fail one of the searches of a `multisearch`.
pub(in crate::spl) open spec fn part_stops(s: Searched, of: Option<plain::Pipeline>) -> bool
    decreases of, 3nat,
{
    of matches Some(p) && super::pipeline_stops(s, p)
}

// ---- A subsearch in a condition of `search`
/// The most rows that a subsearch gives a condition: Splunk: "Subsearch produced 12000
/// results, truncating to maxout [subsearch_maxout] 10000".
pub open spec fn most_found() -> int {
    10000
}

/// Whether a subsearch may give a table.
pub(in crate::spl) open spec fn may_give(s: Searched, of: plain::Pipeline, f: Flow) -> bool {
    super::pipeline(s, of, f)
}

/// The rows that `[ … ]` gives a condition of `search`, in their order: the first 10000 of
/// what its pipeline gives over the search's events. It does not depend on the row the
/// condition is asked of. Where the pipeline may give several tables, it is one of them,
/// the same for every row. `terms::results` is to become this.
pub(in crate::spl) open spec fn subsearch_rows(s: Searched, of: plain::Pipeline) -> Seq<Record> {
    let given = choose|f: Flow| #[trigger] may_give(s, of, f);
    if given.rows.len() > most_found() {
        given.rows.take(most_found())
    } else {
        given.rows
    }
}

/// Whether these are the names of all columns that every table of a pipeline has:
/// `_time` too where it is the events' own.
pub(in crate::spl) open spec fn gives_columns(of: plain::Pipeline, names: Seq<Text>) -> bool {
    &&& names.no_duplicates()
    &&& forall|s: Searched, f: Flow| #[trigger]
        may_give(s, of, f) ==> f.cols.closed && forall|name: Text| #[trigger]
            names.contains(name) <==> may_have(f.cols, name)
}

/// The names of the columns `[ … ]` gives, as a search names them, where the search says
/// them: where it ends in a table of known columns, whatever it runs over; none where it
/// does not. `terms::columns_said` is to become this.
pub(in crate::spl) open spec fn subsearch_columns(of: plain::Pipeline) -> Option<Seq<Text>> {
    if exists|names: Seq<Text>| #[trigger] gives_columns(of, names) {
        Some(choose|names: Seq<Text>| #[trigger] gives_columns(of, names))
    } else {
        None
    }
}

} // verus!
