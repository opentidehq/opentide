//! What the stages that parse a text into fields mean (`parseCsv()`, `kvParse()`,
//! `parseJson()`), and the functions of rows that write fields (`lowercase()`,
//! `parseFixedWidth()`, the flags of a number, `beta:param()` and
//! `beta:repeating()`).
//!
//! Written from LogScale's pages (`library.humio.com/crowdstrike-query-language/`,
//! by their names) and the profile (`data/catalogs/cql/mir/profile.toml`), without
//! reading the lowering. Each page says "Output Data: Zero or One Event per Input
//! Event" and none says which events give none, so an event with nothing to parse
//! may be kept as it is or left out (the profile's `csv_zero`, `kv_zero`,
//! `json_invalid`). A text that no page says how to read gives an event whose
//! fields are the vendor's, or none: the meaning allows each answer there.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::grammar::{number as json_number, read_json};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::{Json, json_text, parses, reads_back, shown, whole_value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{scaled, two_to};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::answer;
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;

#[cfg(verus_keep_ghost)]
use super::super::flow::{Stage, is_row};
#[cfg(verus_keep_ghost)]
use super::super::meaning::values::vendors_value;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{self, Layout, args_of, argument, open_name};
#[cfg(verus_keep_ghost)]
use super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::arrays::{
    behind_gap, but_for_the_array, but_for_the_name, filtered_as_a_whole, longer_than_read,
};
#[cfg(verus_keep_ghost)]
use super::named::{on_named, read_behind};
#[cfg(verus_keep_ghost)]
use super::read::boxes::but_for;
#[cfg(verus_keep_ghost)]
use super::read::columns::{name_in, names_given, of_parameters, once_each, spelled, switch};
#[cfg(verus_keep_ghost)]
use super::read::fields::{
    extract_flags_means, fixed_width_means, flags_of, held_number, lowercase_means, repeating_means,
};
#[cfg(verus_keep_ghost)]
use super::{Event, Events, digits, nth, rows, text_of, there};

verus! {

// ---- Words the parsing stages share
/// What each event gives: itself changed (`Some`), or nothing (`None`). "Output Data:
/// Zero or One Event per Input Event" (functions-parsecsv, functions-kvparse,
/// functions-parsejson, functions-splitstring). The events keep their order: "events
/// are processed in order" (query-operation-pipeline).
pub open spec fn zero_or_one(
    before: Events,
    gives: spec_fn(Event, Option<Event>) -> bool,
    after: Events,
) -> bool {
    exists|made: Seq<Option<Event>>|
        #![trigger kept_of(made)]
        {
            &&& made.len() == before.len()
            &&& forall|i: int| 0 <= i < before.len() ==> gives(before[i], #[trigger] made[i])
            &&& after == kept_of(made)
        }
}

/// The events that were given, in their order.
pub open spec fn kept_of(made: Seq<Option<Event>>) -> Events {
    made.map_values(
        |m: Option<Event>|
            match m {
                Some(e) => seq![e],
                None => Seq::<Event>::empty(),
            },
    ).flatten()
}

/// A stage of [`zero_or_one`], in a run.
pub open spec fn each_zero_or_one(gives: spec_fn(Ground, Event, Option<Event>) -> bool) -> Stage {
    |g: Ground, before: Events, after: Events|
        zero_or_one(before, |x: Event, y: Option<Event>| gives(g, x, y), after)
}

/// An event that is kept as it is, or left out: no page says which.
pub open spec fn as_is_or_none(x: Event, y: Option<Event>) -> bool {
    y matches Some(e) ==> e == x
}

/// An event whose fields are the vendor's but for those it keeps, or none. `fields`
/// are the names it may write; `None` where it may write any.
pub open spec fn vendors_or_none(x: Event, y: Option<Event>, fields: Option<Set<Text>>) -> bool {
    y matches Some(e) ==> but_for(x, e, fields)
}

/// What an event is asked as a row of the pipeline: the row it is, read with the
/// columns the stage is read with.
pub open spec fn row_asked(
    g: Ground,
    query: Text,
    cols: Layout,
    x: Event,
    q: meaning::Asked,
) -> bool {
    is_row(g, q, x) && q.query == query && q.cols == cols
}

/// How long the run of characters at the start of a text is that all are of a kind.
pub open spec fn run(s: Text, of: spec_fn(char) -> bool) -> nat
    decreases s.len(),
{
    if s.len() > 0 && of(s[0]) {
        1 + run(s.skip(1), of)
    } else {
        0
    }
}

/// Whether every character of a text is of a kind.
pub open spec fn all_of(s: Text, of: spec_fn(char) -> bool) -> bool {
    forall|i: int| 0 <= i < s.len() ==> of(#[trigger] s[i])
}

/// The one character a parameter is written as: "Delimiter character", "a single char
/// only".
pub open spec fn one_char(args: Seq<(Text, Arg)>, parameter: Text, left_out: char) -> Option<char> {
    match argument(args, parameter) {
        None => Some(left_out),
        Some(arg) => match spelled(arg) {
            Some(s) => if s.len() == 1 {
                Some(s[0])
            } else {
                None
            },
            None => None,
        },
    }
}

/// The one field a parameter names, or its default.
pub open spec fn one_field(args: Seq<(Text, Arg)>, parameter: Text, left_out: Text) -> Option<
    Text,
> {
    match argument(args, parameter) {
        None => Some(left_out),
        Some(arg) => match name_in(arg) {
            Some(n) => if n.len() > 0 {
                Some(n)
            } else {
                None
            },
            None => None,
        },
    }
}

/// Whether a character is white space other than a plain space: a text with one is
/// read here only where no page could make it matter.
pub open spec fn other_space(c: char) -> bool {
    c != ' ' && (unicode_space(c) || c == '\t' || c == '\n' || c == '\r' || c == '\u{0b}' || c
        == '\u{0c}')
}

// ---- parseCsv()
/// A plain space.
pub open spec fn space() -> spec_fn(char) -> bool {
    |c: char| c == ' '
}

/// Any character but the delimiter.
pub open spec fn other_than(delimiter: char) -> spec_fn(char) -> bool {
    |c: char| c != delimiter
}

/// A value of a CSV text, from its start to a delimiter or the end: its text, whether it
/// stood in quotes, and how much of the text it takes. "Quotes are optional"; with
/// `trim`, "spaces around the separation character ... are ignored, but retained within
/// quoted columns", and "the quotes can start after the spaces"; without it "the
/// quotation mark after the space does not start a quoted value" (functions-parsecsv).
/// `None` where no page says what the text gives: a quote that is not closed, or text
/// beside a value in quotes, which takes in a quote written
/// twice.
pub open spec fn csv_value(s: Text, delimiter: char, trim: bool) -> Option<((Text, bool), nat)> {
    let lead = if trim {
        run(s, space())
    } else {
        0
    };
    let t = s.skip(lead as int);
    if t.len() > 0 && t[0] == '"' {
        let close = 1 + run(t.skip(1), |c: char| c != '"');
        if close >= t.len() {
            None
        } else {
            let tail = if trim {
                run(t.skip((close + 1) as int), space())
            } else {
                0
            };
            let end = close + 1 + tail;
            if end == t.len() || t[end as int] == delimiter {
                Some(((t.subrange(1, close as int), true), lead + end))
            } else {
                None
            }
        }
    } else {
        let v = run(t, other_than(delimiter));
        let raw = t.take(v as int);
        Some(
            (
                (
                    if trim {
                        opentide_semantics::function::trimmed_end(raw, space())
                    } else {
                        raw
                    },
                    false,
                ),
                lead + v,
            ),
        )
    }
}

/// The values of a CSV text, each with whether it stood in quotes; `None` where one of
/// them is of a form no page reads ([`csv_value`]).
pub open spec fn csv_read(s: Text, delimiter: char, trim: bool) -> Option<Seq<(Text, bool)>>
    decreases s.len(),
{
    match csv_value(s, delimiter, trim) {
        Some((v, used)) => if used >= s.len() {
            Some(seq![v])
        } else if s[used as int] == delimiter {
            match csv_read(s.skip((used + 1) as int), delimiter, trim) {
                Some(rest) => Some(seq![v] + rest),
                None => None,
            }
        } else {
            None
        },
        None => None,
    }
}

/// The parts of a CSV text as columns hold them. "The page of parseCsv() shows a value
/// that stands in quotes with its quotes, and does not say whether the column holds
/// them" (the profile's `csv_quoted`): `quoted` says whether it does.
pub open spec fn csv_parts(read: Seq<(Text, bool)>, quoted: bool) -> Seq<Text> {
    read.map_values(
        |v: (Text, bool)|
            if v.1 && quoted {
                seq!['"'] + v.0 + seq!['"']
            } else {
                v.0
            },
    )
}

/// Whether a text is one whose CSV values a page says: with `trim`, it has no white
/// space but plain spaces ("Allows to ignore whitespace before and after values" names
/// none), and the delimiter is neither a quote nor, with `trim`, a space.
pub open spec fn csv_plain(s: Text, delimiter: char, trim: bool) -> bool {
    &&& delimiter != '"'
    &&& !(trim && (delimiter == ' ' || other_space(delimiter)))
    &&& !(trim && exists|i: int| 0 <= i < s.len() && other_space(#[trigger] s[i]))
}

/// The arguments of `parseCsv(columns, [delimiter], [excludeEmpty], field, [trim])`:
/// `columns` is required, no column twice; `field`, which may stand without its name,
/// is `@rawstring` unless told; `delimiter` is `,`, `excludeEmpty` and `trim` false.
pub open spec fn csv_args(call: Call) -> Option<(Text, Seq<Text>, char, bool, bool)> {
    let args = args_of(call);
    match (
        one_field(args, "field"@, "@rawstring"@),
        names_given(args, "columns"@),
        one_char(args, "delimiter"@, ','),
        switch(args, "excludeEmpty"@, false),
        switch(args, "trim"@, false),
    ) {
        (
            Some(field),
            Some(columns),
            Some(delimiter),
            Some(exclude_empty),
            Some(trim),
        ) => if !call.stray && of_parameters(
            args,
            seq!["columns"@, "delimiter"@, "excludeEmpty"@, "field"@, "trim"@],
        ) && once_each(args) && columns.len() > 0 && columns.no_duplicates() && (forall|i: int|
            0 <= i < columns.len() ==> (#[trigger] columns[i]).len() > 0) {
            Some((field, columns, delimiter, exclude_empty, trim))
        } else {
            None
        },
        _ => None,
    }
}

/// What `parseCsv()` makes of one event. "sourcetask will not get assigned a value, as
/// there were too few columns in the input" ([`rows::columns_set`]); a field the event
/// lacks gives nothing to go by.
pub open spec fn csv_gives(
    field: Text,
    columns: Seq<Text>,
    delimiter: char,
    exclude_empty: bool,
    trim: bool,
) -> spec_fn(Ground, Event, Option<Event>) -> bool {
    |g: Ground, x: Event, y: Option<Event>|
        {
            let s = text_of(x(field));
            if !there(x(field)) {
                as_is_or_none(x, y)
            } else if csv_plain(s, delimiter, trim) && csv_read(s, delimiter, trim) is Some {
                y == Some(
                    rows::columns_set(
                        x,
                        columns,
                        csv_parts(csv_read(s, delimiter, trim)->0, csv_quoted(g)),
                        exclude_empty,
                    ),
                )
            } else {
                vendors_or_none(x, y, Some(columns.to_set()))
            }
        }
}

/// Whether the reading of a run is that a column holds a value in quotes with its
/// quotes (the profile's `csv_quoted`).
pub open spec fn csv_quoted(g: Ground) -> bool {
    second(g.env, open_name("csv_quoted"@))
}

/// `parseCsv()`: "Parse a CSV-encoded field into known columns" (functions-parsecsv).
pub open spec fn csv_means(call: Call, stage: Stage) -> bool {
    csv_args(call) matches Some((field, columns, delimiter, exclude_empty, trim)) && stage
        == each_zero_or_one(csv_gives(field, columns, delimiter, exclude_empty, trim))
}

// ---- kvParse()
/// Whether a character may be in a word of a key/value text: not a space, the separator,
/// a quote or a backslash.
pub open spec fn kv_word(c: char, separator: char) -> bool {
    c != ' ' && c != separator && c != '"' && c != '\'' && c != '\\'
}

/// Whether a character may be in a key here: a letter or digit of ASCII, `_` or `.`
/// (`release.type`, the cases). A key with another mark is the vendor's: no page says
/// where a key and a value of kvParse() end for a bar in a key.
pub open spec fn kv_key(c: char) -> bool {
    ('a' <= c <= 'z') || ('A' <= c <= 'Z') || ('0' <= c <= '9') || c == '_' || c == '.'
}

/// Whether a character is a letter or digit of ASCII.
pub open spec fn alnum(c: char) -> bool {
    ('a' <= c <= 'z') || ('A' <= c <= 'Z') || ('0' <= c <= '9')
}

/// Whether a character may be in a value without quotes here: not one of the marks
/// that no page reads ("a bracket, a semicolon or `&` in a pair, a bar"; `<` and `>` are
/// brackets too), nor a `,`, which ends one ("id=123, name=..." gives `id=123`,
/// functions-kvparse).
pub open spec fn kv_bare(c: char, separator: char) -> bool {
    kv_word(c, separator) && c != ',' && c != ';' && c != '&' && c != '|' && c != '[' && c != ']'
        && c != '(' && c != ')' && c != '{' && c != '}' && c != '<' && c != '>'
}

/// How much of a text after a value ends it: the end, a space, or a `,` before either.
/// `None` where something else follows.
pub open spec fn kv_end(s: Text, at: nat) -> Option<nat> {
    if at >= s.len() || s[at as int] == ' ' {
        Some(at)
    } else if s[at as int] == ',' && (at + 1 >= s.len() || s[(at + 1) as int] == ' ') {
        Some(at + 1)
    } else {
        None
    }
}

/// The value at the start of a text, right after the separator, and how much of the
/// text it takes: "key=value", "key=\"value\"", "key='value'"; "if using quotes, the
/// quotes must be terminated" (functions-kvparse). A value without quotes ends in a
/// letter or digit: "a mark such as `.` at the end of a value" is the vendor's, as is an
/// empty one, which `separatorPadding` reads apart.
pub open spec fn kv_value(s: Text, separator: char) -> Option<(Text, nat)> {
    if s.len() > 0 && (s[0] == '"' || s[0] == '\'') {
        let quote = s[0];
        let close = 1 + run(s.skip(1), |c: char| c != quote && c != '\\');
        if close < s.len() && s[close as int] == quote {
            match kv_end(s, close + 1) {
                Some(used) => Some((s.subrange(1, close as int), used)),
                None => None,
            }
        } else {
            None
        }
    } else {
        let v = run(s, |c: char| kv_bare(c, separator));
        if v == 0 || !alnum(s[v - 1]) {
            None
        } else {
            match kv_end(s, v) {
                Some(used) => Some((s.take(v as int), used)),
                None => None,
            }
        }
    }
}

/// The key/value pairs of a text in the order they stand, words between them left out
/// (`creating new user id=123, name='john doe' email=john@doe` gives `id`, `name` and
/// `email`, functions-kvparse). `None` where a part of the text is of a form no page
/// reads: a space beside the separator, a quote or a backslash in a word, a key or a
/// value with a mark that no page reads, a separator in a value.
pub open spec fn kv_read(s: Text, separator: char) -> Option<Seq<(Text, Text)>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(Seq::empty())
    } else if s[0] == ' ' {
        kv_read(s.skip(1), separator)
    } else {
        let w = run(s, |c: char| kv_word(c, separator));
        if w < s.len() && s[w as int] == separator {
            let key = s.take(w as int);
            if w == 0 || !all_of(key, |c: char| kv_key(c)) {
                None
            } else {
                let rest = s.skip((w + 1) as int);
                match kv_value(rest, separator) {
                    Some((value, used)) => if used <= rest.len() {
                        match kv_read(rest.skip(used as int), separator) {
                            Some(more) => Some(seq![(key, value)] + more),
                            None => None,
                        }
                    } else {
                        None
                    },
                    None => None,
                }
            }
        } else if w < s.len() && s[w as int] != ' ' {
            None
        } else if w == 0 || w > s.len() {
            None
        } else {
            kv_read(s.skip(w as int), separator)
        }
    }
}

/// Whether a text is one whose pairs a page says: no white space but plain spaces, which
/// separate the words.
pub open spec fn kv_plain(s: Text) -> bool {
    !exists|i: int| 0 <= i < s.len() && other_space(#[trigger] s[i])
}

/// The arguments of `kvParse([as], [excludeEmpty], [field], [onDuplicate], [override],
/// [prefix], [separator], [separatorPadding])`: the prefix (`as`, or `prefix`, "Alias of
/// the as parameter"), the one field (`@rawstring` unless told; several fields are a
/// box), `override`, whether `onDuplicate` is `keepFirst`, `excludeEmpty`, the
/// separator (`=`) and whether `separatorPadding` is `yes`.
pub open spec fn kv_args(call: Call) -> Option<(Text, Text, bool, bool, bool, char, bool)> {
    let args = args_of(call);
    let prefix = match (argument(args, "as"@), argument(args, "prefix"@)) {
        (None, None) => Some(Seq::<char>::empty()),
        (Some(arg), None) => name_in(arg),
        (None, Some(arg)) => spelled(arg),
        _ => None,
    };
    let field = match names_given(args, "field"@) {
        Some(named) => if argument(args, "field"@) is None {
            Some("@rawstring"@)
        } else if named.len() == 1 && named[0].len() > 0 {
            Some(named[0])
        } else {
            None
        },
        None => None,
    };
    let first = match argument(args, "onDuplicate"@) {
        None => Some(false),
        Some(arg) => if spelled(arg) == Some("keepFirst"@) {
            Some(true)
        } else if spelled(arg) == Some("keepLast"@) {
            Some(false)
        } else {
            None
        },
    };
    let padded = match argument(args, "separatorPadding"@) {
        None => Some(false),
        Some(arg) => if spelled(arg) == Some("unknown"@) || spelled(arg) == Some("no"@) {
            Some(false)
        } else if spelled(arg) == Some("yes"@) {
            Some(true)
        } else {
            None
        },
    };
    match (
        prefix,
        field,
        switch(args, "override"@, false),
        first,
        switch(args, "excludeEmpty"@, false),
        one_char(args, "separator"@, '='),
        padded,
    ) {
        (
            Some(prefix),
            Some(field),
            Some(replace),
            Some(first),
            Some(exclude_empty),
            Some(separator),
            Some(padded),
        ) => if !call.stray && of_parameters(
            args,
            seq![
                "as"@,
                "excludeEmpty"@,
                "field"@,
                "onDuplicate"@,
                "override"@,
                "prefix"@,
                "separator"@,
                "separatorPadding"@,
            ],
        ) && once_each(args) && kv_word(
            separator,
            ' ',
        )
        // `=` is no space of any kind, which the character tables do not say.
         && (separator == '=' || !other_space(separator)) {
            Some((prefix, field, replace, first, exclude_empty, separator, padded))
        } else {
            None
        },
        _ => None,
    }
}

/// What `kvParse()` makes of one event: its pairs set ([`rows::kv_set`]); an event
/// without the field, or without a pair, gives nothing to go by (the profile's
/// `kv_zero`). Where no page says how the text reads, and with `separatorPadding=yes`,
/// whose page reads plain pairs nowhere, the fields are the vendor's.
pub open spec fn kv_gives(
    prefix: Text,
    field: Text,
    replace: bool,
    first: bool,
    exclude_empty: bool,
    separator: char,
    padded: bool,
) -> spec_fn(Ground, Event, Option<Event>) -> bool {
    |g: Ground, x: Event, y: Option<Event>|
        {
            let s = text_of(x(field));
            if !there(x(field)) {
                as_is_or_none(x, y)
            } else if !padded && kv_plain(s) && kv_read(s, separator) is Some {
                let pairs = kv_read(s, separator)->0;
                if pairs.len() == 0 {
                    as_is_or_none(x, y)
                } else {
                    y == Some(rows::kv_set(x, pairs, prefix, replace, first, exclude_empty))
                }
            } else {
                vendors_or_none(x, y, None)
            }
        }
}

/// Whether a name starts with the prefix.
pub open spec fn under(prefix: Text, name: Text) -> bool {
    prefix.len() <= name.len() && name.take(prefix.len() as int) == prefix
}

/// The names that the meaning of a parsing stage speaks of: those that the query writes
/// and a later stage reads, and those that do not start with the prefix, which the stage
/// writes none of.
pub open spec fn read_or_outside(query: Text, at: ByteSpan, prefix: Text) -> spec_fn(Text) -> bool {
    |name: Text| read_behind(query, at)(name) || !under(prefix, name)
}

/// `kvParse()`: "Parse events encoded with key/value pairs into individual fields and
/// values" (functions-kvparse). It is said as far as the names that the query writes and
/// a later stage reads go, and those outside the prefix ([`on_named`],
/// [`read_or_outside`]): which other fields a text's keys make is not said. Later is
/// behind the place of this very call in the query.
pub open spec fn kv_means(query: Text, call: Call, stage: Stage) -> bool {
    kv_args(call) matches Some((prefix, field, replace, first, exclude_empty, separator, padded))
        && stage == on_named(
        each_zero_or_one(kv_gives(prefix, field, replace, first, exclude_empty, separator, padded)),
        read_or_outside(query, call.at, rows::kv_name(prefix, Seq::empty())),
    )
}

// ---- parseJson()
/// The name of a member under a path: `a.b`; a member of the whole object has its own
/// name.
pub open spec fn member_path(at: Text, name: Text) -> Text {
    if at.len() == 0 {
        name
    } else {
        at + seq!['.'] + name
    }
}

/// The name of an element under a path: `a[0]`; of the whole array `[0]` ("calling
/// parseJson() adds fields named something like [0].exampleField", functions-split).
pub open spec fn element_path(at: Text, i: nat) -> Text {
    nth(at, i)
}

/// The fields that a JSON value under a path writes, each with the value that stands
/// there: "converting the data into named fields and arrays within the event"
/// (functions-parsejson); an object's members under `a.b`, an array's elements under
/// `a[0]`. An empty object or array stands as itself, a leaf: no page says what it
/// writes.
pub open spec fn json_leaves(j: Json, at: Text) -> Seq<(Text, Json)>
    decreases j, 2nat,
{
    match j {
        Json::List(items) => if items.len() == 0 {
            seq![(at, j)]
        } else {
            element_runs(items, at).flatten()
        },
        Json::Object(members) => if members.len() == 0 {
            seq![(at, j)]
        } else {
            member_leaves(members, at)
        },
        _ => seq![(at, j)],
    }
}

/// The fields that each element of an array under a path writes.
pub open spec fn element_runs(items: Seq<Json>, at: Text) -> Seq<Seq<(Text, Json)>>
    decreases items, 0nat,
{
    Seq::new(
        items.len(),
        |i: int|
            if 0 <= i < items.len() {
                json_leaves(items[i], element_path(at, i as nat))
            } else {
                Seq::empty()
            },
    )
}

/// The fields that each member of an object under a path writes.
pub open spec fn member_runs(members: Seq<(Text, Json)>, at: Text) -> Seq<Seq<(Text, Json)>>
    decreases members, 0nat,
{
    Seq::new(
        members.len(),
        |i: int|
            if 0 <= i < members.len() {
                json_leaves(members[i].1, member_path(at, members[i].0))
            } else {
                Seq::empty()
            },
    )
}

/// The fields that the members of an object under a path write.
pub open spec fn member_leaves(members: Seq<(Text, Json)>, at: Text) -> Seq<(Text, Json)>
    decreases members, 1nat,
{
    member_runs(members, at).flatten()
}

/// The digits of a whole number, with a `-` before a negative one.
pub open spec fn whole_text(n: int) -> Text {
    if n < 0 {
        seq!['-'] + digits((-n) as nat)
    } else {
        digits(n as nat)
    }
}

/// A value where it is one text or number, and else none.
pub open spec fn one_text(v: Value) -> Value {
    if one_string(v) {
        v
    } else {
        Value::Missing
    }
}

/// What `parseJson` writes for `true` or `false`, which no page says: LogScale's answer for
/// that value alone, so one answer for `true` and one for `false`.
pub open spec fn said_value(e: Env, u: Value) -> Value {
    one_text(one(answer(e, "parseJson() value"@, seq![u])))
}

/// What `parseJson` writes under a prefix in the field `name` for a number whose digits
/// `parse_json` does not keep: LogScale's answer for the text of the field `src` that it
/// reads, and the member, which the prefix and the name tell.
pub open spec fn said_number(e: Env, src: Value, prefix: Text, name: Text) -> Value {
    one_text(one(answer(e, "parseJson() number"@, seq![src, Value::Str(prefix), Value::Str(name)])))
}

/// Whether a value is a `real` of a size of 2^63 or more: so large that `parse_json`
/// no longer keeps the digits of a whole number.
pub open spec fn huge(u: Value) -> bool {
    u matches Value::Real(r) && (scaled(r) > i64::MAX * two_to(1074) || scaled(r) <= i64::MIN
        * two_to(1074))
}

/// A value, but none where the text of `u` opens with `[`: the plan takes such a value
/// for an array. The text of no number does, which nothing here proves.
pub open spec fn unless_array(u: Value, v: Value) -> Value {
    let text = json_text(shown(u));
    if text.len() > 0 && text[0] == '[' {
        Value::Missing
    } else {
        v
    }
}

/// Whether what `parseJson` writes for a leaf is asked of the vendor or not read back:
/// `true` and `false` ([`said_value`]), and a number whose digits `parse_json`
/// does not keep: a whole one beyond 64 bits, a fraction of a size of 2^63 or more, and
/// one that no JSON text is taken to give back ([`reads_back`], which the text of every
/// double meets and nothing here proves).
pub open spec fn unsaid_leaf(leaf: Json) -> bool {
    match leaf {
        Json::Bool(_) => true,
        Json::Int(n) => !fits(n),
        Json::Real(r) => huge(Value::Real(r)) || !(is_finite(r) && reads_back(r)),
        _ => false,
    }
}

/// Whether a value is what `parseJson` may write for a leaf, before `handleNull` and
/// `excludeEmpty`. A string is its text and `null` no value, which `handleNull` reads
/// ([`rows::json_value`]). No page says how parseJson() writes true and false, save that a
/// value is written one way in a run: each is what LogScale answers for it ([`said_value`]).
/// The sample of functions-parsejson shows `7.0` and `4.2` as written, so a fraction is a
/// JSON text of the same number. A whole number is its digits. Beyond 64 bits, where
/// `parse_json` does not keep them, and for a fraction of a size of 2^63 or more, which
/// is not told from such a number ([`huge`]), it is `long`: what LogScale answers for this
/// member of this text ([`said_number`]). An empty object or array is the vendor's.
pub open spec fn json_written(leaf: Json, v: Value, e: Env, long: Value) -> bool {
    match leaf {
        Json::Null => v == Value::Missing,
        Json::Str(s) => v == Value::Str(s),
        Json::Bool(b) => v == said_value(e, Value::Bool(b)),
        Json::Int(n) => if fits(n) {
            v == Value::Str(whole_text(n))
        } else {
            v == unless_array(whole_value(n), long)
        },
        Json::Real(r) => if huge(Value::Real(r)) {
            v == unless_array(Value::Real(r), long)
        } else if is_finite(r) && reads_back(r) {
            exists|t: Text|
                #![trigger json_number(t)]
                json_number(t) == Some((Json::Real(r), Seq::<char>::empty())) && v == Value::Str(t)
        } else {
            v == unless_array(Value::Real(r), Value::Str(json_text(shown(Value::Real(r)))))
        },
        _ => v is Str || v is Missing,
    }
}

/// What `parseJson` writes in the event for a leaf: "When the JSON contains foo: null,
/// using handleNull=discard then the entire key/value pair is discarded, regardless of
/// the setting for excludeEmpty", and with `excludeEmpty=true` "the key/value pairs
/// will be discarded completely whenever the original json contains foo: \"\""
/// (functions-parsejson). An empty object or array is the vendor's, and so is whether a
/// name that starts with `@` replaces the field of the event (`replaces`, the profile's
/// `json_at`). For a leaf that no page says anything of ([`unsaid_leaf`]), `v` is what the
/// field gets, and `handleNull` and `excludeEmpty` are not read into it.
pub open spec fn json_put(
    x: Event,
    name: Text,
    leaf: Json,
    v: Value,
    nulls: rows::Nulls,
    exclude_empty: bool,
    replaces: bool,
) -> Value {
    let own = name.len() > 0 && name[0] == '@' && there(x(name));
    if own && !replaces {
        Value::Missing
    } else if leaf is List || leaf is Object || unsaid_leaf(leaf) {
        v
    } else {
        rows::json_value(v, nulls, exclude_empty)
    }
}

/// The event with the leaves of a JSON value written, under the prefix: "Prefix the
/// name of the extracted JSON fields with the value of this parameter"
/// (functions-parsejson). `values` are what each leaf writes ([`json_written`]).
pub open spec fn json_event(
    x: Event,
    leaves: Seq<(Text, Json)>,
    values: Seq<Value>,
    prefix: Text,
    nulls: rows::Nulls,
    exclude_empty: bool,
    replaces: bool,
) -> Event {
    rows::assign_all(
        x,
        Seq::new(
            leaves.len(),
            |i: int|
                (
                    prefix + leaves[i].0,
                    json_put(
                        x,
                        prefix + leaves[i].0,
                        leaves[i].1,
                        values[i],
                        nulls,
                        exclude_empty,
                        replaces,
                    ),
                ),
        ),
    )
}

/// Whether two leaves of a JSON value are written to one name under the prefix, as
/// `a.b` is of `{"a":{"b":2},"a.b":1}`.
pub open spec fn named_twice(leaves: Seq<(Text, Json)>, prefix: Text, name: Text) -> bool {
    exists|i: int, k: int|
        0 <= i < k < leaves.len() && prefix + (#[trigger] leaves[i]).0 == name && prefix + (
        #[trigger] leaves[k]).0 == name
}

/// Whether a name, without the prefix, is that of a `null` in an object with more members
/// than a whole number counts: a member of the object, or of an object behind a member.
pub open spec fn uncounted_null(j: Json, name: Text) -> bool
    decreases j,
{
    match j {
        Json::Object(members) => exists|i: int|
            0 <= i < members.len() && {
                let key = (#[trigger] members[i]).0;
                ||| !fits(members.len() as int) && members[i].1 is Null && name == key
                ||| 0 <= i < members.len() && key.len() < name.len() && name.take(key.len() as int)
                    == key && name[key.len() as int] == '.' && uncounted_null(
                    members[i].1,
                    name.skip(key.len() as int + 1),
                )
            },
        _ => false,
    }
}

/// Whether `handleNull` gives a text to a `null` of this name in an object with more
/// members than a whole number counts ([`uncounted_null`]): nothing is said of what the
/// name gets.
pub open spec fn null_unsaid(j: Json, prefix: Text, nulls: rows::Nulls, name: Text) -> bool {
    !(nulls is Discard) && under(prefix, name) && uncounted_null(j, name.skip(prefix.len() as int))
}

/// Whether the name gets no value of its own from the event of all the leaves: two leaves
/// are written to it, so that no page says which of the two stays and a text that names a
/// member twice is the vendor's; or nothing is said of its `null` ([`null_unsaid`]).
pub open spec fn left_open(j: Json, prefix: Text, nulls: rows::Nulls, name: Text) -> bool {
    named_twice(json_leaves(j, Seq::empty()), prefix, name) || null_unsaid(j, prefix, nulls, name)
}

/// Whether the event has in a name what the `i`th leaf alone writes there. A leaf that
/// writes nothing there, a `null` with `handleNull=discard` or an empty text with
/// `excludeEmpty=true`, is that leaf only where no leaf of the name writes anything.
pub open spec fn one_leaf_left(
    e: Event,
    x: Event,
    leaves: Seq<(Text, Json)>,
    values: Seq<Value>,
    prefix: Text,
    nulls: rows::Nulls,
    exclude_empty: bool,
    replaces: bool,
    name: Text,
    i: int,
) -> bool {
    &&& 0 <= i < leaves.len()
    &&& prefix + leaves[i].0 == name
    &&& e(name) == rows::assigned(
        x,
        name,
        json_put(x, name, leaves[i].1, values[i], nulls, exclude_empty, replaces),
    )(name)
    &&& json_put(x, name, leaves[i].1, values[i], nulls, exclude_empty, replaces) is Missing
        ==> forall|k: int|
        0 <= k < leaves.len() && prefix + (#[trigger] leaves[k]).0 == name ==> json_put(
            x,
            name,
            leaves[k].1,
            values[k],
            nulls,
            exclude_empty,
            replaces,
        ) is Missing
}

/// An event that is the event of all the leaves in every name but those that are left open
/// ([`left_open`]). A name that two leaves are written to has what one of them writes.
pub open spec fn but_open(
    e: Event,
    x: Event,
    j: Json,
    values: Seq<Value>,
    prefix: Text,
    nulls: rows::Nulls,
    exclude_empty: bool,
    replaces: bool,
) -> bool {
    let leaves = json_leaves(j, Seq::empty());
    let made = json_event(x, leaves, values, prefix, nulls, exclude_empty, replaces);
    &&& forall|name: Text|
        name.len() > 0 && !left_open(j, prefix, nulls, name) ==> #[trigger] e(name) == made(name)
    &&& forall|name: Text|
        name.len() > 0 && #[trigger] named_twice(leaves, prefix, name) && !null_unsaid(
            j,
            prefix,
            nulls,
            name,
        ) ==> exists|i: int| #[trigger]
            one_leaf_left(e, x, leaves, values, prefix, nulls, exclude_empty, replaces, name, i)
}

/// The arguments of `parseJson([exclude], [excludeEmpty], [field], [handleNull],
/// [include], [prefix], [removePrefixes])`: the field (`@rawstring` unless told), the
/// prefix (none), `handleNull` (`keep`) and `excludeEmpty` (false). `exclude`, `include`
/// and `removePrefixes` are boxes.
pub open spec fn json_args(call: Call) -> Option<(Text, Text, rows::Nulls, bool)> {
    let args = args_of(call);
    let prefix = match argument(args, "prefix"@) {
        None => Some(Seq::<char>::empty()),
        Some(arg) => spelled(arg),
    };
    let nulls = match argument(args, "handleNull"@) {
        None => Some(rows::Nulls::Keep),
        Some(arg) => if spelled(arg) == Some("keep"@) {
            Some(rows::Nulls::Keep)
        } else if spelled(arg) == Some("discard"@) {
            Some(rows::Nulls::Discard)
        } else if spelled(arg) == Some("empty"@) {
            Some(rows::Nulls::Empty)
        } else {
            None
        },
    };
    match (
        one_field(args, "field"@, "@rawstring"@),
        prefix,
        nulls,
        switch(args, "excludeEmpty"@, false),
    ) {
        (Some(field), Some(prefix), Some(nulls), Some(exclude_empty)) => if !call.stray
            && of_parameters(args, seq!["excludeEmpty"@, "field"@, "handleNull"@, "prefix"@])
            && once_each(args) {
            Some((field, prefix, nulls, exclude_empty))
        } else {
            None
        },
        _ => None,
    }
}

/// Whether the event is what the leaves of a JSON value leave, each written as `values`
/// has it ([`json_written`], [`but_open`]).
pub open spec fn leaves_written(
    run: Env,
    e: Event,
    x: Event,
    src: Value,
    j: Json,
    values: Seq<Value>,
    prefix: Text,
    nulls: rows::Nulls,
    exclude_empty: bool,
    replaces: bool,
) -> bool {
    let leaves = json_leaves(j, Seq::empty());
    &&& values.len() == leaves.len()
    &&& forall|i: int|
        0 <= i < leaves.len() ==> json_written(
            (#[trigger] leaves[i]).1,
            values[i],
            run,
            said_number(run, src, prefix, prefix + leaves[i].0),
        )
    &&& but_open(e, x, j, values, prefix, nulls, exclude_empty, replaces)
}

/// Whether a member of the whole object has an empty name. The members under it would
/// be named as members of the whole object are ([`member_path`]), and no page says what
/// `parseJson()` writes for it.
pub open spec fn nameless(j: Json) -> bool {
    j matches Json::Object(members) && exists|i: int|
        0 <= i < members.len() && (#[trigger] members[i]).0.len() == 0
}

/// An event with every name outside the prefix as it was, or none.
pub open spec fn outside_or_none(x: Event, y: Option<Event>, prefix: Text) -> bool {
    y matches Some(e) ==> forall|name: Text|
        name.len() > 0 && !under(prefix, name) ==> #[trigger] e(name) == x(name)
}

/// What `parseJson()` makes of one event. An event without the field gives nothing to
/// go by. A text that is no JSON object or array that RFC 8259 reads, names a member
/// twice, is the
/// vendor's: "The page says that parseJson() gives no event or one for each, and not
/// whether a text that is not JSON is what gives none" (the profile's `json_invalid`),
/// and no page says how lenient its reader is. Of an object with a member of an empty
/// name ([`nameless`]) no page says what is written under the prefix: the names outside
/// it are as they were ([`outside_or_none`]).
pub open spec fn json_gives(
    field: Text,
    prefix: Text,
    nulls: rows::Nulls,
    exclude_empty: bool,
    replaces: bool,
) -> spec_fn(Ground, Event, Option<Event>) -> bool {
    |g: Ground, x: Event, y: Option<Event>|
        {
            let s = text_of(x(field));
            if !there(x(field)) {
                as_is_or_none(x, y)
            } else {
                match read_json(s) {
                    Some(j) => if parses(j) && (j is Object || j is List) && nameless(j) {
                        outside_or_none(x, y, prefix)
                    } else if parses(j) && (j is Object || j is List) {
                        y matches Some(e) && exists|values: Seq<Value>| #[trigger]
                            leaves_written(
                                g.env,
                                e,
                                x,
                                x(field),
                                j,
                                values,
                                prefix,
                                nulls,
                                exclude_empty,
                                replaces,
                            )
                    } else {
                        vendors_or_none(x, y, None)
                    },
                    None => vendors_or_none(x, y, None),
                }
            }
        }
}

/// `parseJson()`: "Parses data or a field as JSON, converting the data into named
/// fields and arrays within the event" (functions-parsejson). It is said as far as the
/// names that the query writes and a later stage reads go, and those outside the prefix,
/// as [`kv_means`] is: which other fields an object's members make is not said.
pub open spec fn json_means(query: Text, call: Call, stage: Stage) -> bool {
    json_args(call) matches Some((field, prefix, nulls, exclude_empty)) && exists|replaces: bool|
        stage == on_named(
            #[trigger] each_zero_or_one(json_gives(field, prefix, nulls, exclude_empty, replaces)),
            read_or_outside(query, call.at, prefix),
        )
}

/// `parseCsv()`, `kvParse()` and `parseJson()`.
pub open spec fn parse_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    if call.name@ == "parseCsv"@ {
        csv_means(call, stage)
    } else if call.name@ == "kvParse"@ {
        kv_means(query, call, stage)
    } else if call.name@ == "parseJson"@ {
        json_means(query, call, stage)
    } else {
        false
    }
}

// ---- beta:param()
/// The output field and the parameter of `beta:param(as, parameter)`: both required, and
/// `parameter` may stand without its name (functions-beta-param).
pub open spec fn param_args(call: Call) -> Option<Text> {
    let args = args_of(call);
    match (argument(args, "as"@), argument(args, "parameter"@)) {
        (Some(to), Some(parameter)) => match (name_in(to), spelled(parameter)) {
            (Some(to), Some(_)) => if !call.stray && of_parameters(args, seq!["as"@, "parameter"@])
                && once_each(args) && to.len() > 0 {
                Some(to)
            } else {
                None
            },
            _ => None,
        },
        _ => None,
    }
}

/// `beta:param()`: "Reads the given parameter and assigns value to a field in the event"
/// (functions-beta-param). "A parameter's value is given when the query runs": one text, or none, for every event; an assignment of
/// none leaves the field (functions-eval). No page says what it gives where the run has
/// no value for the parameter.
pub open spec fn param_means(call: Call, stage: Stage) -> bool {
    param_args(call) matches Some(to) && stage == (|g: Ground, before: Events, after: Events|
        exists|v: Value|
            #![trigger rows::assigned(before[0], to, v)]
            (v is Str || v is Missing) && rows::each(
                before,
                |x: Event, y: Event| y == rows::assigned(x, to, v),
                after,
            ))
}

// ---- bitfield:extractFlagsAsArray()
/// Whether no two flags have one index. It is a function of its own: in `flags_array_args` the
/// flags stand beside values bound by a `match`, which put an `if` in the trigger, and Z3 drops
/// such a trigger.
pub open spec fn flags_apart(flags: Seq<(nat, Text)>) -> bool {
    forall|i: int, j: int|
        #![trigger flags[i], flags[j]]
        0 <= i < flags.len() && 0 <= j < flags.len() && flags[i].0 == flags[j].0 ==> i == j
}

/// The field, the flags and the array of `bitfield:extractFlagsAsArray([asArray], field,
/// flagNames)`: "asArray ... _flags[] The name of the output array. Must follow valid
/// Array Syntax"; "the indices have to be non-negative numbers below 64. The indices and
/// the names of the flags have to be unique".
pub open spec fn flags_array_args(call: Call) -> Option<(Text, Seq<(nat, Text)>, Text)> {
    let args = args_of(call);
    let field = match argument(args, "field"@) {
        Some(arg) => name_in(arg),
        None => None,
    };
    let to = match argument(args, "asArray"@) {
        None => Some("_flags"@),
        Some(arg) => super::arrays::array_in(arg),
    };
    match (field, flags_of(args, "flagNames"@), to) {
        (Some(field), Some(flags), Some(to)) => if !call.stray && of_parameters(
            args,
            seq!["asArray"@, "field"@, "flagNames"@],
        ) && once_each(args) && field.len() > 0 && flags_apart(flags) {
            Some((field, flags, to))
        } else {
            None
        },
        _ => None,
    }
}

/// Whether an event is another but for the elements of an array, `a[0]`, `a[1]` ...
pub open spec fn but_for_array(x: Event, y: Event, array: Text) -> bool {
    forall|name: Text|
        name.len() > 0 && !(exists|i: nat| name == #[trigger] nth(array, i)) ==> #[trigger] y(name)
            == x(name)
}

/// Whether the elements of an array stay, from its start to the first that is not there.
pub open spec fn run_stays(x: Event, y: Event, array: Text) -> bool {
    forall|n: nat|
        (forall|j: nat| j <= n ==> there(x(#[trigger] nth(array, j)))) ==> #[trigger] y(
            nth(array, n),
        ) == x(nth(array, n))
}

/// What `bitfield:extractFlagsAsArray()` makes of an event ([`rows::extract_flags_as_array`]).
/// No page says what a field named as the array holds behind it ([`but_for_the_name`]).
///
/// A value that is no whole number, or one of more than 64 bits, gives the vendor's array.
///
/// "If the specified field does not exist, nothing happens": the array stays. Of one that is
/// held as fields a module reads the first elements alone, so a longer one is the vendor's
/// ([`longer_than_read`]), and nothing is said of what stands behind a missing element
/// ([`behind_gap`]).
pub open spec fn flags_array_does(
    query: Text,
    cols: Layout,
    depth: nat,
    call: Call,
    of: (Text, Seq<(nat, Text)>, Text),
) -> spec_fn(Ground, Event, Event) -> bool {
    |g: Ground, x: Event, y: Event|
        {
            let (field, flags, to) = of;
            exists|q: meaning::Asked| #[trigger]
                row_asked(g, query, cols, x, q) && {
                    let answer = vendors_value(q, call.name@, args_of(call), call.at, depth);
                    if there(x(field)) {
                        if held_number(x(field)) is Some {
                            exists|made: Event| #[trigger]
                                but_for_the_name(made, y, to) && rows::extract_flags_as_array(
                                    super::read::columns::rows_asked(g),
                                    x,
                                    field,
                                    flags,
                                    to,
                                    made,
                                )
                        } else {
                            filtered_as_a_whole(x, y, to, answer)
                        }
                    } else if longer_than_read(cols, x, to, to) {
                        filtered_as_a_whole(x, y, to, answer)
                    } else if behind_gap(cols, x, to) {
                        but_for_the_array(x, y, to) && run_stays(x, y, to)
                    } else {
                        but_for_the_name(x, y, to)
                    }
                }
        }
}

/// `bitfield:extractFlagsAsArray()`: "extracts the true bits at specified indices with
/// specified names to an array" (functions-bitfield-extractflagsasarray).
pub open spec fn flags_array_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
) -> bool {
    flags_array_args(call) matches Some(of) && stage == super::super::flow::each_by(
        flags_array_does(query, before, depth, call, of),
    )
}

// ---- The functions of rows that write fields
/// `lowercase()`, `parseFixedWidth()`, the flags of a number and the two beta functions.
pub open spec fn field_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    let name = call.name@;
    if name == "lowercase"@ {
        lowercase_means(query, before, call, depth, stage, after)
    } else if name == "parseFixedWidth"@ {
        fixed_width_means(query, before, call, depth, stage, after)
    } else if name == "bitfield:extractFlags"@ {
        extract_flags_means(query, before, call, depth, stage, after)
    } else if name == "bitfield:extractFlagsAsArray"@ {
        flags_array_means(query, before, call, depth, stage)
    } else if name == "beta:param"@ {
        param_means(call, stage)
    } else if name == "beta:repeating"@ {
        repeating_means(call, stage)
    } else {
        false
    }
}

// ---- Facts from the pages
// Small things that the pages say, proved of the definitions above.
/// "a mark such as `.` at the end of a value" is the vendor's.
proof fn fact_a_mark_at_the_end_of_a_value_is_the_vendors() {
    let s = seq!['a', '=', '1', '.'];
    reveal_with_fuel(run, 4);
    assert(s.skip(2) =~= seq!['1', '.']);
    assert(s.take(1) =~= seq!['a']);
    assert(kv_read(s, '=') is None);
}

/// The last pair of [`fact_words_are_left_out_and_quotes_taken_off`]: ` n='j d'`.
proof fn lemma_a_quoted_pair()
    ensures
        kv_read(seq![' ', 'n', '=', '\'', 'j', ' ', 'd', '\''], '=') == Some(
            seq![(seq!['n'], seq!['j', ' ', 'd'])],
        ),
{
    let u = seq![' ', 'n', '=', '\'', 'j', ' ', 'd', '\''];
    let v = u.skip(1);
    assert(v =~= seq!['n', '=', '\'', 'j', ' ', 'd', '\'']);
    reveal_with_fuel(run, 5);
    assert(run(v, |c: char| kv_word(c, '=')) == 1) by {
        assert(v.skip(1) =~= seq!['=', '\'', 'j', ' ', 'd', '\'']);
    }
    assert(v.take(1) =~= seq!['n']);
    let w = v.skip(2);
    assert(w =~= seq!['\'', 'j', ' ', 'd', '\'']);
    assert(run(w.skip(1), |c: char| c != '\'' && c != '\\') == 3) by {
        assert(w.skip(1) =~= seq!['j', ' ', 'd', '\'']);
        assert(w.skip(1).skip(1) =~= seq![' ', 'd', '\'']);
        assert(w.skip(1).skip(1).skip(1) =~= seq!['d', '\'']);
        assert(w.skip(1).skip(1).skip(1).skip(1) =~= seq!['\'']);
    }
    assert(w.subrange(1, 4) =~= seq!['j', ' ', 'd']);
    assert(kv_value(w, '=') == Some((seq!['j', ' ', 'd'], 5nat)));
    assert(w.skip(5) =~= Seq::<char>::empty());
    assert(kv_read(Seq::<char>::empty(), '=') == Some(Seq::<(Text, Text)>::empty()));
    assert(kv_read(v, '=') == Some(seq![(seq!['n'], seq!['j', ' ', 'd'])])) by {
        assert(seq![(seq!['n'], seq!['j', ' ', 'd'])] + Seq::<(Text, Text)>::empty() =~= seq![
            (seq!['n'], seq!['j', ' ', 'd']),
        ]);
    }
}

/// Words that are no pair are left out, and a value in quotes is its text: "creating new
/// user id=123, name='john doe'" gives `id` and `name` (functions-kvparse), here
/// `u i=1, n='j d'`.
proof fn fact_words_are_left_out_and_quotes_taken_off()
    ensures
        kv_read(seq!['u', ' ', 'i', '=', '1', ',', ' ', 'n', '=', '\'', 'j', ' ', 'd', '\''], '=')
            == Some(seq![(seq!['i'], seq!['1']), (seq!['n'], seq!['j', ' ', 'd'])]),
{
    let s = seq!['u', ' ', 'i', '=', '1', ',', ' ', 'n', '=', '\'', 'j', ' ', 'd', '\''];
    let u = seq![' ', 'n', '=', '\'', 'j', ' ', 'd', '\''];
    lemma_a_quoted_pair();
    reveal_with_fuel(run, 3);
    let t = seq!['i', '=', '1', ',', ' ', 'n', '=', '\'', 'j', ' ', 'd', '\''];
    let r = t.skip(2);
    assert(r =~= seq!['1', ',', ' ', 'n', '=', '\'', 'j', ' ', 'd', '\'']);
    assert(run(t, |c: char| kv_word(c, '=')) == 1) by {
        assert(t.skip(1) =~= seq!['=', '1', ',', ' ', 'n', '=', '\'', 'j', ' ', 'd', '\'']);
    }
    assert(t.take(1) =~= seq!['i']);
    assert(run(r, |c: char| kv_bare(c, '=')) == 1) by {
        assert(r.skip(1) =~= seq![',', ' ', 'n', '=', '\'', 'j', ' ', 'd', '\'']);
    }
    assert(r.take(1) =~= seq!['1']);
    assert(kv_value(r, '=') == Some((seq!['1'], 2nat)));
    assert(r.skip(2) =~= u);
    assert(kv_read(t, '=') == Some(seq![(seq!['i'], seq!['1']), (seq!['n'], seq!['j', ' ', 'd'])]))
        by {
        assert(seq![(seq!['i'], seq!['1'])] + seq![(seq!['n'], seq!['j', ' ', 'd'])] =~= seq![
            (seq!['i'], seq!['1']),
            (seq!['n'], seq!['j', ' ', 'd']),
        ]);
    }
    let after = s.skip(1);
    assert(after =~= seq![' '] + t);
    assert(after.skip(1) =~= t);
    assert(kv_read(after, '=') == kv_read(t, '='));
    assert(run(s, |c: char| kv_word(c, '=')) == 1) by {
        assert(s.skip(1) =~= after);
    }
}

/// Without `trim`, "the quotation mark after the space does not start a quoted value"
/// (functions-parsecsv): `a, "b` is `a` and ` "b`.
proof fn fact_a_quote_after_a_space_is_written_text() {
    let s = seq!['a', ',', ' ', '"', 'b'];
    reveal_with_fuel(run, 4);
    reveal_with_fuel(csv_read, 3);
    assert(s.skip(0) =~= s);
    assert(s.take(1) =~= seq!['a']);
    let t = s.skip(2);
    assert(t =~= seq![' ', '"', 'b']);
    assert(t.skip(0) =~= t);
    assert(t.take(3) =~= t);
    assert(csv_value(t, ',', false) == Some(((t, false), 3nat)));
    assert(csv_read(s, ',', false) == Some(seq![(seq!['a'], false), (t, false)])) by {
        assert(seq![(seq!['a'], false)] + seq![(t, false)] =~= seq![
            (seq!['a'], false),
            (t, false),
        ]);
    }
}

/// With `trim`, "spaces around the separation character ... are ignored, but retained
/// within quoted columns" (functions-parsecsv): ` " b " ` is ` b `, in quotes.
proof fn fact_trim_keeps_the_spaces_in_quotes()
    ensures
        csv_read(seq![' ', '"', ' ', 'b', ' ', '"', ' '], ',', true) == Some(
            seq![(seq![' ', 'b', ' '], true)],
        ),
{
    let s = seq![' ', '"', ' ', 'b', ' ', '"', ' '];
    let t = s.skip(1);
    assert(t =~= seq!['"', ' ', 'b', ' ', '"', ' ']);
    assert(run(s, |c: char| c == ' ') == 1) by {
        reveal_with_fuel(run, 2);
        assert(s.skip(1) =~= t);
    }
    let inner = t.skip(1);
    assert(inner =~= seq![' ', 'b', ' ', '"', ' ']);
    assert(run(inner, |c: char| c != '"') == 3) by {
        reveal_with_fuel(run, 4);
        assert(inner.skip(1) =~= seq!['b', ' ', '"', ' ']);
        assert(inner.skip(1).skip(1) =~= seq![' ', '"', ' ']);
        assert(inner.skip(1).skip(1).skip(1) =~= seq!['"', ' ']);
    }
    let tail = t.skip(5);
    assert(tail =~= seq![' ']);
    assert(run(tail, |c: char| c == ' ') == 1) by {
        reveal_with_fuel(run, 2);
        assert(tail.skip(1) =~= Seq::<char>::empty());
    }
    assert(t.subrange(1, 4) =~= seq![' ', 'b', ' ']);
    assert(csv_value(s, ',', true) == Some(((seq![' ', 'b', ' '], true), 7nat)));
}

} // verus!
