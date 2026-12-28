//! What the terms of a `search` mean: for which events a condition holds, and which
//! window its times set.
//!
//! "Profile" quotes `data/catalogs/spl/mir/profile.toml`, "cases" are those of
//! `tests/cases/spl.json`, and "#5529" and "#5530" are issues of opentidehq/opentide
//! that record what Splunk Enterprise 10.6.1 answered.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::{On, field, plain as as_splunk_has, whole_row, zone_of};
#[cfg(verus_keep_ghost)]
use crate::glob::{self, Part};
#[cfg(verus_keep_ghost)]
use crate::told::{says_so, there};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{number, real_times};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    civil, day_number, digits_value, fold, leading, month_days, read_fraction,
    read_number,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, key, keys, listed, one, texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::shown_at;
use vstd::prelude::*;

verus! {

// ---- Boxes
/// What only Splunk can say of an event: "a box". It is asked of the row and of the
/// part as it is written.
pub open spec fn splunk_says(on: On, name: Text, written: Text) -> bool {
    says_so(on.env, name, seq![whole_row(on), Value::Str(written)])
}

/// "A macro that nobody gave" may stand for any terms: a box of its name, with what
/// it is given.
pub(in crate::spl) open spec fn macro_says(on: On, of: plain::Called) -> bool {
    says_so(
        on.env,
        of.name@,
        match of.given {
            Some(given) => seq![whole_row(on), Value::Str(given@)],
            None => seq![whole_row(on)],
        },
    )
}

// ---- What tells one box from another
/// A macro's call as a box is given it.
pub(in crate::spl) open spec fn call_shown(of: plain::Called) -> Value {
    Value::List(
        seq![
            Value::Str(of.name@),
            match of.given {
                Some(given) => Value::Str(given@),
                None => Value::Missing,
            },
        ],
    )
}

/// Where a part is written, for one whose text the tree does not have.
pub(in crate::spl) open spec fn place(at: plain::At) -> Value {
    Value::List(seq![Value::Int(at.span.start as int), Value::Int(at.span.end as int)])
}

/// One value of the list of `IN` as a box is given it.
pub(in crate::spl) open spec fn given_shown(value: plain::Given, at: plain::At) -> Value {
    match value {
        plain::Given::Written(w) => Value::Str(w@),
        plain::Given::Macro(called) => call_shown(called),
        plain::Given::Unread(written) => Value::Str(written@),
        plain::Given::List => place(at),
    }
}

/// A whole `IN` as a box is given it: its field and its values, or its place where a
/// macro stands for the list.
pub(in crate::spl) open spec fn among_shown(of: plain::Among, at: plain::At) -> Value {
    Value::List(
        seq![
            match of.field {
                Some(name) => Value::Str(name@),
                None => Value::Missing,
            },
            match of.values {
                Some(values) => Value::List(
                    Seq::new(values@.len(), |i: int| given_shown(values@[i].0, values@[i].1)),
                ),
                None => place(at),
            },
        ],
    )
}

/// What a condition says, as a box of a whole search is given it.
pub(in crate::spl) open spec fn condition_shown(of: plain::Asked) -> Value
    decreases of,
{
    match of.asks {
        plain::Asks::All(parts) => Value::List(
            seq![
                Value::Str("AND"@),
                Value::List(
                    Seq::new(
                        parts@.len(),
                        |i: int|
                            if 0 <= i < parts@.len() {
                                condition_shown(parts@[i])
                            } else {
                                Value::Missing
                            },
                    ),
                ),
            ],
        ),
        plain::Asks::Any(parts) => Value::List(
            seq![
                Value::Str("OR"@),
                Value::List(
                    Seq::new(
                        parts@.len(),
                        |i: int|
                            if 0 <= i < parts@.len() {
                                condition_shown(parts@[i])
                            } else {
                                Value::Missing
                            },
                    ),
                ),
            ],
        ),
        plain::Asks::Not(part) => Value::List(seq![Value::Str("NOT"@), condition_shown(*part)]),
        plain::Asks::Compare(c) => Value::Str(c.text@),
        plain::Asks::Among(a) => among_shown(a, of.at),
        plain::Asks::Word(written) => Value::Str(written@),
        plain::Asks::Directive(d) => Value::Str(d.text@),
        plain::Asks::Macro(called) => call_shown(called),
        plain::Asks::Rows(_, written) => Value::Str(written@),
        plain::Asks::Unread(written) => Value::Str(written@),
    }
}

/// A search as a box of it is given it: the words of its window, and its condition.
pub(in crate::spl) open spec fn search_shown(of: plain::Search) -> Value {
    Value::List(
        seq![
            Value::List(
                Seq::new(
                    of.times@.len(),
                    |i: int|
                        Value::List(
                            seq![Value::Str(of.times@[i].word@), Value::Str(of.times@[i].value@)],
                        ),
                ),
            ),
            match of.terms {
                Some(terms) => condition_shown(terms),
                None => Value::Missing,
            },
        ],
    )
}

// ---- What a text of the search says
/// A text as Splunk reads it: without the quotes around its parts, `\\` and `\"` as
/// one character, and "a backslash before anything but `\` and `"` is dropped, in a
/// word as in a value" (#5529).
pub open spec fn spoken(s: Text) -> Text
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == '\\' && s.len() > 1 {
        seq![s[1]] + spoken(s.skip(2))
    } else if s[0] == '"' {
        spoken(s.skip(1))
    } else {
        seq![s[0]] + spoken(s.skip(1))
    }
}

/// Whether a value of the search is written in quotes: "in quotes it is a text"
/// (profile, "conversion").
pub open spec fn quoted(s: Text) -> bool {
    s.len() > 0 && s[0] == '"'
}

/// The parts of a text with wildcards: `*` is any run, and every other character is
/// itself. `search` has no `?`.
pub open spec fn starred(t: Text) -> Seq<Part> {
    t.map_values(
        |c: char|
            if c == '*' {
                Part::Run
            } else {
                Part::Is(seq![c])
            },
    )
}

// ---- A field and a value
/// Whether one of a field's values is so: "a test is true when one value matches"
/// (profile, "lists").
pub open spec fn some_value(v: Value, so: spec_fn(Value) -> bool) -> bool {
    exists|i: int| 0 <= i < listed(one(v)).len() && so(#[trigger] listed(one(v))[i])
}

/// The text of one value, a time being its seconds. "Fields are texts" (profile,
/// "fields"), so a pattern reads a number as its text (cases "a pattern reads a
/// number" and "a wildcard reads a number as its text").
pub open spec fn text_of(x: Value) -> Option<Text> {
    as_text(as_splunk_has(x))
}

/// Whether a value of the search is a network, `10.0.0.0/8`: an address with the
/// length of a prefix.
pub open spec fn is_network(t: Text) -> bool {
    read_network(t) matches Some((_, _, Some(_)))
}

/// Whether one value of a field is the value of the search, which is no `*` alone.
pub open spec fn one_is(x: Value, t: Text, in_quotes: bool) -> bool {
    // not measured: `u=""`, and a number past every double, `u=1e400`.
    if is_network(t) {
        // Page of `search`, "CIDR matching": `ip="10.10.10.0/24"`, also in quotes.
        in_network(as_splunk_has(x), Value::Str(t)) is True
    } else if !in_quotes && read_number(t) is Some && number(as_splunk_has(x)) is Some {
        // "`search u=10` keeps 10, 010, 10.0 and 1e1, `search u="10"` keeps 10".
        key(number(as_splunk_has(x))->0) == key(read_number(t)->0)
    } else {
        // "`search` compares texts without the case of A to Z alone ... also in
        // globs" (profile, "letter case").
        text_of(x) matches Some(s) && glob::is_like(Value::Str(s), starred(t), Case::Ascii)
    }
}

// ---- A `*` inside a text
/// Whether a pattern has more than `*`s.
pub open spec fn more_than_stars(t: Text) -> bool {
    exists|i: int| 0 <= i < t.len() && #[trigger] t[i] != '*'
}

/// Whether a whole text fits a pattern where no `*` inside the pattern runs over a
/// breaker. A `*` at its start or end runs over anything. `after` says that a character
/// other than `*` is behind.
pub open spec fn lined_up(s: Text, t: Text, after: bool) -> bool
    decreases s.len() + t.len(),
{
    if t.len() == 0 {
        s.len() == 0
    } else if t[0] == '*' {
        lined_up(s, t.skip(1), after) || (s.len() > 0 && !(after && more_than_stars(t) && (
        major_mark(s[0]) || minor_mark(s[0]))) && lined_up(s.skip(1), t, after))
    } else {
        s.len() > 0 && s[0] == t[0] && lined_up(s.skip(1), t.skip(1), true)
    }
}

/// Whether a value fits the value of the search only where a `*` inside it runs over
/// punctuation. The page "Wildcards" says that such a search "might cause inconsistent
/// results. This is especially true if the string contains punctuation", and that
/// `productID=S*G01` finds no `SC-MG-G01`, since no segment of it starts with S and
/// ends with G01. What it finds hangs on how the event was indexed, so it is Splunk's
/// to say.
pub open spec fn across(x: Value, t: Text, in_quotes: bool) -> bool {
    &&& t.contains('*')
    &&& one_is(x, t, in_quotes)
    // not measured: `S*G01` on `SC-MG-G01`.
    &&& text_of(x) matches Some(s) && !lined_up(fold(Case::Ascii, s), fold(Case::Ascii, t), false)
}

/// `field=value`. `field=*` is true of any value, also an empty text: "`""` is a
/// value: `u=*` keeps it" (profile, "missing").
pub open spec fn equals(on: On, name: Text, t: Text, in_quotes: bool) -> bool {
    let v = field(on, name);
    if t == seq!['*'] {
        there(v)
    } else {
        some_value(
            v,
            |x: Value|
                if across(x, t, in_quotes) {
                    says_so(
                        on.env,
                        "search"@,
                        seq![whole_row(on), Value::Str(name), Value::Str(t), x],
                    )
                } else {
                    one_is(x, t, in_quotes)
                },
        )
    }
}

/// Whether two texts or numbers stand as a sign of order asks.
pub(in crate::spl) open spec fn stands(sign: plain::Sign, of: Order) -> bool {
    match sign {
        plain::Sign::Lt => of is Before,
        plain::Sign::Le => !(of is After),
        plain::Sign::Gt => of is After,
        _ => !(of is Before),
    }
}

/// `field<value` and the other orders. A field that is not there is undecided, so
/// that `NOT` drops the row too (profile, "missing"; case "NOT of an order wants the
/// field"). "An order compared with a list is false" (profile, "lists"). Two numbers
/// are compared as numbers, and other values as texts (page of `search`,
/// "comparison-operator"), "without the case of A to Z" (profile, "letter case"). A
/// `*` is a character here (#5529).
pub(in crate::spl) open spec fn ordered(
    on: On,
    name: Text,
    sign: plain::Sign,
    t: Text,
    in_quotes: bool,
) -> Truth {
    let v = field(on, name);
    // not measured: `n<"5"`, `u<5` on an empty value, and the letter case of an order.
    if !there(v) {
        Truth::Unknown
    } else if listed(one(v)).len() != 1 {
        Truth::False
    } else {
        let x = as_splunk_has(listed(one(v))[0]);
        if !in_quotes && read_number(t) is Some && number(x) is Some {
            said(stands(sign, keys(key(number(x)->0), key(read_number(t)->0))))
        } else {
            match as_text(x) {
                Some(s) => said(stands(sign, texts(fold(Case::Ascii, s), fold(Case::Ascii, t)))),
                None => Truth::False,
            }
        }
    }
}

/// A truth that is decided.
pub open spec fn said(b: bool) -> Truth {
    if b {
        Truth::True
    } else {
        Truth::False
    }
}

/// The names that are no field: the page of `search` calls them search modifiers,
/// which ask what only the tenant knows. So does a name with a `*`, of which no page
/// says which fields it reads.
pub open spec fn no_field(name: Text) -> bool {
    ||| name == "savedsearch"@
    ||| name == "savedsplunk"@
    ||| name == "eventtypetag"@
    ||| name == "hosttag"@
    ||| name.len() >= 5 && name.take(5) == "tag::"@
    ||| name.contains('*')
}

/// The words that set the window and are read here, "in small letters only":
/// `Earliest` is a field (#5530).
pub open spec fn known_word(word: Text) -> bool {
    word == "earliest"@ || word == "latest"@ || word == "_index_earliest"@ || word
        == "_index_latest"@
}

/// The older words that set the window too (#5530; page "Time modifiers").
pub open spec fn older_word(word: Text) -> bool {
    ||| word == "starttime"@ || word == "endtime"@ || word == "timeformat"@
    ||| word == "starttimeu"@ || word == "endtimeu"@
    ||| word == "daysago"@ || word == "hoursago"@ || word == "minutesago"@ || word == "monthsago"@
    ||| word == "startdaysago"@ || word == "starthoursago"@
    ||| word == "startminutesago"@ || word == "startmonthsago"@
    ||| word == "enddaysago"@ || word == "endhoursago"@
    ||| word == "endminutesago"@ || word == "endmonthsago"@
    ||| word == "searchtimespandays"@ || word == "searchtimespanhours"@
    ||| word == "searchtimespanminutes"@ || word == "searchtimespanmonths"@
}

/// A name that is a word of the window and no field.
pub open spec fn window_word(name: Text) -> bool {
    known_word(name) || older_word(name)
}

/// `field sign value` where the value is written. "`search`: a test of a field that
/// is not there is false, written `=` or `!=`" (profile, "missing"), so `!=` wants
/// the field, and is true "when none" of its values matches (profile, "lists").
pub(in crate::spl) open spec fn compared(
    on: On,
    name: Text,
    sign: plain::Sign,
    value: Text,
) -> Truth {
    let (t, in_quotes) = (spoken(value), quoted(value));
    match sign {
        plain::Sign::Eq => said(equals(on, name, t, in_quotes)),
        plain::Sign::Ne => said(there(field(on, name)) && !equals(on, name, t, in_quotes)),
        _ => ordered(on, name, sign, t, in_quotes),
    }
}

/// A comparison. One that lacks a part, one whose value is not a word, a number or a
/// text, and one with a word of the window (`earliest!=-1h`, `hoursago=2`, #5530) are
/// Splunk's to say.
pub(in crate::spl) open spec fn comparison(on: On, of: plain::Compare) -> Truth {
    match (of.field, of.sign, of.value) {
        (Some(name), Some(sign), Some(value)) => if of.is_time || window_word(name@) || no_field(
            name@,
        ) {
            said(splunk_says(on, "search"@, of.text@))
        } else {
            match value {
                plain::Given::Written(w) => compared(on, name@, sign, w@),
                // A macro as a value is asked with its field, by the whole comparison.
                _ => said(splunk_says(on, "search"@, of.text@)),
            }
        },
        _ => said(splunk_says(on, "search"@, of.text@)),
    }
}

/// One value of the list of `IN`. What is not written is asked with its field.
pub(in crate::spl) open spec fn listed_is(
    on: On,
    name: Text,
    value: plain::Given,
    at: plain::At,
) -> bool {
    match value {
        plain::Given::Written(w) => equals(on, name, spoken(w@), quoted(w@)),
        _ => says_so(
            on.env,
            "IN value"@,
            seq![whole_row(on), Value::Str(name), given_shown(value, at)],
        ),
    }
}

/// `field IN (a, b)` is `field=a OR field=b` (page of `search`, "Filter using the IN
/// operator", with wildcards). A list that a macro stands for is Splunk's to say.
/// `at` is where the term is.
pub(in crate::spl) open spec fn among(on: On, of: plain::Among, at: plain::At) -> bool {
    match (of.field, of.values) {
        (Some(name), Some(values)) if !no_field(name@) && !window_word(name@) => exists|i: int|
            0 <= i < values@.len() && listed_is(on, name@, (#[trigger] values@[i]).0, values@[i].1),
        _ => says_so(on.env, "IN"@, seq![whole_row(on), among_shown(of, at)]),
    }
}

// ---- The words of an event
/// A major breaker of one character: those of segmenters.conf, and "every character
/// beyond ASCII and every control character" (#5529).
pub open spec fn major_mark(c: char) -> bool {
    ||| c == ' ' || c == '[' || c == ']' || c == '<' || c == '>' || c == '(' || c == ')'
    ||| c == '{' || c == '}' || c == '|' || c == '!' || c == ';' || c == ',' || c == '\''
    ||| c == '"' || c == '*' || c == '&' || c == '?' || c == '+'
    ||| (c as u32) < 0x20
    ||| (c as u32) >= 0x7f
}

/// A minor breaker: `/ : = @ . - $ # % \ _` (segmenters.conf, `MINOR`).
pub open spec fn minor_mark(c: char) -> bool {
    ||| c == '/' || c == ':' || c == '=' || c == '@' || c == '.' || c == '-' || c == '$'
    ||| c == '#' || c == '%' || c == '\\' || c == '_'
}

/// The major breakers of three characters that begin with `%`, in small letters.
pub open spec fn coded(s: Text) -> bool {
    ||| s == "%21"@ || s == "%26"@ || s == "%3b"@ || s == "%7c"@ || s == "%20"@
    ||| s == "%2b"@ || s == "%3d"@ || s == "%5d"@ || s == "%5b"@ || s == "%3a"@
    ||| s == "%0a"@ || s == "%2c"@ || s == "%28"@ || s == "%29"@
}

/// How long the major breaker of several characters is that stands at a place; 0
/// where none does. "In either letter case" (#5529).
pub open spec fn long_breaker(s: Text, at: int) -> int {
    if 0 <= at && at + 2 <= s.len() && s[at] == '-' && s[at + 1] == '-' {
        2
    } else if 0 <= at && at + 5 <= s.len() && (fold(Case::Ascii, s.subrange(at, at + 5)) == "%2526"@
        || fold(Case::Ascii, s.subrange(at, at + 5)) == "%2520"@) {
        5
    } else if 0 <= at && at + 3 <= s.len() && coded(fold(Case::Ascii, s.subrange(at, at + 3))) {
        3
    } else {
        0
    }
}

/// Whether, reading from `from`, a breaker of several characters begins before `at`
/// and ends at `at` or after it. They are read from the left, so that `---` is `--`
/// and `-`: each is where it starts and where it ends.
pub open spec fn spanned(s: Text, from: int, at: int) -> Option<(int, int)>
    decreases s.len() - from,
{
    if from < 0 || from >= at || from >= s.len() {
        None
    } else {
        let long = long_breaker(s, from);
        if long > 0 {
            if at <= from + long {
                Some((from, from + long))
            } else {
                spanned(s, from + long, at)
            }
        } else {
            spanned(s, from + 1, at)
        }
    }
}

/// Whether a place is within a breaker of several characters: "no word begins or ends
/// inside it" (#5529).
pub open spec fn within(s: Text, at: int) -> bool {
    spanned(s, 0, at) matches Some((_, end)) && at < end
}

/// Whether a breaker of several characters ends at a place.
pub open spec fn closes(s: Text, at: int) -> bool {
    spanned(s, 0, at) matches Some((_, end)) && at == end
}

/// Whether the character at a place belongs to a major breaker.
pub open spec fn is_major(s: Text, at: int) -> bool {
    major_mark(s[at]) || within(s, at) || long_breaker(s, at) > 0
}

/// Whether the character at a place is a breaker by itself, or starts one.
pub open spec fn breaks_at(s: Text, at: int) -> bool {
    0 <= at < s.len() && (major_mark(s[at]) || minor_mark(s[at]))
}

/// Where a word or a phrase may be found from: "where no word crosses its ends"
/// (profile, "words"), and "a word may begin just after" a breaker of several
/// characters (#5529). With `term`, only after a major breaker.
pub open spec fn may_begin(s: Text, at: int, term: bool) -> bool {
    &&& !within(s, at)
    &&& {
        ||| at == 0
        ||| closes(s, at)
        ||| if term {
            major_mark(s[at - 1])
        } else {
            at == s.len() || breaks_at(s, at) || breaks_at(s, at - 1)
        }
    }
}

/// Where it may be found to. After a breaker of several characters a word ends only
/// where another breaker follows: `"a%20"` "finds `a%20-b` but not `a%20b`" (#5529).
pub open spec fn may_end(s: Text, at: int, term: bool) -> bool {
    &&& !within(s, at)
    &&& {
        ||| at == s.len()
        ||| if term {
            major_mark(s[at]) || long_breaker(s, at) > 0
        } else {
            at == 0 || breaks_at(s, at) || (breaks_at(s, at - 1) && !closes(s, at))
        }
    }
}

/// Whether a pattern stands in a text from a place on, to where a word may end. A `*`
/// is any run of characters of no major breaker, for a word of the index has none.
/// With `term`, the pattern has no major breaker and ends before one.
pub open spec fn stands_from(s: Text, at: int, pattern: Text, term: bool) -> bool
    decreases pattern.len(), s.len() - at,
{
    if at < 0 || at > s.len() {
        false
    } else if pattern.len() == 0 {
        may_end(s, at, term)
    } else if pattern[0] == '*' {
        stands_from(s, at, pattern.skip(1), term) || (at < s.len() && !is_major(s, at)
            && stands_from(s, at + 1, pattern, term))
    } else {
        at < s.len() && s[at] == pattern[0] && !(term && is_major(s, at)) && stands_from(
            s,
            at + 1,
            pattern.skip(1),
            term,
        )
    }
}

/// Whether a pattern stands from a place on with the pieces between its breakers kept
/// whole: a `*` does not run over a minor breaker. With `piece`, the pattern is one
/// such piece: no breaker is in it, and no `*` of it runs over one. Without, a `*` at
/// the start or the end runs as in [`stands_from`].
pub open spec fn held_from(s: Text, at: int, pattern: Text, after: bool, piece: bool) -> bool
    decreases pattern.len(), s.len() - at,
{
    if at < 0 || at > s.len() {
        false
    } else if pattern.len() == 0 {
        may_end(s, at, false)
    } else if pattern[0] == '*' {
        let held = piece || (after && more_than_stars(pattern));
        held_from(s, at, pattern.skip(1), after, piece) || (at < s.len() && !is_major(s, at) && !(
        held && minor_mark(s[at])) && held_from(s, at + 1, pattern, after, piece))
    } else {
        at < s.len() && s[at] == pattern[0] && !(piece && (is_major(s, at) || minor_mark(s[at])))
            && held_from(s, at + 1, pattern.skip(1), true, piece)
    }
}

/// Whether a text has a pattern so, from where a word may begin.
pub open spec fn held_in(s: Text, pattern: Text, piece: bool) -> bool {
    exists|at: int|
        0 <= at <= s.len() && may_begin(s, at, false) && #[trigger] held_from(
            s,
            at,
            pattern,
            false,
            piece,
        )
}

/// Whether a text has a word, a phrase or a term. A term with a minor breaker is
/// bounded by major breakers alone: that is what was measured. One without "only
/// works for terms that are bounded by major or minor breakers" (page "Use CASE() and
/// TERM() to match phrases"), so it is also one of the pieces of a word.
pub open spec fn found(s: Text, pattern: Text, term: bool) -> bool {
    ||| exists|at: int|
        0 <= at <= s.len() && may_begin(s, at, term) && #[trigger] stands_from(
            s,
            at,
            pattern,
            term,
        )
    // not measured: a term without a minor breaker inside a longer word. The page of
    // `search` says that "TERM does not work for terms that are not bounded by major
    // breakers", where it speaks of terms with minor ones.
    ||| term && !has_minor(pattern) && held_in(s, pattern, true)
}

/// Whether the event's text has it. "When searching for strings and quoted strings
/// ... Splunk software searches the _raw field" (page of `search`).
pub open spec fn in_event(on: On, pattern: Text, case: Case, term: bool) -> bool {
    some_value(
        field(on, "_raw"@),
        |x: Value| text_of(x) matches Some(s) && found(fold(case, s), fold(case, pattern), term),
    )
}

/// A word or a phrase, or what `CASE` holds. Where it is found only with a `*` inside
/// it running over a minor breaker, it is Splunk's to say, as for a value: the page
/// speaks of "the middle of a word or string" (see [`across`]).
pub open spec fn worded(on: On, pattern: Text, case: Case, written: Text) -> bool {
    let plainly = in_event(on, pattern, case, false);
    let held = some_value(
        field(on, "_raw"@),
        |x: Value| text_of(x) matches Some(s) && held_in(fold(case, s), fold(case, pattern), false),
    );
    if plainly && !held {
        splunk_says(on, "search"@, written)
    } else {
        plainly
    }
}

/// A word or a phrase, in any case. `""` asks nothing: "every event has" it (profile,
/// "words"). `*` alone asks nothing either.
pub open spec fn word(on: On, written: Text) -> bool {
    let w = spoken(written);
    !more_than_stars(w) || worded(on, w, Case::Ascii, written)
}

/// Whether a text has a minor breaker.
pub open spec fn has_minor(t: Text) -> bool {
    exists|i: int| 0 <= i < t.len() && minor_mark(#[trigger] t[i])
}

/// `TERM(x)` and `CASE(x)`. What bounds a term is said at [`found`]. "`TERM()` and
/// `CASE()` ask nothing" (profile, "words"); "`CASE(x)` is exact" (profile, "letter
/// case"). In a `search` further down a `TERM` with a minor breaker "is a phrase",
/// and Splunk may move it into the first search, "so there it is best a box"
/// (#5529): where a term and a phrase differ there, Splunk says.
pub(in crate::spl) open spec fn directive(on: On, of: plain::Directive, later: bool) -> bool {
    match of.inside {
        None => splunk_says(on, "search"@, of.text@),
        Some(inside) => {
            let w = spoken(inside@);
            if w.len() == 0 {
                true
            } else if of.is_term {
                let apart = in_event(on, w, Case::Ascii, true);
                // not measured: a later `TERM` with a major breaker, which differs too.
                if later && apart != in_event(on, w, Case::Ascii, false) {
                    splunk_says(on, "search"@, of.text@)
                } else {
                    apart
                }
            } else {
                worded(on, w, Case::Exact, of.text@)
            }
        },
    }
}

// ---- A subsearch
/// The rows that a subsearch gives, in their order. Said elsewhere.
pub uninterp spec fn results(on: On, of: plain::Pipeline) -> Seq<Record>;

/// The name in the search of a column of a module: one `$` less where it has two.
pub open spec fn name_of(column: Text) -> Text {
    if column.len() > 0 && column[0] == '$' {
        column.skip(1)
    } else {
        column
    }
}

/// Whether a column of a subsearch's row makes a term: it has a value, and its name
/// does not begin with `_`, which the command `format` leaves out (page "Change the
/// format of subsearch results"), `_index_earliest` too.
pub open spec fn makes_term(c: (Text, Value)) -> bool {
    // not measured: what an empty text in a row asks.
    !(c.0.len() > 0 && c.0[0] == '_') && there(c.1)
}

/// Whether a column gives its value as search text, without its name: one named
/// `search` or `query` (page "Change the format of subsearch results").
pub open spec fn gives_text(name: Text) -> bool {
    name == "search"@ || name == "query"@
}

/// A character of a plain word of a search.
pub open spec fn plain_mark(c: char) -> bool {
    ||| 'a' <= c && c <= 'z'
    ||| 'A' <= c && c <= 'Z'
    ||| '0' <= c && c <= '9'
    ||| c == '_' || c == '.' || c == '-'
}

/// A text that is one plain word of a search, and no connective.
pub open spec fn plain_word(t: Text) -> bool {
    &&& t.len() > 0
    &&& forall|i: int| 0 <= i < t.len() ==> plain_mark(#[trigger] t[i])
    &&& t != "AND"@ && t != "OR"@ && t != "NOT"@
}

/// The word that such a column puts into the search, where it is one plain word.
/// "For multivalue fields, when you use the search field name, the first value of the
/// field is used" (the same page), which says nothing of the kind for `query`.
pub open spec fn word_given(name: Text, v: Value) -> Option<Text> {
    let all = listed(one(v));
    if all.len() == 0 || (name != "search"@ && all.len() != 1) {
        None
    } else {
        match text_of(all[0]) {
            Some(t) => if plain_word(t) {
                Some(t)
            } else {
                None
            },
            None => None,
        }
    }
}

/// The term that a column makes: `name="value"`, one of them for a list, or its plain
/// word. A name that is no field, a word of the window, and search text that is more
/// than a plain word are Splunk's to say.
pub open spec fn column_holds(on: On, c: (Text, Value)) -> bool {
    let name = name_of(c.0);
    if gives_text(name) && word_given(name, c.1) is Some {
        in_event(on, word_given(name, c.1)->0, Case::Ascii, false)
    } else if gives_text(name) || window_word(name) || no_field(name) {
        says_so(on.env, "search"@, seq![whole_row(on), Value::Str(name), c.1])
    } else {
        some_value(c.1, |x: Value| text_of(x) matches Some(t) && equals(on, name, t, true))
    }
}

/// A row is all of its terms: none where it has no column.
pub open spec fn row_holds(on: On, row: Record) -> bool {
    let of = visible(row).filter(|c: (Text, Value)| makes_term(c));
    of.len() > 0 && forall|i: int| 0 <= i < of.len() ==> column_holds(on, #[trigger] of[i])
}

/// Whether a column of a subsearch may set the window: its name is a word of the
/// window, which `format` writes as `earliest="…"` (#5530), or it gives search text
/// that is more than a plain word, which may hold such a word.
pub open spec fn may_set_window(c: (Text, Value)) -> bool {
    let name = name_of(c.0);
    window_word(name) || (gives_text(name) && word_given(name, c.1) is None)
}

/// Whether one of a subsearch's first 10000 rows has such a column.
pub open spec fn rows_set_window(rows: Seq<Record>) -> bool {
    exists|i: int, j: int|
        0 <= i < rows.len() && i < 10000 && 0 <= j < visible(rows[i]).len() && makes_term(
            #[trigger] visible(rows[i])[j],
        ) && may_set_window(visible(rows[i])[j])
}

/// The condition that a subsearch is: one of its rows. None where it gives no row.
/// "A subsearch gives 10000 rows" (profile, "limits").
pub open spec fn some_row(on: On, rows: Seq<Record>) -> bool {
    exists|i: int| 0 <= i < rows.len() && i < 10000 && row_holds(on, #[trigger] rows[i])
}

// ---- A condition
/// What a condition is for an event. "`NOT` keeps the row" without the field, but
/// "an order is undecided there: `NOT n<3` is `n>=3`, and drops the row too"
/// (profile, "missing"): so the connectives are those of three values. `later` says
/// that the `search` is not the one that reads the index.
pub(in crate::spl) open spec fn truth_of(on: On, of: plain::Asked, later: bool) -> Truth
    decreases of,
{
    match of.asks {
        plain::Asks::All(parts) => if exists|i: int|
            0 <= i < parts@.len() && truth_of(on, #[trigger] parts@[i], later) is False {
            Truth::False
        } else if exists|i: int|
            0 <= i < parts@.len() && truth_of(on, #[trigger] parts@[i], later) is Unknown {
            Truth::Unknown
        } else {
            Truth::True
        },
        plain::Asks::Any(parts) => if exists|i: int|
            0 <= i < parts@.len() && truth_of(on, #[trigger] parts@[i], later) is True {
            Truth::True
        } else if exists|i: int|
            0 <= i < parts@.len() && truth_of(on, #[trigger] parts@[i], later) is Unknown {
            Truth::Unknown
        } else {
            Truth::False
        },
        plain::Asks::Not(part) => not(truth_of(on, *part, later)),
        plain::Asks::Compare(c) => comparison(on, c),
        plain::Asks::Among(a) => said(among(on, a, of.at)),
        plain::Asks::Word(written) => said(word(on, written@)),
        plain::Asks::Directive(d) => said(directive(on, d, later)),
        plain::Asks::Macro(called) => said(macro_says(on, called)),
        plain::Asks::Rows(pipeline, written) => said(
            match pipeline {
                Some(p) => some_row(on, results(on, p)),
                None => splunk_says(on, "search"@, written@),
            },
        ),
        plain::Asks::Unread(written) => said(splunk_says(on, "search"@, written@)),
    }
}

/// Whether a condition of the search that reads the index holds.
pub(in crate::spl) open spec fn holds(on: On, of: plain::Asked) -> bool {
    truth_of(on, of, false) is True
}

/// The same of a `search` further down, which differs for `TERM` alone.
pub(in crate::spl) open spec fn later_holds(on: On, of: plain::Asked) -> bool {
    truth_of(on, of, true) is True
}

// ---- The window
/// A second in nanoseconds.
pub open spec fn nanos() -> int {
    1_000_000_000
}

/// What a unit of a time modifier moves.
pub ghost enum Unit {
    /// A fixed length, in nanoseconds: seconds, minutes and hours.
    Fixed(int),
    /// Days of the user's calendar.
    Days(int),
    /// Months of it.
    Months(int),
}

/// The units and their spellings (page "Time modifiers"). Those below a second are
/// for metrics alone and are not read here.
pub open spec fn unit(s: Text) -> Option<Unit> {
    if s == "s"@ || s == "sec"@ || s == "secs"@ || s == "second"@ || s == "seconds"@ {
        Some(Unit::Fixed(nanos()))
    } else if s == "m"@ || s == "min"@ || s == "mins"@ || s == "minute"@ || s == "minutes"@ {
        Some(Unit::Fixed(60 * nanos()))
    } else if s == "h"@ || s == "hr"@ || s == "hrs"@ || s == "hour"@ || s == "hours"@ {
        Some(Unit::Fixed(3600 * nanos()))
    } else if s == "d"@ || s == "day"@ || s == "days"@ {
        Some(Unit::Days(1))
    } else if s == "w"@ || s == "week"@ || s == "weeks"@ {
        Some(Unit::Days(7))
    } else if s == "mon"@ || s == "month"@ || s == "months"@ {
        Some(Unit::Months(1))
    } else if s == "q"@ || s == "qtr"@ || s == "qtrs"@ || s == "quarter"@ || s == "quarters"@ {
        Some(Unit::Months(3))
    } else if s == "y"@ || s == "yr"@ || s == "yrs"@ || s == "year"@ || s == "years"@ {
        Some(Unit::Months(12))
    } else {
        None
    }
}

/// The instant at which the user's clocks show a second of a day.
pub open spec fn on_the_clock(zone: Text, day: int, second: int, nano: int) -> int {
    shown_at(zone, day * 86400 + second) * nanos() + nano
}

/// An instant moved by so many units. "`-1d` is a day of the calendar" (profile,
/// "time"): the clocks show the same time on another day. No page says what a month
/// after 31 January is, so a day that the other month lacks is none here.
pub open spec fn moved(zone: Text, at: int, by: Unit, many: int) -> Option<int> {
    let c = civil(zone, at);
    let day = day_number(c.year, c.month, c.day);
    match by {
        Unit::Fixed(size) => Some(at + many * size),
        Unit::Days(size) => Some(on_the_clock(zone, day + many * size, c.second, c.nano)),
        Unit::Months(size) => {
            let months = c.year * 12 + (c.month - 1) + many * size;
            let (year, month) = (months / 12, months % 12 + 1);
            if c.day <= month_days(year, month) {
                Some(on_the_clock(zone, day_number(year, month, c.day), c.second, c.nano))
            } else {
                None
            }
        },
    }
}

/// The day of the week that `@w0` to `@w7` name; 0 and 7 are Sunday, as `@w` is.
pub open spec fn weekday(s: Text) -> Option<int> {
    if s == "w"@ || s == "week"@ || s == "weeks"@ || s == "w0"@ || s == "w7"@ {
        Some(0int)
    } else if s == "w1"@ {
        Some(1int)
    } else if s == "w2"@ {
        Some(2int)
    } else if s == "w3"@ {
        Some(3int)
    } else if s == "w4"@ {
        Some(4int)
    } else if s == "w5"@ {
        Some(5int)
    } else if s == "w6"@ {
        Some(6int)
    } else {
        None
    }
}

/// An instant cut back to the start of a unit: "snapping rounds backward" (page "Time
/// modifiers"). "Spans up to hours are cut from the epoch; days, months and years
/// where the user is" (profile, "time").
pub open spec fn snapped(zone: Text, at: int, to: Text) -> Option<int> {
    let c = civil(zone, at);
    let day = day_number(c.year, c.month, c.day);
    if weekday(to) is Some {
        // Day 0 of the epoch was a Thursday.
        let back = (day + 4 - weekday(to)->0) % 7;
        Some(on_the_clock(zone, day - back, 0, 0))
    } else {
        match unit(to) {
            // not measured: `@h` and `@m` where the zone is a half hour off.
            Some(Unit::Fixed(size)) => Some(at - at % size),
            Some(Unit::Days(_)) => Some(on_the_clock(zone, day, 0, 0)),
            Some(Unit::Months(size)) => {
                let month = c.month - (c.month - 1) % size;
                Some(on_the_clock(zone, day_number(c.year, month, 1), 0, 0))
            },
            None => None,
        }
    }
}

/// A relative time from an instant: offsets (`-5d`, `-h` for one hour) and one snap
/// (`@d`), read from the left, so that "the offset is applied first, then the snap",
/// and `@d-2h` moves after it (page "Time modifiers").
pub open spec fn relative(zone: Text, s: Text, at: int, has_snap: bool) -> Option<int>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(at)
    } else if s[0] == '+' || s[0] == '-' {
        let body = s.skip(1);
        let digits = leading(body) as int;
        let many: int = if digits == 0 {
            1
        } else {
            digits_value(body.take(digits)) as int
        };
        let length = run(body.skip(digits)) as int;
        let name = body.skip(digits).take(length);
        let rest = body.skip(digits + length);
        match unit(name) {
            Some(by) => match moved(
                zone,
                at,
                by,
                if s[0] == '-' {
                    -many
                } else {
                    many
                },
            ) {
                Some(next) => if rest.len() < s.len() {
                    relative(zone, rest, next, has_snap)
                } else {
                    None
                },
                None => None,
            },
            None => None,
        }
    } else if s[0] == '@' && !has_snap {
        let body = s.skip(1);
        let letters_long = run(body) as int;
        // `w1` has a digit in its name.
        let length = if body.take(letters_long) == "w"@ && letters_long < body.len() && '0'
            <= body[letters_long] && body[letters_long] <= '9' {
            letters_long + 1
        } else {
            letters_long
        };
        let rest = body.skip(length);
        match snapped(zone, at, body.take(length)) {
            Some(next) => if rest.len() < s.len() {
                relative(zone, rest, next, true)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// How many small letters stand at the start of a text.
pub open spec fn run(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && 'a' <= s[0] && s[0] <= 'z' {
        1 + run(s.skip(1))
    } else {
        0
    }
}

/// Seconds since the epoch, with a fraction or without one, as nanoseconds.
pub open spec fn epoch(s: Text) -> Option<int> {
    let whole = leading(s) as int;
    if whole == 0 {
        None
    } else if whole == s.len() {
        Some(digits_value(s) * nanos())
    } else {
        let after = s.skip(whole + 1);
        if s[whole] == '.' && 0 < after.len() <= 9 && leading(after) == after.len() {
            Some(digits_value(s.take(whole)) * nanos() + read_fraction(after))
        } else {
            None
        }
    }
}

/// A number with its sign: "a number without a unit is seconds" from now
/// (#5530: `earliest=-3600`).
pub open spec fn seconds_off(s: Text) -> Option<int> {
    if s.len() > 1 && (s[0] == '+' || s[0] == '-') && leading(s.skip(1)) == s.len() - 1 {
        let n = digits_value(s.skip(1)) as int;
        Some(
            if s[0] == '-' {
                -n
            } else {
                n
            },
        )
    } else {
        None
    }
}

/// A number of one to four digits before a mark, or at the end where there is no
/// mark, and what follows.
pub open spec fn piece(s: Text, mark: Option<char>) -> Option<(int, Text)> {
    let length = leading(s) as int;
    if !(0 < length <= 4 && length <= s.len()) {
        None
    } else {
        let n = digits_value(s.take(length)) as int;
        match mark {
            Some(c) => if length < s.len() && s[length] == c {
                Some((n, s.skip(length + 1)))
            } else {
                None
            },
            None => if length == s.len() {
                Some((n, Seq::empty()))
            } else {
                None
            },
        }
    }
}

/// An exact time, `%m/%d/%Y:%H:%M:%S`, on the user's clocks (page "Time modifiers").
pub open spec fn exact(zone: Text, s: Text) -> Option<int> {
    // not measured: a year of two digits.
    match piece(s, Some('/')) {
        Some((month, s)) => match piece(s, Some('/')) {
            Some((day, s)) => match piece(s, Some(':')) {
                Some((year, s)) => match piece(s, Some(':')) {
                    Some((hour, s)) => match piece(s, Some(':')) {
                        Some((minute, s)) => match piece(s, None) {
                            Some((second, _)) => if 1 <= month <= 12 && 1 <= day <= month_days(
                                year,
                                month,
                            ) && hour < 24 && minute < 60 && second < 60 {
                                Some(
                                    on_the_clock(
                                        zone,
                                        day_number(year, month, day),
                                        hour * 3600 + minute * 60 + second,
                                        0,
                                    ),
                                )
                            } else {
                                None
                            },
                            None => None,
                        },
                        None => None,
                    },
                    None => None,
                },
                None => None,
            },
            None => None,
        },
        None => None,
    }
}

/// An instant cut back to its second. "If you do not specify a snap to time unit, the
/// search uses seconds as the snap to time unit" (page "Specify time modifiers in your
/// search").
pub open spec fn to_second(at: int) -> int {
    at - at % nanos()
}

/// The instant, in nanoseconds, that the value of a word of the window stands for;
/// none for one that is not read here, as `1h`, which Splunk refuses (#5530).
/// "`now()` is the time the search started" (profile, "time").
pub open spec fn moment(on: On, s: Text) -> Option<int> {
    if s == "now"@ || s == "now()"@ {
        Some(on.now)
    } else if epoch(s) is Some {
        epoch(s)
    } else if seconds_off(s) is Some {
        // not measured: an offset without a snap, which the page cuts to its second.
        Some(to_second(on.now + seconds_off(s)->0 * nanos()))
    } else if s.len() > 0 && (s[0] == '+' || s[0] == '-' || s[0] == '@') {
        // A snap is to a whole second or more, so this changes only a time without one.
        match relative(zone_of(on), s, on.now, false) {
            Some(at) => Some(to_second(at)),
            None => None,
        }
    } else {
        exact(zone_of(on), s)
    }
}

/// The value that counts of a word among the first `n` terms of the window: "the
/// value that is greatest as a text counts, in either order" (#5530).
pub(in crate::spl) open spec fn counting(times: Seq<plain::When>, word: Text, n: int) -> Option<
    Text,
>
    decreases n,
{
    if n <= 0 || n > times.len() {
        None
    } else {
        let before = counting(times, word, n - 1);
        let here = times[n - 1];
        if here.word@ != word {
            before
        } else if before matches Some(other) && texts(other, here.value@) is After {
            before
        } else {
            Some(here.value@)
        }
    }
}

/// The instant of a field that holds a time: a time, or a number of seconds that a
/// stage made of it.
pub open spec fn instant(v: Value) -> Option<int> {
    match one(v) {
        Value::Time(n) => Some(n),
        v => match number(v) {
            Some(Value::Int(s)) => Some(s * nanos()),
            Some(Value::Real(bits)) => Some(real_times(bits, nanos())),
            _ => None,
        },
    }
}

/// Whether the event's time in a field is at an instant or after it.
pub open spec fn at_or_after(on: On, name: Text, bound: Option<int>) -> bool {
    instant(field(on, name)) matches Some(t) && bound matches Some(b) && t >= b
}

/// Whether it is before it.
pub open spec fn before(on: On, name: Text, bound: Option<int>) -> bool {
    instant(field(on, name)) matches Some(t) && bound matches Some(b) && t < b
}

/// Whether the event is in the window that the search sets. "A run selects by
/// `_time`, from included to excluded; `_index_earliest` selects by `_indextime`"
/// (profile, "time"). "If you omit latest, the current time (now) is used" (page
/// "Time modifiers"). Two `_index_earliest` "both hold" (#5530). A search that sets
/// nothing leaves every event to the window of the run.
pub(in crate::spl) open spec fn in_window(on: On, times: Seq<plain::When>) -> bool {
    let earliest = counting(times, "earliest"@, times.len() as int);
    let latest = counting(times, "latest"@, times.len() as int);
    &&& earliest matches Some(from) ==> at_or_after(on, "_time"@, moment(on, from))
    &&& latest matches Some(to) ==> before(on, "_time"@, moment(on, to))
    &&& earliest is Some && latest is None ==> before(on, "_time"@, Some(on.now))
    &&& forall|i: int|
        0 <= i < times.len() && (#[trigger] times[i]).word@ == "_index_earliest"@ ==> at_or_after(
            on,
            "_indextime"@,
            moment(on, times[i].value@),
        )
    &&& forall|i: int|
        0 <= i < times.len() && (#[trigger] times[i]).word@ == "_index_latest"@ ==> before(
            on,
            "_indextime"@,
            moment(on, times[i].value@),
        )
}

/// Whether a condition has a word of the window: one under `OR` or `NOT`, with a sign
/// that is not `=`, in a list of `IN`, or an older word.
pub(in crate::spl) open spec fn has_time_word(of: plain::Asked) -> bool
    decreases of,
{
    match of.asks {
        plain::Asks::All(parts) => exists|i: int|
            0 <= i < parts@.len() && has_time_word(#[trigger] parts@[i]),
        plain::Asks::Any(parts) => exists|i: int|
            0 <= i < parts@.len() && has_time_word(#[trigger] parts@[i]),
        plain::Asks::Not(part) => has_time_word(*part),
        plain::Asks::Compare(c) => c.is_time || (c.field matches Some(name) && window_word(name@)),
        plain::Asks::Among(a) => a.field matches Some(name) && window_word(name@),
        _ => false,
    }
}

/// Whether a condition has a subsearch that may set the window.
pub(in crate::spl) open spec fn has_time_column(on: On, of: plain::Asked) -> bool
    decreases of,
{
    match of.asks {
        plain::Asks::All(parts) => exists|i: int|
            0 <= i < parts@.len() && has_time_column(on, #[trigger] parts@[i]),
        plain::Asks::Any(parts) => exists|i: int|
            0 <= i < parts@.len() && has_time_column(on, #[trigger] parts@[i]),
        plain::Asks::Not(part) => has_time_column(on, *part),
        plain::Asks::Rows(Some(p), _) => rows_set_window(results(on, p)),
        _ => false,
    }
}

/// Whether the window is not said here: a word that is not read, a value that is not,
/// such a word among the conditions, or a subsearch that may give one. "A box has to
/// stand for the whole window" (#5530), and what it takes from the other terms no
/// page says.
pub(in crate::spl) open spec fn window_unsaid(on: On, of: plain::Search) -> bool {
    ||| exists|i: int|
        0 <= i < of.times@.len() && {
            let w = #[trigger] of.times@[i];
            !known_word(w.word@) || moment(on, w.value@) is None
        }
    ||| of.terms matches Some(terms) && (has_time_word(terms) || has_time_column(on, terms))
}

/// What the whole command `search` asks of an event, where it reads the index: its
/// window and its terms. A search whose window is not said here is Splunk's to say,
/// whole.
pub(in crate::spl) open spec fn search_holds(on: On, of: plain::Search) -> bool {
    if window_unsaid(on, of) {
        splunk_says(on, "search"@, on.read)
    } else {
        in_window(on, of.times@) && (of.terms matches Some(terms) ==> holds(on, terms))
    }
}

/// The same of a `search` further down. Its box is asked by what it says, not by the
/// whole text, so that two stages do not share an answer.
pub(in crate::spl) open spec fn later_search_holds(on: On, of: plain::Search) -> bool {
    // not measured: a time modifier in a `search` further down.
    if window_unsaid(on, of) {
        says_so(on.env, "search"@, seq![whole_row(on), search_shown(of)])
    } else {
        in_window(on, of.times@) && (of.terms matches Some(terms) ==> later_holds(on, terms))
    }
}

} // verus!
