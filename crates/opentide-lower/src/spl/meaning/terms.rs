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
use super::{On, field, plain as as_splunk_has, whole_row};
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
use opentide_semantics::number::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{fold, is_number, read_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, key, keys, listed, one, texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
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
    if is_network(t) {
        // Page of `search`, "CIDR matching": `ip="10.10.10.0/24"`, also in quotes.
        in_network(as_splunk_has(x), Value::Str(t)) is True
    } else if !in_quotes && is_number(t) && number(as_splunk_has(x)) is Some {
        // "`search u=10` keeps 10, 010, 10.0 and 1e1, `search u="10"` keeps 10".
        key(number(as_splunk_has(x))->0) == key(read_number(t)->0)
    } else {
        // "`search` compares texts without the case of A to Z alone ... also in
        // globs" (profile, "letter case").
        text_of(x) matches Some(s) && glob::is_like(Value::Str(s), starred(t), Case::Ascii)
    }
}

/// `field=value`. `field=*` is true of any value, also an empty text: "`""` is a
/// value: `u=*` keeps it" (profile, "missing").
pub open spec fn equals(on: On, name: Text, t: Text, in_quotes: bool) -> bool {
    let v = field(on, name);
    if t == seq!['*'] {
        there(v)
    } else {
        some_value(v, |x: Value| one_is(x, t, in_quotes))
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
pub(in crate::spl) open spec fn ordered(on: On, name: Text, sign: plain::Sign, t: Text, in_quotes: bool) -> Truth {
    let v = field(on, name);
    if !there(v) {
        Truth::Unknown
    } else if listed(one(v)).len() != 1 {
        Truth::False
    } else {
        let x = as_splunk_has(listed(one(v))[0]);
        if !in_quotes && is_number(t) && number(x) is Some {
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

/// `field sign value` where the value is written. "`search`: a test of a field that
/// is not there is false, written `=` or `!=`" (profile, "missing"), so `!=` wants
/// the field, and is true "when none" of its values matches (profile, "lists").
pub(in crate::spl) open spec fn compared(on: On, name: Text, sign: plain::Sign, value: Text) -> Truth {
    let (t, in_quotes) = (spoken(value), quoted(value));
    match sign {
        plain::Sign::Eq => said(equals(on, name, t, in_quotes)),
        plain::Sign::Ne => said(there(field(on, name)) && !equals(on, name, t, in_quotes)),
        _ => ordered(on, name, sign, t, in_quotes),
    }
}

/// A comparison. One that lacks a part, one whose value is not a word, a number or a
/// text, and a word of the window where it sets none (`earliest!=-1h`, #5530) are
/// Splunk's to say.
pub(in crate::spl) open spec fn comparison(on: On, of: plain::Compare) -> Truth {
    match (of.field, of.sign, of.value) {
        (Some(name), Some(sign), Some(value)) => if of.is_time || no_field(name@) {
            said(splunk_says(on, "search"@, of.text@))
        } else {
            match value {
                plain::Given::Written(w) => compared(on, name@, sign, w@),
                plain::Given::Macro(called) => said(macro_says(on, called)),
                _ => said(splunk_says(on, "search"@, of.text@)),
            }
        },
        _ => said(splunk_says(on, "search"@, of.text@)),
    }
}

/// One value of the list of `IN`.
pub(in crate::spl) open spec fn listed_is(on: On, name: Text, value: plain::Given) -> bool {
    match value {
        plain::Given::Written(w) => equals(on, name, spoken(w@), quoted(w@)),
        plain::Given::Macro(called) => macro_says(on, called),
        plain::Given::Unread(written) => splunk_says(on, "search"@, written@),
        plain::Given::List => splunk_says(on, "IN"@, on.read),
    }
}

/// `field IN (a, b)` is `field=a OR field=b` (page of `search`, "Filter using the IN
/// operator", with wildcards). A list that a macro stands for is Splunk's to say.
pub(in crate::spl) open spec fn among(on: On, of: plain::Among) -> bool {
    match (of.field, of.values) {
        (Some(name), Some(values)) if !no_field(name@) => exists|i: int|
            0 <= i < values@.len() && listed_is(on, name@, (#[trigger] values@[i]).0),
        _ => splunk_says(on, "IN"@, on.read),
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
/// characters (#5529). A term (`TERM`) begins after a major breaker.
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
/// is any run of characters of no major breaker, for a word of the index has none. A
/// term has none at all.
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

/// Whether a text has a word, a phrase or a term.
pub open spec fn found(s: Text, pattern: Text, term: bool) -> bool {
    exists|at: int|
        0 <= at <= s.len() && may_begin(s, at, term) && #[trigger] stands_from(
            s,
            at,
            pattern,
            term,
        )
}

/// Whether the event's text has it. "When searching for strings and quoted strings
/// ... Splunk software searches the _raw field" (page of `search`).
pub open spec fn in_event(on: On, pattern: Text, case: Case, term: bool) -> bool {
    some_value(
        field(on, "_raw"@),
        |x: Value|
            text_of(x) matches Some(s) && found(fold(case, s), fold(case, pattern), term),
    )
}

/// A word or a phrase, in any case. `""` asks nothing: "every event has" it (profile,
/// "words"). `*` alone asks nothing either.
pub open spec fn word(on: On, written: Text) -> bool {
    let w = spoken(written);
    (forall|i: int| 0 <= i < w.len() ==> #[trigger] w[i] == '*') || in_event(
        on,
        w,
        Case::Ascii,
        false,
    )
}

/// Whether a text has a minor breaker.
pub open spec fn has_minor(t: Text) -> bool {
    exists|i: int| 0 <= i < t.len() && minor_mark(#[trigger] t[i])
}

/// `TERM(x)` and `CASE(x)`. "`TERM(x)` goes by the major ones alone" and "`TERM()`
/// and `CASE()` ask nothing" (profile, "words"); "`CASE(x)` is exact" (profile,
/// "letter case"). In a `search` further down a `TERM` with a minor breaker "is a
/// phrase", and Splunk may move it into the first search, "so there it is best a box"
/// (#5529): where the two readings differ there, Splunk says.
pub(in crate::spl) open spec fn directive(on: On, of: plain::Directive, later: bool) -> bool {
    match of.inside {
        None => splunk_says(on, "search"@, of.text@),
        Some(inside) => {
            let w = spoken(inside@);
            if w.len() == 0 {
                true
            } else if of.is_term {
                let apart = in_event(on, w, Case::Ascii, true);
                if later && has_minor(w) && apart != in_event(on, w, Case::Ascii, false) {
                    splunk_says(on, "search"@, of.text@)
                } else {
                    apart
                }
            } else {
                in_event(on, w, Case::Exact, false)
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
/// does not begin with `_`, which the command `format` leaves out.
pub open spec fn makes_term(c: (Text, Value)) -> bool {
    !(c.0.len() > 0 && c.0[0] == '_') && there(c.1)
}

/// The term that a column makes: `name="value"`, one of them for a list. A column
/// named `search` or `query` gives its value as words (page "About subsearches",
/// `format` and `return`).
pub open spec fn column_holds(on: On, c: (Text, Value)) -> bool {
    let name = name_of(c.0);
    some_value(
        c.1,
        |x: Value|
            text_of(x) matches Some(t) && if name == "search"@ || name == "query"@ {
                t.len() == 0 || in_event(on, t, Case::Ascii, false)
            } else {
                equals(on, name, t, true)
            },
    )
}

/// A row is all of its terms: none where it has no column.
pub open spec fn row_holds(on: On, row: Record) -> bool {
    let of = visible(row).filter(|c: (Text, Value)| makes_term(c));
    of.len() > 0 && forall|i: int| 0 <= i < of.len() ==> column_holds(on, #[trigger] of[i])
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
        plain::Asks::Among(a) => said(among(on, a)),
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

} // verus!
