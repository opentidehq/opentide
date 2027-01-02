//! What a filter of the Exabeam Query Language means, term by term, apart from
//! its lowering: the answers of the profile
//! (`data/catalogs/exabeam/mir/profile.toml`) as definitions.
//!
//! An event is found or it is not. What stands in quotation marks is the guide's
//! or the profile's. Where Exabeam's pages do not say what a form finds, the
//! profile lists what it may be: `other` is the second of two. Where they say two
//! things, or a module cannot say what they do, #5456 lists it.
//!
//! It is of a query that Exabeam's own checks accept (`opentide_exabeam::check`). Of
//! one that they refuse it says what the lowering makes, which nobody runs.
//!
//! Only ghost code: a normal build has none of it.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_exabeam::reading::{Asks, Link, Part, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::captured;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{converted, in_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks as Matches, Piece, contains, cut, fits, fold, glob, joined, read_number, read_time,
    regex_matches, words,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, column, key, keys, leaves, listed, one, own, rank,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{As, Case, Dialect};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::Holds;
#[cfg(verus_keep_ghost)]
use super::glyphs::Glyph;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::told::{answer, says_so, there};

verus! {

// ---- What is asked
/// What a filter is asked of.
pub ghost struct Asked {
    /// What Exabeam does where its pages do not say, and what the context tables
    /// hold.
    pub env: Env,
    /// The text of the query.
    pub query: Text,
    /// The columns of the event, or of the row a statement before this one gave.
    pub row: Record,
    /// The field of the `FOREACH` around it, and its value there.
    pub each: Option<(Text, Value)>,
    /// The names a statement before this one gave its result, in lower case, the
    /// last one of a name counting.
    pub shown: Seq<(Text, Named)>,
    /// Whether that result has only the columns that its `SELECT` lists.
    pub closed: bool,
    /// The names of the rows that this `SELECT` read, where the rows at hand have them
    /// under [`before_name`].
    pub before: Option<Seq<(Text, Named)>>,
}

/// A field as a column of the rows at hand.
pub ghost struct Named {
    /// The column.
    pub name: Text,
    /// What it holds.
    pub holds: Holds,
    /// Where no page says what a read of the field gives: its name, in lower case.
    pub unsaid: Option<Text>,
    /// Where no page says which of two columns it is: what the profile leaves open, and
    /// the other column.
    pub other: Option<(Text, Text)>,
}

/// What a query's text has at a place.
pub uninterp spec fn source_at(query: Text, at: ByteSpan) -> Text;

/// The name of what the profile leaves open.
pub open spec fn open_name(name: Text) -> Text {
    "exabeam:"@ + name
}

/// Whether it is the second of two.
pub open spec fn other(q: Asked, name: Text) -> bool {
    (q.env.opened)(open_name(name)).nth == 1
}

/// "A box": a form that no page gives a meaning. Whether it finds an event is for
/// Exabeam to say, from the form, the event and the value of the `FOREACH`.
pub open spec fn unsaid(q: Asked, name: Text, at: ByteSpan) -> bool {
    unsaid_of(q, name, source_at(q.query, at))
}

/// The same from a part of the form.
pub open spec fn unsaid_of(q: Asked, name: Text, form: Text) -> bool {
    let of = seq![Value::Map(visible(q.row)), Value::Str(form)];
    says_so(
        q.env,
        name,
        match q.each {
            Some((_, v)) => of.push(v),
            None => of,
        },
    )
}

// ---- Fields
/// A name in lower case: the guide writes one field as `product` and `Product`.
pub open spec fn lower(name: Text) -> Text {
    fold(Case::Ascii, name)
}

/// The field of the Common Information Model that a name is, in any case: its
/// spelling there, and what it holds (`data/catalogs/exabeam/fields.toml`).
pub uninterp spec fn catalogued(name: Text) -> Option<(Text, Holds)>;

/// The column a field of an event is. "`approxLogTime` is $time and `ingest_time`
/// is $arrived. `time` and `raw_log_time` are columns of their own"; "a custom
/// field, `c_`, is text".
pub open spec fn field_of_event(name: Text) -> Named {
    let is = |name: Text, holds: Holds| Named { name, holds, unsaid: None, other: None };
    let small = lower(name);
    if small == "approxlogtime"@ {
        is("$time"@, Holds::Time)
    } else if small == "ingest_time"@ {
        is("$arrived"@, Holds::Time)
    } else if small == "time"@ || small == "raw_log_time"@ {
        is(small, Holds::Time)
    } else {
        match catalogued(name) {
            Some((name, holds)) => is(name, holds),
            None => if starts(small, "c_"@) {
                is(name, Holds::Text)
            } else {
                is(name, Holds::Unknown)
            },
        }
    }
}

/// Whether a text begins with another.
pub open spec fn starts(s: Text, with: Text) -> bool {
    with.len() <= s.len() && s.take(with.len() as int) == with
}

/// The last column of a name.
pub open spec fn last_named(shown: Seq<(Text, Named)>, small: Text) -> Option<Named>
    decreases shown.len(),
{
    if shown.len() == 0 {
        None
    } else if shown.last().0 == small {
        Some(shown.last().1)
    } else {
        last_named(shown.drop_last(), small)
    }
}

/// The column that a name is where these names were given.
pub open spec fn field_among(shown: Seq<(Text, Named)>, name: Text) -> Named {
    match last_named(shown, lower(name)) {
        Some(of) => of,
        None => field_of_event(name),
    }
}

/// Where the rows of a `SELECT` have a column of the rows that it read, whether or not
/// it shows it.
pub open spec fn before_name(name: Text) -> Text {
    if starts(name, "$"@) {
        "$before"@ + name
    } else {
        "$before."@ + name
    }
}

/// The column a name is in the rows at hand. A field that the SELECT before left out:
/// the guide writes `SELECT vendor WHERE product:"Exabeam"` as `SELECT vendor |
/// product:"Exabeam"` too, which reads it as it was, and says of a pipe that it hands on
/// a result, which has no such field. Which of the two is open. Of a result that groups
/// rows, or of a SELECT behind another, no page says what such a read gives.
pub open spec fn field_of(q: Asked, name: Text) -> Named {
    match (last_named(q.shown, lower(name)), q.before) {
        (Some(of), _) => of,
        (None, Some(before)) if q.closed => {
            let of = field_among(before, name);
            Named {
                name: before_name(of.name),
                other: Some((open_name("not_selected"@), of.name)),
                ..of
            }
        },
        (None, _) => {
            let of = field_of_event(name);
            if q.closed {
                Named { unsaid: Some(lower(name)), ..of }
            } else {
                of
            }
        },
    }
}

/// What a read of a field that the rows may not have gives in a row. No page says it, so
/// Exabeam is asked for the field, with the row: it may differ from row to row. Of two
/// rows that differ only in columns of the module's own it is one question, and after an
/// RGX_EXTRACT, which adds to the row, another than before it.
pub open spec fn unsaid_value(e: Env, name: Text, row: Record) -> Value {
    answer(e, asked_field(name), seq![Value::Map(visible(row))])
}

/// The name of the box that asks for a field that the rows may not have.
pub open spec fn asked_field(name: Text) -> Text {
    "field "@ + name
}

/// What an event has there.
pub open spec fn value_of(q: Asked, of: Named) -> Value {
    match (of.unsaid, of.other) {
        (Some(name), _) => one(unsaid_value(q.env, name, q.row)),
        (None, Some((id, name))) if (q.env.opened)(id).nth == 1 => one(
            column(Value::Map(q.row), name),
        ),
        _ => one(column(Value::Map(q.row), of.name)),
    }
}

/// Whether some value of a field is so. "For a field the catalogue types as an
/// array, a test is open between some element and the list as one value; any other
/// field is read element by element."
pub open spec fn some_value(q: Asked, of: Named, is: spec_fn(Value) -> bool) -> bool {
    let v = value_of(q, of);
    if of.holds is List && other(q, "list_elements"@) {
        is(v)
    } else {
        exists|i: int| 0 <= i < listed(v).len() && is(#[trigger] listed(v)[i])
    }
}

/// The same of its text: "a test of text reads another type as its text".
pub open spec fn some_text(q: Asked, of: Named, is: spec_fn(Text) -> bool) -> bool {
    some_value(q, of, |v: Value| as_text(v) matches Some(s) && is(s))
}

/// Whether a value is another, both read as a type first.
pub open spec fn equal_as(to: As, v: Value, of: Value) -> bool {
    let (v, of) = (one(v), one(of));
    there(v) && there(of) && (converted(Some(to), v, of) matches Some((a, b)) && key(a) == key(b))
}

/// How a value stands to a bound, both read as a type first.
pub open spec fn stands_as(to: As, sign: Sign, v: Value, of: Value) -> bool {
    let (v, of) = (one(v), one(of));
    there(v) && there(of) && (converted(Some(to), v, of) matches Some((a, b)) && {
        let (a, b) = (key(a), key(b));
        rank(a) == rank(b) && match sign {
            Sign::Gt => keys(a, b) is After,
            Sign::Ge => !(keys(a, b) is Before),
            Sign::Lt => keys(a, b) is Before,
            Sign::Le => !(keys(a, b) is After),
            _ => false,
        }
    })
}

// ---- A value as the query writes it
/// Whether it has quotes around it.
pub open spec fn quoted(of: Text) -> bool {
    of.len() > 0 && (of[0] == '"' || of[0] == '\'')
}

/// What is between them.
pub open spec fn body(of: Text) -> Text {
    if !quoted(of) {
        of
    } else if of.len() < 2 {
        Seq::empty()
    } else {
        of.subrange(1, of.len() - 1)
    }
}

/// Whether a character is one of ASCII's punctuation.
pub open spec fn punctuation(c: char) -> bool {
    '!' <= c <= '/' || ':' <= c <= '@' || '[' <= c <= '`' || '{' <= c <= '~'
}

/// The characters of a value. "To search for entries that contain double or single
/// quotes, or a back tick character, use a back slash to escape these characters.
/// To escape a back slash character that's part of a search term, use two": a
/// backslash before any punctuation gives that character, and is itself before
/// anything else. `*` and `?` without one are wildcards.
pub open spec fn glyphs(s: Text) -> Seq<Glyph>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == '\\' && s.len() > 1 && punctuation(s[1]) {
        seq![Glyph::Plain(s[1])] + glyphs(s.skip(2))
    } else if s[0] == '*' || s[0] == '?' {
        seq![Glyph::Wild(s[0])] + glyphs(s.skip(1))
    } else {
        seq![Glyph::Plain(s[0])] + glyphs(s.skip(1))
    }
}

/// The text they are, a wildcard as itself.
pub open spec fn literal(of: Seq<Glyph>) -> Text {
    of.map_values(|g: Glyph| shown(g))
}

/// The character it is.
pub open spec fn shown(of: Glyph) -> char {
    match of {
        Glyph::Plain(c) | Glyph::Wild(c) => c,
    }
}

/// The text of a value.
pub open spec fn text_of(of: Text) -> Text {
    literal(glyphs(body(of)))
}

/// `null`: "NULL" too, and only without quotes.
pub open spec fn is_null(of: Text) -> bool {
    !quoted(of) && lower(of) == "null"@
}

/// `true` or `false`, in any case.
pub open spec fn boolean(of: Text) -> Option<bool> {
    if lower(body(of)) == "true"@ {
        Some(true)
    } else if lower(body(of)) == "false"@ {
        Some(false)
    } else {
        None
    }
}

/// How many backticks have no backslash before them.
pub open spec fn ticks(s: Text) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s[0] == '\\' {
        if s.len() < 2 {
            0
        } else {
            ticks(s.skip(2))
        }
    } else if s[0] == '`' {
        1 + ticks(s.skip(1))
    } else {
        ticks(s.skip(1))
    }
}

/// "The search token is bracketed with back tick characters": what is between them,
/// where they are around the whole value.
pub open spec fn keyword(of: Text) -> Option<Text> {
    let s = body(of);
    if s.len() >= 2 && s[0] == '`' && s.last() == '`' && ticks(s) == 2 {
        Some(literal(glyphs(s.subrange(1, s.len() - 1))))
    } else {
        None
    }
}

/// Whether they are around a part of it: the guide has them around a whole value
/// only.
pub open spec fn part_keyword(of: Text) -> bool {
    quoted(of) && ticks(body(of)) > 0 && keyword(of) is None
}

/// What is between slashes, where the whole value is.
pub open spec fn slashed(of: Text) -> Option<Text> {
    let s = body(of);
    if s.len() > 2 && s[0] == '/' && s.last() == '/' {
        Some(s.subrange(1, s.len() - 1))
    } else {
        None
    }
}

/// `@field`: the name.
pub open spec fn parameter(of: Text) -> Option<Text> {
    if of.len() > 0 && of[0] == '@' {
        Some(of.skip(1))
    } else {
        None
    }
}

/// Its value: that of the `FOREACH` of that field.
pub open spec fn given(q: Asked, name: Text) -> Option<Value> {
    match q.each {
        Some((field, v)) if lower(field) == lower(name) => Some(v),
        _ => None,
    }
}

/// Whether a character parts words: "Search breaks tokens based on special
/// characters". "A special character is read as one of ASCII that is no letter or
/// digit: no page speaks of others."
pub open spec fn special(c: char) -> bool {
    c as u32 <= 127 && !('0' <= c <= '9' || 'a' <= c <= 'z' || 'A' <= c <= 'Z')
}

/// Whether a value has wildcards. "You cannot use wildcards inside of phrases": a
/// quoted value with a space is one.
pub open spec fn wild(of: Text) -> bool {
    &&& exists|i: int| 0 <= i < glyphs(body(of)).len() && (#[trigger] glyphs(body(of))[i]) is Wild
    &&& !(quoted(of) && exists|i: int| 0 <= i < body(of).len() && blank(#[trigger] body(of)[i]))
}

/// A space, a tab or the end of a line.
pub open spec fn blank(c: char) -> bool {
    c == ' ' || '\u{9}' <= c <= '\u{d}'
}

/// Whether a text has only special characters.
pub open spec fn wordless(of: Text) -> bool {
    forall|i: int| 0 <= i < of.len() ==> special(#[trigger] of[i])
}

/// The number a text writes: a sign or none, a digit, and what a number may have
/// behind it.
pub open spec fn number_of(of: Text) -> Option<Value> {
    let digits = if of.len() > 0 && (of[0] == '-' || of[0] == '+') {
        of.skip(1)
    } else {
        of
    };
    if digits.len() == 0 || !('0' <= digits[0] <= '9') {
        None
    } else {
        match read_number(of) {
            Some(Value::Real(bits)) => if is_finite(bits) {
                Some(Value::Real(bits))
            } else {
                None
            },
            of => of,
        }
    }
}

/// Whether a text is an address of IPv4, as the standard library reads one.
pub uninterp spec fn is_ipv4(of: Text) -> bool;

/// Whether it is one of IPv6.
pub uninterp spec fn is_ipv6(of: Text) -> bool;

// ---- Matching a text
/// The case a match ignores. "Exabeam does not say how letters outside ASCII are
/// folded: a value that has one is open between Unicode simple folding and ASCII
/// folding."
pub open spec fn folding(q: Asked, of: Text) -> Case {
    if (exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) as u32 > 127) && other(
        q,
        "folding"@,
    ) {
        Case::Ascii
    } else {
        Case::Simple
    }
}

/// What a word is, as a pattern of one: a run of anything but the special
/// characters.
pub enum Cut {
    /// "These are treated as a single token: username="first-name",
    /// username=first_name".
    Joined,
    /// Each special character parts: a search for `first-name` finds "First Name".
    Split,
    /// `web` finds "web-north" in free text, where `_` may still join.
    Underscore,
}

/// Its pattern.
pub open spec fn word_of(of: Cut) -> Text {
    match of {
        Cut::Joined => r"[^\x00-\x2c\x2e\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+"@,
        Cut::Split => r"[^\x00-\x2f\x3a-\x40\x5b-\x60\x7b-\x7f]+"@,
        Cut::Underscore => r"[^\x00-\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+"@,
    }
}

/// What parts the words of a field: "open".
pub open spec fn field_words(q: Asked) -> Cut {
    if other(q, "field_words"@) {
        Cut::Split
    } else {
        Cut::Joined
    }
}

/// The same of free text, where `web` finds `web-north`; whether `_` separates is
/// open.
pub open spec fn text_words(q: Asked) -> Cut {
    if other(q, "text_underscore"@) {
        Cut::Underscore
    } else {
        Cut::Split
    }
}

/// The words of a text.
pub open spec fn words_in(of: Cut, s: Text) -> Seq<Text> {
    cut(s, words(Map::empty().insert(word_of(of), word_of(of)), word_of(of), s))
}

/// "Search the field for records that contain both of the words": each word of the
/// value is one of the text, in any order.
pub open spec fn has_words(of: Cut, case: Case, s: Text, value: Text) -> bool {
    let (have, want) = (words_in(of, fold(case, s)), words_in(of, fold(case, value)));
    want.len() > 0 && forall|i: int| 0 <= i < want.len() ==> have.contains(#[trigger] want[i])
}

/// What a character of a pattern asks for: "`*` represents zero or more characters",
/// "`?` represents a match for any 1 character (besides line terminators)". A
/// module's `?` takes a line end too (#5456).
pub open spec fn piece(of: Glyph, case: Case) -> Piece {
    match of {
        Glyph::Wild('*') => Piece::Run,
        Glyph::Wild(_) => Piece::One,
        Glyph::Plain(c) => Piece::Is(fold(case, seq![c])),
    }
}

/// Whether a whole text is as a pattern says.
pub open spec fn like(case: Case, s: Text, of: Seq<Glyph>) -> bool {
    glob(fold(case, s), of.map_values(|g: Glyph| piece(g, case)))
}

/// Whether some word of a text is as a pattern says: each match of the pattern of a
/// word is one.
pub open spec fn word_like(of: Cut, case: Case, s: Text, pattern: Seq<Glyph>) -> bool {
    match regex_matches(Dialect::Re2, word_of(of), Seq::empty(), Case::Exact, Matches::Groups, s) {
        Some(found) => {
            let found = captured(found, CaptureGroup::Number(0));
            exists|i: int|
                0 <= i < found.len() && ((#[trigger] found[i]) matches Value::Str(word) && like(
                    case,
                    word,
                    pattern,
                ))
        },
        None => false,
    }
}

/// Whether a text has a match of a pattern of RE2.
pub open spec fn has_match(pattern: Text, case: Case, s: Text) -> bool {
    regex_matches(Dialect::Re2, pattern, Seq::empty(), case, Matches::Part, s) matches Some(found)
        && found.len() > 0
}

// ---- One value of a field
/// "Loose Keyword Match."
pub open spec fn is_word_match(q: Asked, of: Named, value: Text) -> bool {
    is_word_match_of(q, of, folding(q, value), value)
}

/// The same where the case that it ignores is known.
pub open spec fn is_word_match_of(q: Asked, of: Named, case: Case, value: Text) -> bool {
    some_text(q, of, |s: Text| has_words(field_words(q), case, s, value))
}

/// "Exact Full Match": "only the literal string. This syntax is case-sensitive."
pub open spec fn is_text(q: Asked, of: Named, value: Text) -> bool {
    some_text(q, of, |s: Text| s == value)
}

/// "Exact Keyword Match": "records that contain the literal string. This syntax is
/// case-sensitive."
pub open spec fn has_text(q: Asked, of: Named, value: Text) -> bool {
    some_text(q, of, |s: Text| contains(s, value))
}

/// Whether it is a value of another type.
pub open spec fn is_value(q: Asked, of: Named, to: As, value: Value) -> bool {
    some_value(q, of, |v: Value| equal_as(to, v, value))
}

/// Whether a pattern has a character that parts words in it.
pub open spec fn parted(of: Seq<Glyph>, by: Cut) -> bool {
    exists|i: int|
        0 <= i < of.len() && ((#[trigger] of[i]) matches Glyph::Plain(c) && special(c) && !(
        by is Joined && (c == '_' || c == '-')))
}

/// "Entries that contain the token with the regex": some word is as the pattern
/// says. "No page says what one does in a value that has separators", which no word
/// has: there the whole value may be meant.
pub open spec fn is_wildcard_match(q: Asked, of: Named, value: Text) -> bool {
    let pattern = glyphs(body(value));
    let case = folding(q, text_of(value));
    let by = field_words(q);
    if parted(pattern, by) && other(q, "wildcard_across"@) {
        some_text(q, of, |s: Text| like(case, s, pattern))
    } else {
        some_text(q, of, |s: Text| word_like(by, case, s, pattern))
    }
}

/// A value that is neither null, a keyword nor between slashes.
pub open spec fn is_worded(q: Asked, of: Named, value: Text, at: ByteSpan) -> bool {
    let text = text_of(value);
    if (of.holds is Bool || (of.holds is Unknown && !quoted(value))) && boolean(value) is Some {
        // "Search for exact Boolean matches."
        is_value(q, of, As::Bool, Value::Bool(boolean(value)->0))
    } else if number_of(text) is Some && of.holds is Number {
        is_value(q, of, As::Number, number_of(text)->0)
    } else if of.holds is Time {
        // "Search does not support an exact match on time fields."
        unsaid(q, "time value"@, at)
    } else if number_of(text) is Some && !quoted(value) {
        // "Open between a word of its text and a number."
        if other(q, "unquoted_number"@) {
            is_value(q, of, As::Number, number_of(text)->0)
        } else {
            is_word_match(q, of, text)
        }
    } else if (!quoted(value) || of.holds is Address) && (is_ipv4(text) || is_ipv6(text)) {
        // The guide "groups addresses with strings, which match by words, and ranges
        // show they are stored as addresses".
        if other(q, "address"@) {
            is_value(q, of, As::Ip, Value::Str(text))
        } else {
            is_word_match(q, of, text)
        }
    } else if wild(value) {
        is_wildcard_match(q, of, value)
    } else if wordless(text) {
        // "The value has no word character, and no page says what a match of it
        // finds": its characters, or nothing.
        !other(q, "no_words"@) && has_text(q, of, text)
    } else if !quoted(value) && other(q, "unquoted_word"@) {
        // "A bare one may be a word match or the whole value."
        is_text(q, of, text)
    } else {
        is_word_match(q, of, text)
    }
}

/// `field:value` and `field=value`.
pub open spec fn is_loosely(q: Asked, of: Named, value: Text, at: ByteSpan) -> bool {
    match parameter(value) {
        Some(name) => match given(q, name) {
            // A value of the events is no part of the query: it folds simply.
            Some(v) => as_text(v) matches Some(text) && is_word_match_of(q, of, Case::Simple, text),
            None => unsaid(q, "@"@, at),
        },
        None => if is_null(value) {
            // "Search for rows where the field is null (has no value)."
            !there(value_of(q, of))
        } else if keyword(value) is Some {
            has_text(q, of, keyword(value)->0)
        } else if part_keyword(value) {
            unsaid(q, "`"@, at)
        } else if slashed(value) is Some && !other(q, "slash_value"@) {
            // The guide has a regular expression between slashes, and rules that Exabeam
            // publishes have a literal path there.
            is_regex_match(q, of, slashed(value)->0, None, at)
        } else {
            is_worded(q, of, value, at)
        },
    }
}

/// `field==value`: "only the literal string".
pub open spec fn is_exactly(q: Asked, of: Named, value: Text, at: ByteSpan) -> bool {
    let text = text_of(value);
    match parameter(value) {
        Some(name) => match given(q, name) {
            Some(v) => as_text(v) matches Some(text) && is_text(q, of, text),
            None => unsaid(q, "@"@, at),
        },
        None => if is_null(value) {
            !there(value_of(q, of))
        } else if keyword(value) is Some {
            is_text(q, of, keyword(value)->0)
        } else if part_keyword(value) {
            unsaid(q, "`"@, at)
        } else if of.holds is Time {
            unsaid(q, "time value"@, at)
        } else if of.holds is Bool && boolean(value) is Some {
            is_value(q, of, As::Bool, Value::Bool(boolean(value)->0))
        } else if number_of(text) is Some && (of.holds is Number || (of.holds is Unknown && !quoted(
            value,
        ) && other(q, "unquoted_number"@))) {
            is_value(q, of, As::Number, number_of(text)->0)
        } else {
            is_text(q, of, text)
        },
    }
}

/// Either of them.
pub open spec fn is_one(q: Asked, of: Named, sign: Sign, value: Text, at: ByteSpan) -> bool {
    if sign is Exact {
        is_exactly(q, of, value, at)
    } else {
        is_loosely(q, of, value, at)
    }
}

// ---- Patterns
/// What a string holds: `\"`, `\'`, `` \` `` and `\\` lose their backslash, and any
/// other escape is the pattern's.
pub open spec fn unescaped(s: Text) -> Text
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == '\\' && s.len() > 1 && (s[1] == '"' || s[1] == '\'' || s[1] == '`' || s[1]
        == '\\') {
        seq![s[1]] + unescaped(s.skip(2))
    } else {
        seq![s[0]] + unescaped(s.skip(1))
    }
}

/// Whether RE2 refuses a pattern, as the crate `regex_syntax` and the checks of
/// `opentide_exabeam::check` tell.
pub uninterp spec fn refused(pattern: Text) -> bool;

/// The pattern that RE2 is given: "a backslash is reserved in the query and in the
/// pattern, and not whether RE2 is given `\\` as one backslash or as two". One that
/// RE2 refuses is not meant; `None` where that leaves none.
pub open spec fn pattern_of(q: Asked, written: Text) -> Option<Text> {
    let (first, second) = (unescaped(written), written);
    let two = contains(written, r"\\"@) && !refused(second);
    if !refused(first) && !(two && other(q, "regex_backslash"@)) {
        Some(first)
    } else if two {
        Some(second)
    } else {
        None
    }
}

/// "Search the field for a regular expression", "case sensitive" or "case
/// insensitive": somewhere in the value. `None` for a pattern between slashes: "no
/// page says whether it compares case". A pattern that begins with `(?i)` ignores it.
pub open spec fn is_regex_match(
    q: Asked,
    of: Named,
    written: Text,
    case: Option<Case>,
    at: ByteSpan,
) -> bool {
    match pattern_of(q, written) {
        None => unsaid(q, "RGX"@, at),
        Some(pattern) => if starts(pattern, "(?i)"@) {
            some_text(q, of, |s: Text| has_match(pattern.skip(4), Case::Simple, s))
        } else {
            let case = match case {
                Some(case) => case,
                None => if other(q, "slash_case"@) {
                    Case::Exact
                } else {
                    Case::Simple
                },
            };
            some_text(q, of, |s: Text| has_match(pattern, case, s))
        },
    }
}

/// The characters of the string of a `WLD`. "No page says whether a backslash
/// before `*` or `?` in WLD escapes it or stands for itself."
pub open spec fn wld_glyphs(s: Text, escapes: bool) -> Seq<Glyph>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == '\\' && s.len() > 1 && (s[1] == '"' || s[1] == '\'' || s[1] == '`' || s[1]
        == '\\' || (escapes && (s[1] == '*' || s[1] == '?'))) {
        seq![Glyph::Plain(s[1])] + wld_glyphs(s.skip(2), escapes)
    } else if s[0] == '*' || s[0] == '?' {
        seq![Glyph::Wild(s[0])] + wld_glyphs(s.skip(1), escapes)
    } else {
        seq![Glyph::Plain(s[0])] + wld_glyphs(s.skip(1), escapes)
    }
}

/// A pattern with anything before and behind it.
pub open spec fn anywhere(of: Seq<Glyph>) -> Seq<Glyph> {
    let any = Glyph::Wild('*');
    let of = if of.len() > 0 && of[0] == any {
        of
    } else {
        seq![any] + of
    };
    if of.last() == any {
        of
    } else {
        of.push(any)
    }
}

/// `WLD` and `WLDi`. "`WLD("MiCrO*")` will match MiCrO followed by zero or more
/// characters", "and not whether something may stand before it".
pub open spec fn is_wld_match(q: Asked, of: Named, written: Text, exact: bool) -> bool {
    let pattern = wld_glyphs(written, !other(q, "wildcard_escape"@));
    let case = if exact {
        Case::Exact
    } else {
        folding(q, written)
    };
    let pattern = if other(q, "wld_anchor"@) {
        anywhere(pattern)
    } else {
        pattern
    };
    some_text(q, of, |s: Text| like(case, s, pattern))
}

/// `field:RGX("…")` and the other three.
pub open spec fn is_called(
    q: Asked,
    of: Named,
    name: Text,
    given: Seq<String>,
    at: ByteSpan,
) -> bool {
    let small = lower(name);
    if given.len() != 1 {
        unsaid(q, name, at)
    } else {
        let written = body(given[0]@);
        if small == "rgx"@ {
            is_regex_match(q, of, written, Some(Case::Exact), at)
        } else if small == "rgxi"@ {
            is_regex_match(q, of, written, Some(Case::Simple), at)
        } else if small == "wld"@ {
            is_wld_match(q, of, written, true)
        } else if small == "wldi"@ {
            is_wld_match(q, of, written, false)
        } else {
            unsaid(q, name, at)
        }
    }
}

// ---- Comparisons and ranges
/// The operator as a box is named.
pub open spec fn sign_text(of: Sign) -> Text {
    match of {
        Sign::Loose => ":"@,
        Sign::Exact => "=="@,
        Sign::Unequal => "!="@,
        Sign::Gt => ">"@,
        Sign::Ge => ">="@,
        Sign::Lt => "<"@,
        Sign::Le => "<="@,
    }
}

/// An end of a range.
pub ghost enum End {
    /// `*`: none.
    Open,
    /// A value, and what both sides are read as.
    At(As, Value),
}

/// Whether a character is as a shape says: `0` is any digit, and `T` any case of it.
pub open spec fn shaped(s: Text, shape: Text) -> bool {
    s.len() == shape.len() && forall|i: int|
        0 <= i < s.len() ==> if shape[i] == '0' {
            '0' <= #[trigger] s[i] <= '9'
        } else {
            lower(s)[i] == lower(shape)[i]
        }
}

/// How many digits a text begins with.
pub open spec fn digits(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && '0' <= s[0] <= '9' {
        1 + digits(s.skip(1))
    } else {
        0
    }
}

/// A time "YYYY-MM-DDThh:mm:ss.sss", its fraction or not, "with explicit time zone
/// offset" or `Z`; "with no explicit time zone - treated as UTC".
pub open spec fn zoned(s: Text) -> Option<Text> {
    if s.len() < 19 || !shaped(s.take(19), "0000-00-00T00:00:00"@) {
        None
    } else {
        let rest = s.skip(19);
        let fraction: nat = if rest.len() > 0 && rest[0] == '.' {
            digits(rest.skip(1))
        } else {
            0
        };
        let zone = if fraction > 0 {
            rest.skip(1 + fraction as int)
        } else {
            rest
        };
        if zone.len() == 0 {
            Some(s + "Z"@)
        } else if lower(zone) == "z"@ || ((zone[0] == '+' || zone[0] == '-') && shaped(
            zone.skip(1),
            "00:00"@,
        )) {
            Some(s)
        } else {
            None
        }
    }
}

/// "Numbers, IPv4 addresses, or instants": what a bound is; `None` for anything
/// else. On a field of times a number is "Unix epoch milliseconds in UTC".
pub open spec fn end_of(of: Named, bound: Text) -> Option<End> {
    let text = text_of(bound);
    if text == "*"@ {
        Some(End::Open)
    } else if number_of(text) is Some {
        let n = number_of(text)->0;
        if !(of.holds is Time) {
            Some(End::At(As::Number, n))
        } else {
            match n {
                // Fewer than ten digits are no instant to Exabeam's own checks, which
                // `opentide_exabeam::check` follows.
                Value::Int(ms) if ms >= 1_000_000_000 && fits(ms * 1_000_000) => Some(
                    End::At(As::Time, Value::Time(ms * 1_000_000)),
                ),
                _ => None,
            }
        }
    } else if is_ipv4(text) {
        Some(End::At(As::Ip, Value::Str(text)))
    } else {
        match zoned(text) {
            // One that names no real day, or that a module cannot hold, is none.
            Some(time) => match read_time(time) {
                Some(at) if fits(at) => Some(End::At(As::Time, Value::Time(at))),
                _ => None,
            },
            None => None,
        }
    }
}

/// `field:>5`. "A comparison of a time field reads its number as milliseconds since
/// 1970, as a range does"; that of any other compares numbers.
pub open spec fn is_compared(q: Asked, of: Named, sign: Sign, value: Text, at: ByteSpan) -> bool {
    let bound = match parameter(value) {
        Some(name) => if of.holds is Time {
            None
        } else {
            match given(q, name) {
                Some(v) => Some((As::Number, v)),
                None => None,
            }
        },
        None => if of.holds is Time {
            match end_of(of, value) {
                Some(End::At(to, v)) if to is Time => Some((to, v)),
                _ => None,
            }
        } else {
            match number_of(text_of(value)) {
                Some(n) => Some((As::Number, n)),
                None => None,
            }
        },
    };
    match bound {
        Some((to, bound)) => some_value(q, of, |v: Value| stands_as(to, sign, v, bound)),
        None => unsaid(q, sign_text(sign), at),
    }
}

/// Whether a field is on one side of an end. "Each test reads the list on its own."
pub open spec fn is_beside(q: Asked, of: Named, sign: Sign, end: End) -> bool {
    match end {
        End::Open => true,
        End::At(to, bound) => some_value(q, of, |v: Value| stands_as(to, sign, v, bound)),
    }
}

/// What a network's address is before its `/`.
pub open spec fn before_slash(s: Text) -> Option<Text>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else if s[0] == '/' {
        Some(Seq::empty())
    } else {
        match before_slash(s.skip(1)) {
            Some(rest) => Some(seq![s[0]] + rest),
            None => None,
        }
    }
}

/// `field:[a TO b]`, and `field:[a]` for a block: "Only supported for IPv4". "The
/// text of the guide has braces leave the ends out, and its table has them keep
/// them."
pub open spec fn is_in_range(
    q: Asked,
    of: Named,
    open: bool,
    close: bool,
    bounds: Seq<String>,
    at: ByteSpan,
) -> bool {
    if bounds.len() == 1 && !open && !close {
        let block = text_of(bounds[0]@);
        if before_slash(block) is Some && is_ipv4(before_slash(block)->0) {
            some_value(q, of, |v: Value| in_network(one(v), Value::Str(block)) is True)
        } else {
            unsaid(q, "CIDR"@, at)
        }
    } else if bounds.len() == 2 && open == close {
        match (end_of(of, bounds[0]@), end_of(of, bounds[1]@)) {
            (Some(low), Some(high)) => if (low is Open && high is Open) || (low is At && high is At
                && low->At_0 != high->At_0) {
                unsaid(q, "range"@, at)
            } else if open && !other(q, "braces"@) {
                is_beside(q, of, Sign::Gt, low) && is_beside(q, of, Sign::Lt, high)
            } else {
                is_beside(q, of, Sign::Ge, low) && is_beside(q, of, Sign::Le, high)
            },
            _ => unsaid(q, "range"@, at),
        }
    } else {
        unsaid(q, "range"@, at)
    }
}

// ---- A test of a field
/// Whether an event passes one.
pub open spec fn field_holds(q: Asked, name: Text, sign: Sign, asks: Asks, at: ByteSpan) -> bool {
    let of = field_of(q, name);
    let compares = sign is Gt || sign is Ge || sign is Lt || sign is Le;
    match asks {
        // "Exabeam documents no `!=`: NOT is how a value is left out."
        _ if sign is Unequal => unsaid(q, "!="@, at),
        Asks::One(value) => if compares {
            is_compared(q, of, sign, value@, at)
        } else {
            is_one(q, of, sign, value@, at)
        },
        _ if compares => unsaid(q, "field"@, at),
        // "Equivalent to subject : "alert" OR subject : "datastore""
        Asks::List(values) => exists|i: int|
            0 <= i < values@.len() && is_one(q, of, sign, (#[trigger] values@[i])@, at),
        Asks::Range(open, close, bounds) => is_in_range(q, of, open, close, bounds@, at),
        Asks::Call(name, given) => is_called(q, of, name@, given@, at),
        Asks::Broken => unsaid(q, "field"@, at),
    }
}

// ---- Context tables
/// The table and the column that a lookup names; `None` for one that no page
/// describes.
pub open spec fn table_of(names: Seq<String>) -> Option<(Text, Option<Text>)> {
    let table = unescaped(names[0]@);
    if names.len() == 0 || names.len() > 2 || table.len() == 0 {
        None
    } else if names.len() == 1 {
        Some((table, None))
    } else if unescaped(names[1]@).len() == 0 {
        None
    } else {
        Some((table, Some(unescaped(names[1]@))))
    }
}

/// What a row of a table has in the column that is looked in. "If no column is
/// specified, the search defaults to looking for values in the key column", which
/// whoever made the table chose: for Exabeam to say, from the row.
pub open spec fn looked_in(q: Asked, key: Option<Text>, row: Record) -> Value {
    match key {
        Some(key) => one(column(Value::Map(stored(row)), doubled(key))),
        None => one(answer(q.env, "key column"@, seq![Value::Map(visible(stored(row)))])),
    }
}

/// Whether two values have the same text, or some of their elements do: "Context
/// search performs case insensitive, exact match searching".
pub open spec fn same_text(a: Value, b: Value) -> bool {
    exists|i: int, j: int|
        0 <= i < listed(a).len() && 0 <= j < listed(b).len() && (as_text(
            #[trigger] listed(a)[i],
        ) matches Some(x) && as_text(#[trigger] listed(b)[j]) matches Some(y) && fold(
            Case::Simple,
            x,
        ) == fold(Case::Simple, y))
}

/// `field IN "Table"."Column"`: "Checks if the field has a value that is listed in a
/// specific column of a specified context table".
pub open spec fn in_table(q: Asked, name: Text, names: Seq<String>, at: ByteSpan) -> bool {
    match table_of(names) {
        None => unsaid(q, "IN"@, at),
        Some((table, key)) => {
            let rows = (q.env.references)(table);
            let v = value_of(q, field_of(q, name));
            exists|i: int|
                0 <= i < rows.len() && same_text(looked_in(q, key, #[trigger] rows[i]), v)
        },
    }
}

// ---- Free text
/// Every value of the event, in one list.
pub open spec fn all_values(q: Asked) -> Seq<Value> {
    leaves(Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0))))
}

/// The search is performed "across all fields being analyzed": the text of the event,
/// one value behind the other. Its words may be in different ones. The page also has
/// "against the raw log data", which an event need not have among its fields (#5456).
pub open spec fn event_text(q: Asked) -> Text {
    joined(all_values(q).map_values(|v: Value| as_text(v)->0), " "@)
}

/// Whether some value of the event is so.
pub open spec fn anywhere_in_event(q: Asked, is: spec_fn(Text) -> bool) -> bool {
    exists|i: int|
        0 <= i < all_values(q).len() && (as_text(#[trigger] all_values(q)[i]) matches Some(s) && is(
            s,
        ))
}

/// A value that stands alone.
pub open spec fn free(q: Asked, value: Text, at: ByteSpan) -> bool {
    let text = text_of(value);
    let case = folding(q, text);
    if keyword(value) is Some {
        anywhere_in_event(q, |s: Text| contains(s, keyword(value)->0))
    } else if body(value) == "*"@ {
        // "Not allowed in search queries as a standalone expression."
        unsaid(q, "*"@, at)
    } else if part_keyword(value) {
        unsaid(q, "`"@, at)
    } else if wild(value) {
        anywhere_in_event(q, |s: Text| word_like(text_words(q), case, s, glyphs(body(value))))
    } else if wordless(text) {
        !other(q, "no_words"@) && anywhere_in_event(q, |s: Text| contains(s, text))
    } else {
        has_words(text_words(q), case, event_text(q), text)
    }
}

/// A function that stands alone: "Searches for records that have a raw log that
/// matches". "An event need not have the raw log among its fields": for Exabeam to
/// say, from the pattern.
pub open spec fn call_holds(q: Asked, name: Text, given: Seq<String>, at: ByteSpan) -> bool {
    let small = lower(name);
    if given.len() != 1 {
        unsaid(q, name, at)
    } else if small == "rgx"@ {
        unsaid_of(q, "RGX"@, body(given[0]@))
    } else if small == "rgxi"@ {
        unsaid_of(q, "RGXI"@, body(given[0]@))
    } else if small == "wld"@ {
        unsaid_of(q, "WLD"@, body(given[0]@))
    } else if small == "wldi"@ {
        unsaid_of(q, "WLDI"@, body(given[0]@))
    } else {
        unsaid(q, name, at)
    }
}

// ---- Filters
/// How deep connectives may be in each other and still be lowered. What is deeper, a
/// module cannot hold: it is a box.
pub open spec fn deep() -> nat {
    12
}

/// Whether no page says how a term is joined to the one before it: "Terms side by
/// side are AND between free text only; elsewhere no page says AND or OR."
pub open spec fn unjoined(of: Seq<Link>, i: int) -> bool {
    0 < i < of.len() && !of[i].joined && !(is_free(of[i - 1]) && is_free(of[i]))
}

/// Free text as it is.
pub open spec fn is_free(of: Link) -> bool {
    of.bare && of.part.says is Free
}

/// Whether a chain has such a place.
pub open spec fn has_unjoined(of: Seq<Link>) -> bool {
    exists|i: int| #[trigger] unjoined(of, i)
}

/// Whether an alternative starts at a term, where terms side by side are `OR`.
pub open spec fn parts_at(of: Seq<Link>, at: int) -> bool {
    at == 0 || unjoined(of, at)
}

/// Whether two terms are in one alternative, where terms side by side are `OR`: `AND`
/// binds first.
pub open spec fn together(of: Seq<Link>, from: int, to: int) -> bool {
    from <= to && forall|i: int| from < i <= to ==> !#[trigger] unjoined(of, i)
}

/// Whether a filter finds an event, `depth` connectives deep. A test is true or
/// false for every event: "every test but `null` is false on a field with no value.
/// So NOT of one of them keeps the event".
pub open spec fn holds(q: Asked, of: Part, depth: nat) -> bool
    decreases of,
{
    match of.says {
        Says::Or(parts) => if depth >= deep() {
            unsaid(q, "nested filter"@, of.at)
        } else {
            exists|i: int| 0 <= i < parts@.len() && holds(q, #[trigger] parts@[i], depth + 1)
        },
        Says::And(links) => if depth >= deep() {
            unsaid(q, "nested filter"@, of.at)
        } else if has_unjoined(links@) && other(q, "adjacent"@) {
            exists|from: int|
                0 <= from < links@.len() && #[trigger] parts_at(links@, from) && forall|i: int|
                    0 <= i < links@.len() && together(links@, from, i) ==> holds(
                        q,
                        (#[trigger] links@[i]).part,
                        depth + 2,
                    )
        } else {
            forall|i: int|
                0 <= i < links@.len() ==> holds(
                    q,
                    (#[trigger] links@[i]).part,
                    if has_unjoined(links@) {
                        depth + 2
                    } else {
                        depth + 1
                    },
                )
        },
        Says::Not(part) => if depth >= deep() {
            unsaid(q, "nested filter"@, of.at)
        } else {
            !holds(q, *part, depth + 2)
        },
        Says::Field(name, sign, asks) => field_holds(q, name@, sign, asks, of.at),
        Says::In(name, names) => in_table(q, name@, names@, of.at),
        Says::Call(name, given) => call_holds(q, name@, given@, of.at),
        Says::Free(value) => free(q, value@, of.at),
        Says::Deep => unsaid(q, "nested filter"@, of.at),
        Says::Broken => unsaid(q, "term"@, of.at),
    }
}

/// Whether a filter looks in a table.
pub open spec fn looks_in(of: Part, table: Text) -> bool
    decreases of,
{
    match of.says {
        Says::Or(parts) => exists|i: int|
            0 <= i < parts@.len() && looks_in(#[trigger] parts@[i], table),
        Says::And(links) => exists|i: int|
            0 <= i < links@.len() && looks_in((#[trigger] links@[i]).part, table),
        Says::Not(part) => looks_in(*part, table),
        Says::In(_, names) => table_of(names@) matches Some((of, _)) && of == table,
        _ => false,
    }
}

/// Whether a query that is one filter finds an event. "There must be at least one
/// entry in the context table in order for search results to be returned."
pub open spec fn finds(q: Asked, of: Part) -> bool {
    holds(q, of, 0) && forall|table: Text| #[trigger]
        looks_in(of, table) ==> (q.env.references)(table).len() > 0
}

} // verus!
