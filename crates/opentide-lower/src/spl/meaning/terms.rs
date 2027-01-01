//! What the terms of a `search` mean: for which events a condition holds, and which
//! window its times set.
//!
//! "Profile" quotes `data/catalogs/spl/mir/profile.toml`, "cases" are those of
//! `tests/cases/spl.json`, and "#5529", "#5530", "#5244" and "#5632" are issues of
//! opentidehq/opentide that record what Splunk Enterprise 10.6.1 answered.
//!
//! A part that only Splunk can say is a box: `says_so` of a name and arguments that
//! the lowering writes too, so that both ask the same question.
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
use super::super::cuts::{
    INDEXED, INDEXED_NAME, TERM, TERM_NAME, WRITTEN, WRITTEN_NAME, minor_mark, word_mark,
};
#[cfg(verus_keep_ghost)]
use super::super::plain;
#[cfg(verus_keep_ghost)]
use super::{On, field, plain as as_splunk_has, whole_row, zone_of};
#[cfg(verus_keep_ghost)]
use crate::glob::{self, Part};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, says_so, there};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Run;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{first_in, last_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::time_or_missing;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{is_finite, number, real_times};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    civil, contains, day_number, digits_value, fold, has_word, leading, read_number, words,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, key, keys, listed, one, texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Edges, WordPart};
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::{ahead, shown_at};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;

verus! {

// ---- Boxes
/// What only Splunk can say of an event: "a box". It is asked of the part as it is
/// written and of the row.
pub open spec fn splunk_says(on: On, name: Text, written: Text) -> bool {
    says_so(on.env, name, seq![Value::Str(written), whole_row(on)])
}

/// A macro that nobody gave: a box of its name between backticks, with the row, with
/// what its place adds, and with what it is given.
pub(in crate::spl) open spec fn macro_box(on: On, of: plain::Called, more: Seq<Value>) -> bool {
    says_so(
        on.env,
        "`"@ + of.name@ + "`"@,
        seq![whole_row(on)] + more + match of.given {
            Some(given) => seq![Value::Str(given@)],
            None => Seq::empty(),
        },
    )
}

/// "A macro that nobody gave" may stand for any terms.
pub(in crate::spl) open spec fn macro_says(on: On, of: plain::Called) -> bool {
    macro_box(on, of, Seq::empty())
}

// ---- What a text of the search says
/// A text as Splunk reads it: without the quotes around its parts, `\\` and `\"` as
/// one character, and "a backslash before anything but `\` and `"` is dropped, in a
/// word as in a value" (#5529). So `\*` is a `*`, a wildcard, also in quotes (#5244).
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
/// length of a prefix. `10.0.0.0/33` is a text (#5244).
pub open spec fn is_network(t: Text) -> bool {
    read_network(t) matches Some((_, _, Some(_)))
}

/// A text without the spaces at its start and end.
pub open spec fn trimmed(s: Text) -> Text
    decreases s.len(),
{
    if s.len() > 0 && s[0] == ' ' {
        trimmed(s.skip(1))
    } else if s.len() > 0 && s.last() == ' ' {
        trimmed(s.drop_last())
    } else {
        s
    }
}

/// The number that a field's value reads as, also with spaces around it: `v=5` finds
/// `" 5"` and `"5 "` as it finds `+5`, `5.` and `5e0`, and `0x5` is a text. So is a
/// number past a double: `v<5` finds `1e400`, `v>5` does not (#5244).
pub open spec fn number_of(x: Value) -> Option<Value> {
    match x {
        Value::Str(s) => written_number(trimmed(s)),
        _ => number(x),
    }
}

/// The number that a value of the search writes. Numbers past a double are texts:
/// `v=10e399` finds `10e399` alone (#5244, measured).
pub open spec fn written_number(t: Text) -> Option<Value> {
    match read_number(t) {
        Some(Value::Real(bits)) => if is_finite(bits) {
            read_number(t)
        } else {
            None
        },
        read => read,
    }
}

/// Whether one value of a field is the value of the search, which is no `*` alone.
pub open spec fn one_is(x: Value, t: Text, in_quotes: bool) -> bool {
    if is_network(t) {
        // Page of `search`, "CIDR matching": `ip="10.10.10.0/24"`, also in quotes. It
        // finds its own text too, and not `10.0.0.0/08` (#5244).
        ||| in_network(as_splunk_has(x), Value::Str(t)) is True
        ||| text_of(x) matches Some(s) && fold(Case::Ascii, s) == fold(Case::Ascii, t)
    } else if !in_quotes && written_number(t) is Some && number_of(as_splunk_has(x)) is Some {
        // "`search u=10` keeps 10, 010, 10.0 and 1e1, `search u="10"` keeps 10".
        key(number_of(as_splunk_has(x))->0) == key(written_number(t)->0)
    } else {
        // "`search` compares texts without the case of A to Z alone ... also in
        // globs" (profile, "letter case").
        text_of(x) matches Some(s) && glob::is_like(Value::Str(s), starred(t), Case::Ascii)
    }
}

/// `field=value`. `field=*` is true of any value, also an empty text: "`""` is a
/// value: `u=*` keeps it" (profile, "missing"). `u=""` finds an empty `u` and no
/// missing one (#5244).
///
/// A `*` inside a value is plain matching of the value. What the index loses on the
/// way to it is not said here, since it is no property of the event (#5244,
/// measured). As a field filter, 98 patterns over 1,050 pairs differed in nothing.
/// In the search that reads the index, a piece between two breakers with a `*` in it
/// and text after the `*` (`S*G01`, `Windows*evil`, `/a*c`) needs one word of the
/// index that matches it: `productID=S*G01` can lose SC-MG-G01. It hangs on the other
/// terms and on how many events there are (all found at 60 in a source, lost from 120
/// on). `n=5` can lose `05` the same way. `NOT` and `!=` never lose.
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
/// field"). "An order compared with a list is false" (profile, "lists"). A number
/// without quotes is compared as a number where the field's value is one. Else both
/// are texts, the value of the search as it is written (`1.50` stays `1.50`),
/// "without the case of A to Z" (profile, "letter case"), and the empty text comes
/// first (#5244). A `*` is a character here (#5529).
pub(in crate::spl) open spec fn ordered(
    on: On,
    name: Text,
    sign: plain::Sign,
    t: Text,
    in_quotes: bool,
) -> Truth {
    let v = field(on, name);
    if !there(v) {
        Truth::Unknown
    } else if listed(one(v)).len() != 1 {
        Truth::False
    } else {
        let x = as_splunk_has(listed(one(v))[0]);
        if !in_quotes && written_number(t) is Some && number_of(x) is Some {
            said(stands(sign, keys(key(number_of(x)->0), key(written_number(t)->0))))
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
/// says which fields it reads. `eventtype`, which that page has too, is a field of the
/// events that Splunk found it for, and `hosttag` and `eventtypetag`, which it lists,
/// are plain fields (#5244, measured).
pub open spec fn no_field(name: Text) -> bool {
    ||| name == "savedsearch"@
    ||| name == "savedsplunk"@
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

/// How many backslashes stand at the end of a text.
pub open spec fn backslashes_behind(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && s.last() == '\\' {
        1 + backslashes_behind(s.drop_last())
    } else {
        0
    }
}

/// Whether a value without quotes ends in a backslash that pairs with none: `v=x\`
/// and `v=x\\\` find neither `x\` nor `x\\`, while `v=x\\` finds `x\` (#5244).
pub open spec fn loose_backslash(value: Text) -> bool {
    !quoted(value) && backslashes_behind(value) % 2 == 1
}

/// A comparison. One that lacks a part, one whose value is not a word, a number or a
/// text, one with a loose backslash, and one with a word of the window
/// (`earliest!=-1h`, `hoursago=2`, #5530) are Splunk's to say.
pub(in crate::spl) open spec fn comparison(on: On, of: plain::Compare) -> Truth {
    let boxed = said(splunk_says(on, "search"@, of.text@));
    match (of.field, of.sign, of.value) {
        (Some(name), Some(sign), Some(value)) => if of.is_time || window_word(name@) || no_field(
            name@,
        ) {
            boxed
        } else {
            match value {
                plain::Given::Written(w) => if loose_backslash(w@) {
                    boxed
                } else {
                    compared(on, name@, sign, w@)
                },
                // A macro as a value is asked with its field, by the whole comparison.
                _ => boxed,
            }
        },
        _ => boxed,
    }
}

/// One value of the list of `IN` in the field `name`. What is not written is asked
/// with its field.
pub(in crate::spl) open spec fn listed_is(
    on: On,
    of: plain::Among,
    name: Text,
    value: plain::Given,
) -> bool {
    match value {
        // `v IN (x\, x)` finds `x` and not `x\`: what `x\` alone asks is Splunk's to say
        // (#5244).
        plain::Given::Written(w) => if loose_backslash(w@) {
            says_so(on.env, "search"@, seq![Value::Str(w@), whole_row(on), Value::Str(name)])
        } else {
            equals(on, name, spoken(w@), quoted(w@))
        },
        plain::Given::Macro(called) => macro_box(on, called, seq![Value::Str(name)]),
        plain::Given::Unread(written) => says_so(
            on.env,
            "search"@,
            seq![Value::Str(written@), whole_row(on), Value::Str(name)],
        ),
        // A list inside the list.
        plain::Given::List => splunk_says(on, "IN"@, of.text@),
    }
}

/// `field IN (a, b)` is `field=a OR field=b` (page of `search`, "Filter using the IN
/// operator", with wildcards; #5244: `"*"` finds any value, `""` an empty one, and
/// `NOT` keeps the row without the field). A list that a macro stands for, and a list
/// whose field is no plain field, are Splunk's to say.
pub(in crate::spl) open spec fn among(on: On, of: plain::Among) -> bool {
    match (of.field, of.values) {
        (Some(name), Some(values)) if !no_field(name@) && !window_word(name@) => exists|i: int|
            0 <= i < values@.len() && listed_is(on, of, name@, (#[trigger] values@[i]).0),
        _ => splunk_says(on, "IN"@, of.text@),
    }
}

// ---- The words of an event
// The words of the index and of a phrase are cut by the patterns of `cuts.rs`. The
// module declares the same patterns under the same names.
/// Whether a text has a part of a value, when both are cut by this pattern.
pub open spec fn cut_has(name: Text, pattern: Text, part: WordPart, s: Text, v: Text) -> bool {
    has_word(Map::<Text, Text>::empty().insert(name, pattern), name, part, s, v)
}

/// A module that declares the pattern under this name cuts the same way.
pub proof fn lemma_cut_has(
    own: Map<Text, Text>,
    name: Text,
    pattern: Text,
    part: WordPart,
    s: Text,
    v: Text,
)
    requires
        own.contains_key(name),
        own[name] == pattern,
    ensures
        has_word(own, name, part, s, v) == cut_has(name, pattern, part, s, v),
{
    let alone = Map::<Text, Text>::empty().insert(name, pattern);
    assert(words(own, name, s) == words(alone, name, s));
    assert(words(own, name, v) == words(alone, name, v));
}

/// Whether the index has a part of a word.
pub open spec fn in_words(part: WordPart, s: Text, v: Text) -> bool {
    cut_has(INDEXED_NAME@, INDEXED@, part, s, v)
}

/// Whether the words of a phrase are words of the index too: `20b.c` does not find
/// `a%20b.c` (#5244). With a `*` before the phrase its first word may be the end of
/// one (`*cmd.exe` finds `x%2cmd.exe`, #5244). With a `*` behind it its last word
/// only has to begin one (`a%2*` does not find `a%20b`, #5632).
pub open spec fn indexed_too(s: Text, v: Text, front: bool, behind: bool) -> bool {
    let at = words(Map::<Text, Text>::empty().insert(INDEXED_NAME@, INDEXED@), INDEXED_NAME@, v);
    forall|i: int|
        0 <= i < at.len() ==> {
            let (from, to) = #[trigger] at[i];
            let word = v.subrange(from as int, to as int);
            if front && from == 0 {
                true
            } else if behind && to == v.len() {
                in_words(WordPart::Prefix, s, word)
            } else {
                in_words(WordPart::Whole, s, word)
            }
        }
}

/// Whether every character is a word's: no breaker is in the text.
pub open spec fn one_word(t: Text) -> bool {
    forall|i: int| 0 <= i < t.len() ==> word_mark(#[trigger] t[i])
}

/// White space.
pub open spec fn blank(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\n' || c == '\r'
}

/// Whether a text is white space and nothing else.
pub open spec fn all_blank(t: Text) -> bool {
    forall|i: int| 0 <= i < t.len() ==> blank(#[trigger] t[i])
}

/// Whether a text has white space.
pub open spec fn has_blank(t: Text) -> bool {
    exists|i: int| 0 <= i < t.len() && blank(#[trigger] t[i])
}

/// Whether a `*` stands at the start.
pub open spec fn star_before(w: Text) -> bool {
    w.len() > 0 && w[0] == '*'
}

/// Whether a `*` stands at the end.
pub open spec fn star_behind(w: Text) -> bool {
    w.len() > 0 && w.last() == '*'
}

/// A text without the `*`s at its start.
pub open spec fn after_stars(w: Text) -> Text
    decreases w.len(),
{
    if star_before(w) {
        after_stars(w.skip(1))
    } else {
        w
    }
}

/// A text without the `*`s at its end.
pub open spec fn before_stars(w: Text) -> Text
    decreases w.len(),
{
    if star_behind(w) {
        before_stars(w.drop_last())
    } else {
        w
    }
}

/// A word without the `*`s at its ends.
pub open spec fn between_stars(w: Text) -> Text {
    before_stars(after_stars(w))
}

/// Whether a text has a word or a phrase, both already in the case that counts. `w`
/// has no `*` inside. White space alone, and what has a `*` at both ends, is looked
/// for as it stands. One word is taken as the index has it; with a `*` before it, or
/// with a breaker in it, the event's text is compared, and only letters, digits, `^`,
/// `` ` `` and `~` next to its ends stop it (#5244). A `*` at the start lets it begin
/// inside another word, one at the end lets it go on.
pub open spec fn text_has(s: Text, w: Text) -> bool {
    let (front, behind, v) = (star_before(w), star_behind(w), between_stars(w));
    let part = if front {
        WordPart::Suffix
    } else if behind {
        WordPart::Prefix
    } else {
        WordPart::Whole
    };
    if front && behind || all_blank(v) {
        contains(s, v)
    } else if !front && one_word(v) {
        in_words(part, s, v)
    } else {
        cut_has(WRITTEN_NAME@, WRITTEN@, part, s, v) && indexed_too(s, v, front, behind)
    }
}

/// Whether one of the texts of `_raw` is so, in the case that counts. "When searching
/// for strings and quoted strings ... Splunk software searches the _raw field" (page
/// of `search`).
pub open spec fn in_raw(on: On, case: Case, so: spec_fn(Text) -> bool) -> bool {
    some_value(field(on, "_raw"@), |x: Value| text_of(x) matches Some(s) && so(fold(case, s)))
}

/// A word or a phrase without its quotes and backslashes, or what `CASE` holds, in
/// any case or in the exact one. Nothing but `*`, or nothing: "every event has" it
/// (profile, "words"). A `*` with text on both sides, or `*`s at both ends around
/// white space, are Splunk's to say.
pub open spec fn worded(on: On, w: Text, case: Case) -> bool {
    let v = between_stars(w);
    if v.len() == 0 {
        true
    } else if v.contains('*') || star_before(w) && star_behind(w) && has_blank(v) {
        let args = seq![field(on, "_raw"@), Value::Str(w)];
        says_so(
            on.env,
            "search"@,
            if case is Exact {
                args.push(Value::Str("CASE"@))
            } else {
                args
            },
        )
    } else {
        in_raw(on, case, |s: Text| text_has(s, fold(case, w)))
    }
}

/// A text without the double quotes around the whole of it. Single quotes are
/// characters like any other, a major breaker: `'foo'` and `CASE('Foo')` find
/// `x 'Foo' y` and not `x Foo y` (#5244, measured).
pub open spec fn unquoted(s: Text) -> Text {
    if s.len() >= 2 && s[0] == '"' && s.last() == '"' {
        s.subrange(1, s.len() - 1)
    } else {
        s
    }
}

/// A text where each backslash takes the character after it: "A backslash is
/// dropped, and takes the character after it" (profile, "words").
pub open spec fn unescaped(s: Text) -> Text
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0] == '\\' && s.len() > 1 {
        seq![s[1]] + unescaped(s.skip(2))
    } else {
        seq![s[0]] + unescaped(s.skip(1))
    }
}

/// A word or a phrase, in any case. The words `TERM()` and `CASE()`, in capitals, ask
/// nothing: "every event has them" (profile, "words"; #5244, measured). `term()` and
/// `case()` are words like any other.
pub open spec fn word(on: On, written: Text) -> bool {
    // `\*` is a `*` (#5244): `unescaped` drops the backslash before the `*`s are read.
    written == "TERM()"@ || written == "CASE()"@ || worded(
        on,
        unescaped(unquoted(written)),
        Case::Ascii,
    )
}

// ---- `TERM` and `CASE`
/// The codes that are major breakers, in small letters.
pub open spec fn has_code(t: Text) -> bool {
    let s = fold(Case::Ascii, t);
    ||| contains(s, "%2520"@) || contains(s, "%2526"@) || contains(s, "%20"@)
    ||| contains(s, "%21"@) || contains(s, "%26"@) || contains(s, "%28"@)
    ||| contains(s, "%29"@) || contains(s, "%2b"@) || contains(s, "%2c"@)
    ||| contains(s, "%3a"@) || contains(s, "%3b"@) || contains(s, "%3d"@)
    ||| contains(s, "%5b"@) || contains(s, "%5d"@) || contains(s, "%7c"@)
    ||| contains(s, "%0a"@)
}

/// Whether a text has a major breaker: a character that is no letter of a word, no
/// minor breaker and no `*`, a code, or `--`.
pub open spec fn has_major(t: Text) -> bool {
    ||| exists|i: int|
        0 <= i < t.len() && #[trigger] t[i] != '*' && !word_mark(t[i]) && !minor_mark(t[i])
    ||| contains(t, "--"@)
    ||| has_code(t)
}

/// Whether a text has a minor breaker.
pub open spec fn has_minor(t: Text) -> bool {
    exists|i: int| 0 <= i < t.len() && minor_mark(#[trigger] t[i])
}

/// Whether `TERM`'s cut finds it, between the major breakers.
pub open spec fn term_has(s: Text, w: Text) -> bool {
    let (front, behind, v) = (star_before(w), star_behind(w), between_stars(w));
    if front && behind {
        contains(s, v)
    } else {
        cut_has(
            TERM_NAME@,
            TERM@,
            if front {
                WordPart::Suffix
            } else if behind {
                WordPart::Prefix
            } else {
                WordPart::Whole
            },
            s,
            v,
        )
    }
}

/// Whether what `TERM` or `CASE` holds still has a double quote or a backtick.
pub open spec fn has_quote(t: Text) -> bool {
    t.contains('"') || t.contains('`')
}

/// `TERM(x)` and `CASE(x)`: "`TERM()` and `CASE()` ask nothing" (profile, "words");
/// "`CASE(x)` is exact" (profile, "letter case"). `TERM` without a minor breaker is
/// a word. With one it is found between the major breakers, and in the first search
/// outside `NOT` and `OR`, without a `*` or with one at both ends, that is all.
/// Elsewhere it "is a phrase" too (profile, "words"; #5244), and where the term and
/// the phrase differ Splunk says. `first` says that this is the first search,
/// outside `NOT` and `OR`.
pub(in crate::spl) open spec fn directive(on: On, of: plain::Directive, first: bool) -> bool {
    let boxed = splunk_says(on, "search"@, of.text@);
    match of.inside {
        None => boxed,
        Some(inside) => if has_quote(unquoted(inside@)) {
            boxed
        } else {
            let w = unescaped(unquoted(inside@));
            if !of.is_term {
                // Measured and not said: `CASE(cmd.exe)` finds `%7Ccmd.exe` (#5632).
                worded(on, w, Case::Exact)
            } else if has_major(w) {
                // So is `TERM('a.b')`: it finds nothing in the first search and `x 'a.b' y`
                // in a later one (#5244, measured).
                boxed
            } else if !has_minor(w) {
                worded(on, w, Case::Ascii)
            } else if between_stars(w).contains('*') {
                boxed
            } else {
                // Measured and not said: `TERM(*cmd.exe)` does not find
                // `%2cmd.exe` (#5632).
                let term = in_raw(on, Case::Ascii, |s: Text| term_has(s, fold(Case::Ascii, w)));
                if first && star_before(w) == star_behind(w) || term {
                    term
                } else if in_raw(on, Case::Ascii, |s: Text| text_has(s, fold(Case::Ascii, w))) {
                    boxed
                } else {
                    false
                }
            }
        },
    }
}

// ---- A subsearch
/// The rows that a subsearch gives, in their order. Said elsewhere.
pub(in crate::spl) uninterp spec fn results(on: On, of: plain::Pipeline) -> Seq<Record>;

/// The names of the columns that a subsearch gives, as a search names them, where the
/// search says them; none where it does not. Said elsewhere.
pub(in crate::spl) uninterp spec fn columns_said(of: plain::Pipeline) -> Option<Seq<Text>>;

/// The name in the search of a column of a module: one `$` less where it has two.
pub open spec fn name_of(column: Text) -> Text {
    if column.len() > 0 && column[0] == '$' {
        column.skip(1)
    } else {
        column
    }
}

/// Whether a column gives its value as search text, without its name: one named
/// `search` or `query` (page "Change the format of subsearch results").
pub open spec fn gives_text(name: Text) -> bool {
    name == "search"@ || name == "query"@
}

/// Whether a column of this name makes the whole subsearch Splunk's to say: a word of
/// the window, search text, or a name that is no field.
pub open spec fn unread_column(name: Text) -> bool {
    window_word(name) || gives_text(name) || no_field(name)
}

/// Whether a column of a subsearch's row makes a term: it has a value, also an empty
/// text, and its name does not begin with `_` (#5244, measured: `| format` leaves it
/// out).
pub open spec fn makes_term(c: (Text, Value)) -> bool {
    !(c.0.len() > 0 && c.0[0] == '_') && there(c.1)
}

/// The term that a column makes: `name="value"`, any one of them for a column of
/// several values. The value is written in quotes, so a `*` is a wildcard, a network
/// a network and an empty text a value (#5244, measured).
pub open spec fn column_holds(on: On, c: (Text, Value)) -> bool {
    some_value(c.1, |x: Value| text_of(x) matches Some(t) && equals(on, name_of(c.0), t, true))
}

/// A row is all of its terms. A row without any is dropped, so it does not hold.
pub open spec fn row_holds(on: On, row: Record) -> bool {
    let of = visible(row).filter(|c: (Text, Value)| makes_term(c));
    of.len() > 0 && forall|i: int| 0 <= i < of.len() ==> column_holds(on, #[trigger] of[i])
}

/// One of a subsearch's rows: nothing holds where it gives none. "A subsearch gives
/// 10000 rows" (profile, "limits").
pub open spec fn some_row(on: On, rows: Seq<Record>) -> bool {
    exists|i: int| 0 <= i < rows.len() && i < 10000 && row_holds(on, #[trigger] rows[i])
}

/// Whether the search says the columns of a subsearch, and each is a field.
pub(in crate::spl) open spec fn columns_read(of: plain::Pipeline) -> bool {
    columns_said(of) matches Some(names) && forall|i: int|
        0 <= i < names.len() ==> !unread_column(#[trigger] names[i])
}

/// `[ ... ]`: one of its rows. One whose columns the search does not say, or with a
/// column that is not read, is Splunk's to say.
pub(in crate::spl) open spec fn subsearch(
    on: On,
    pipeline: Option<plain::Pipeline>,
    written: Text,
) -> bool {
    match pipeline {
        Some(p) if columns_read(p) => some_row(on, results(on, p)),
        _ => splunk_says(on, "subsearch"@, written),
    }
}

// ---- A condition
/// What a condition is for an event. "`NOT` keeps the row" without the field, but
/// "an order is undecided there: `NOT n<3` is `n>=3`, and drops the row too"
/// (profile, "missing"): so the connectives are those of three values. `first` says
/// that this is the search that reads the index, outside `NOT` and `OR`.
pub(in crate::spl) open spec fn truth_of(on: On, of: plain::Asked, first: bool) -> Truth
    decreases of,
{
    match of.asks {
        plain::Asks::All(parts) => if exists|i: int|
            0 <= i < parts@.len() && truth_of(on, #[trigger] parts@[i], first) is False {
            Truth::False
        } else if exists|i: int|
            0 <= i < parts@.len() && truth_of(on, #[trigger] parts@[i], first) is Unknown {
            Truth::Unknown
        } else {
            Truth::True
        },
        plain::Asks::Any(parts) => if exists|i: int|
            0 <= i < parts@.len() && truth_of(on, #[trigger] parts@[i], false) is True {
            Truth::True
        } else if exists|i: int|
            0 <= i < parts@.len() && truth_of(on, #[trigger] parts@[i], false) is Unknown {
            Truth::Unknown
        } else {
            Truth::False
        },
        plain::Asks::Not(part) => not(truth_of(on, *part, false)),
        plain::Asks::Compare(c) => comparison(on, c),
        plain::Asks::Among(a) => said(among(on, a)),
        plain::Asks::Word(written) => said(word(on, written@)),
        plain::Asks::Directive(d) => said(directive(on, d, first)),
        plain::Asks::Macro(called) => said(macro_says(on, called)),
        plain::Asks::Rows(pipeline, written) => said(subsearch(on, pipeline, written@)),
        plain::Asks::Unread(written) => said(splunk_says(on, "search"@, written@)),
    }
}

/// Whether a condition of the search that reads the index holds.
pub(in crate::spl) open spec fn holds(on: On, of: plain::Asked) -> bool {
    truth_of(on, of, true) is True
}

/// The same of a `search` further down, which differs for `TERM` alone.
pub(in crate::spl) open spec fn later_holds(on: On, of: plain::Asked) -> bool {
    truth_of(on, of, false) is True
}

// ---- The window
// The window of `_time` is two values, `window_from` and `window_to`: each a time,
// `Missing` where it is no bound, or what Splunk answers, and `None` where the search sets
// no such end. An event is in it when its time is at `from` or after and before `to`.
// Where the search sets neither, the run's own window holds (`time_ends`).
/// A second in nanoseconds.
pub open spec fn nanos() -> int {
    1_000_000_000
}

/// An instant cut back to its second. An offset has no fraction of a second in Splunk
/// (#5244, measured: `-1h` is whole), and neither has `now` when it is written.
pub open spec fn to_second(at: int) -> int {
    at - at % nanos()
}

/// A named premise: the run starts at a whole second. Then `-1h` is an hour before
/// the start, and `latest=now` is the start.
pub open spec fn whole_run(on: On) -> bool {
    on.now % nanos() == 0
}

/// Such a run's start is its own whole second.
pub proof fn lemma_whole_run(on: On)
    requires
        whole_run(on),
    ensures
        to_second(on.now) == on.now,
{
}

/// How far the user's clocks are ahead of UTC at an instant.
pub open spec fn ahead_at(on: On, at: int) -> int {
    ahead(zone_of(on), at / nanos())
}

/// A named premise: the user's clocks do not change between two instants. A day is
/// then 24 hours.
pub open spec fn steady(on: On, one: int, other: int) -> bool {
    forall|at: int|
        one <= at <= other || other <= at <= one ==> #[trigger] ahead_at(on, at) == ahead_at(
            on,
            one,
        )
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

/// The units that are read, and their spellings (page "Time modifiers"), in any case of
/// A to Z: `-1D` is `-1d`, `-1M` a minute, `-1Mon` a month (#5244, measured). Quarters,
/// days of the week and what is below a second are Splunk's to say.
pub open spec fn unit(s: Text) -> Option<Unit> {
    let s = fold(Case::Ascii, s);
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
    } else if s == "y"@ || s == "yr"@ || s == "yrs"@ || s == "year"@ || s == "years"@ {
        Some(Unit::Months(12))
    } else {
        None
    }
}

/// The instant at which the user's clocks show the start of a day.
pub open spec fn midnight(zone: Text, day: int) -> int {
    shown_at(zone, day * 86400) * nanos()
}

/// An instant moved by so many of a unit. Days are 24 hours where the clocks do not
/// change on the way. Where they do, "`-1d` is a day of the calendar" (profile,
/// "time"): the clocks show the same time on the other day. Months are Splunk's to
/// say.
pub open spec fn moved(on: On, at: int, by: Unit, many: int) -> Option<int> {
    match by {
        Unit::Fixed(size) => Some(at + many * size),
        Unit::Days(size) => {
            let to = at + many * size * 86400 * nanos();
            let c = civil(zone_of(on), at);
            let day = day_number(c.year, c.month, c.day) + many * size;
            if steady(on, at, to) {
                Some(to)
            } else {
                Some(shown_at(zone_of(on), day * 86400 + c.second) * nanos() + c.nano)
            }
        },
        Unit::Months(_) => None,
    }
}

/// An instant cut back to the start of a unit: a snap always goes back (page "Time
/// modifiers"). Seconds, minutes and hours are cut from the epoch, also for a user
/// whose clocks are half an hour off; days, months and years on the user's clocks
/// (#5244, measured). A snap to a week or a quarter is Splunk's to say.
pub open spec fn snapped(zone: Text, at: int, to: Text) -> Option<int> {
    let c = civil(zone, at);
    match unit(to) {
        Some(Unit::Fixed(size)) => Some(at - at % size),
        Some(Unit::Days(size)) => if size == 1 {
            Some(midnight(zone, day_number(c.year, c.month, c.day)))
        } else {
            None
        },
        Some(Unit::Months(size)) => Some(
            midnight(zone, day_number(c.year, c.month - (c.month - 1) % size, 1)),
        ),
        None => None,
    }
}

/// How many letters, A to Z in either case, stand at the start of a text.
pub open spec fn run(s: Text) -> nat
    decreases s.len(),
{
    if s.len() > 0 && ('a' <= s[0] && s[0] <= 'z' || 'A' <= s[0] && s[0] <= 'Z') {
        1 + run(s.skip(1))
    } else {
        0
    }
}

/// A relative time from an instant: offsets, each a sign, an amount and a unit
/// (`-5d`, and `-h` for one hour), and snaps (`@d`, and several: `@d@h`), each read from
/// the left, so that an offset before a snap is applied first, and `@d-2h` moves after it
/// (page "Time modifiers"). An amount of seconds is read as `wrapped` says
/// (`-99999999999s`); one of another unit is not (`-4294967297h` and `-4294967297m` fail
/// the search, as their instants are not held; #5244, measured).
pub open spec fn relative(on: On, s: Text, at: int) -> Option<int>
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
        let sign: int = if s[0] == '-' {
            -1
        } else {
            1
        };
        match unit(name) {
            Some(by) => match (if by == Unit::Fixed(nanos()) {
                wrapped(many as nat)
            } else {
                Some(many)
            }) {
                Some(amount) => match moved(on, at, by, sign * amount) {
                    Some(next) => if rest.len() < s.len() {
                        relative(on, rest, next)
                    } else {
                        None
                    },
                    None => None,
                },
                None => None,
            },
            None => None,
        }
    } else if s[0] == '@' {
        let body = s.skip(1);
        let length = run(body) as int;
        let rest = body.skip(length);
        match snapped(zone_of(on), at, body.take(length)) {
            Some(next) => if rest.len() < s.len() {
                relative(on, rest, next)
            } else {
                None
            },
            None => None,
        }
    } else {
        None
    }
}

/// The amount of an offset in seconds as Splunk reads it: modulo 2^32, so that
/// `earliest=-4294967297` is a second ago and `-99999999999` and `-99999999999s` are
/// 1215752191 seconds ago (#5244, measured). Where what is left is 2^31 or more, which way
/// it is read is not measured (`-3000000000` fails the search, as either way gives), and
/// it is Splunk's to say.
pub open spec fn wrapped(n: nat) -> Option<int> {
    let w = (n % 4294967296) as int;
    if w < 2147483648 {
        Some(w)
    } else {
        None
    }
}

/// A number with its sign: "a number without a unit is seconds" from now
/// (#5530: `earliest=-3600`), its amount read as `wrapped` says.
pub open spec fn seconds_off(s: Text) -> Option<int> {
    if s.len() > 1 && (s[0] == '+' || s[0] == '-') && leading(s.skip(1)) == s.len() - 1 {
        match wrapped(digits_value(s.skip(1))) {
            Some(n) => Some(
                if s[0] == '-' {
                    -n
                } else {
                    n
                },
            ),
            None => None,
        }
    } else {
        None
    }
}

/// A value without the white space at its end, as Rust's `char::is_whitespace` has it:
/// the space, the tab, the line ends and the others.
pub open spec fn without_white_behind(s: Text) -> Text
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s.last()) {
        without_white_behind(s.drop_last())
    } else {
        s
    }
}

/// Whether a value ends in an offset: its last `+` or `-` comes after its last `@`.
/// `-1h`, `-3600`, `-1h-30m` and `@d-1h` do; `@h`, `-1h@h`, `now` and `1` do not.
pub open spec fn ends_in_offset(s: Text) -> bool
    decreases s.len(),
{
    if s.len() == 0 || s.last() == '@' {
        false
    } else if s.last() == '+' || s.last() == '-' {
        true
    } else {
        ends_in_offset(s.drop_last())
    }
}

/// The instant that a value is written for, before Splunk checks that it can hold it:
/// `now`, a whole number of seconds since the epoch, seconds with a sign, or offsets and a
/// snap. None for every other value, which is Splunk's to say (exact times, fractions,
/// `@w`, `@q`, months in an offset), also where it was measured. White space behind the
/// value is left out (as Rust's `char::is_whitespace` has it: `"-1h "`, a tab), where the
/// value ends in an offset; behind any other it fails the search (`refused`). With white
/// space in front it is an error too, and stays unread. `now` is in small letters only
/// (#5244, measured).
pub open spec fn written_at(on: On, value: Text) -> Option<int> {
    let s = without_white_behind(value);
    if s.len() < value.len() && !ends_in_offset(s) {
        None
    } else if s == "now"@ || s == "now()"@ {
        Some(to_second(on.now))
    } else if s.len() > 0 && leading(s) == s.len() {
        Some(digits_value(s) * nanos())
    } else if seconds_off(s) is Some {
        Some(to_second(on.now) + seconds_off(s)->0 * nanos())
    } else if s.len() > 0 && (s[0] == '+' || s[0] == '-' || s[0] == '@') {
        relative(on, s, to_second(on.now))
    } else {
        None
    }
}

/// Whether an instant is one that Splunk's times hold: from the epoch to 2^31 - 1 seconds
/// after it, 2038-01-19T03:14:07Z. `latest=2147483647` is read; `latest=2147483648`,
/// `latest=+<2^31 - now + 300>`, `latest=+4040d` (from 29 December 2026), and
/// `earliest=-<now + 600000>` and `-30000d` fail the search with "Invalid value", in
/// `search` and in `tstats`, also for `_index_earliest` and `_index_latest` (#5244,
/// measured). The epoch itself is held as `earliest=0` is.
pub open spec fn held_time(at: int) -> bool {
    0 <= at && at <= 2147483647 * nanos()
}

/// The instant, in nanoseconds, that a value of a word of the window stands for, where
/// Splunk reads it: what it is written for (`written_at`), where its times hold that. An
/// offset that comes to the epoch itself is Splunk's to say: `earliest=-<now>` starts a
/// second after it (#5244, measured).
pub open spec fn moment(on: On, value: Text) -> Option<int> {
    let s = without_white_behind(value);
    match written_at(on, value) {
        Some(at) => if held_time(at) && (at != 0 || s.len() > 0 && leading(s) == s.len()) {
            Some(at)
        } else {
            None
        },
        None => None,
    }
}

/// Whether Splunk fails the search on a value of a word of the window ("Invalid value
/// "now " for time term 'latest'"): white space behind a value that does not end in an
/// offset (`"now "`, `"now() "`, `"1 "`, `"@h "`, `"-1h@h "`), or an instant its times do
/// not hold (#5244, measured, in `search` and in `tstats`).
pub open spec fn refused(on: On, value: Text) -> bool {
    let s = without_white_behind(value);
    ||| s.len() < value.len() && !ends_in_offset(s)
    ||| written_at(on, value) matches Some(at) && !held_time(at)
}

/// The value of a word of the window: its time, or what Splunk answers, asked by the
/// word with the value as it is written.
pub open spec fn end_of(on: On, word: Text, value: Text) -> Value {
    match moment(on, value) {
        Some(at) => Value::Time(at),
        None => answer(on.env, word, seq![Value::Str(value), Value::Time(on.now)]),
    }
}

/// The value that counts of a word among the first `n` terms of the window. In
/// `search` "the value that is greatest as a text counts, in either order", in
/// `tstats` the last one (#5530): `last` says which.
pub(in crate::spl) open spec fn counting(
    times: Seq<plain::When>,
    word: Text,
    last: bool,
    n: int,
) -> Option<Text>
    decreases n,
{
    if n <= 0 || n > times.len() {
        None
    } else {
        let before = counting(times, word, last, n - 1);
        let here = times[n - 1];
        if here.word@ != word {
            before
        } else if !last && (before matches Some(other) && texts(other, here.value@) is After) {
            before
        } else {
            Some(here.value@)
        }
    }
}

/// Whether a condition, or one inside it, is so.
pub(in crate::spl) open spec fn somewhere(
    of: plain::Asked,
    so: spec_fn(plain::Asked) -> bool,
) -> bool
    decreases of,
{
    so(of) || match of.asks {
        plain::Asks::All(parts) => exists|i: int|
            0 <= i < parts@.len() && somewhere(#[trigger] parts@[i], so),
        plain::Asks::Any(parts) => exists|i: int|
            0 <= i < parts@.len() && somewhere(#[trigger] parts@[i], so),
        plain::Asks::Not(part) => somewhere(*part, so),
        _ => false,
    }
}

/// Whether a term of a condition has a word of the window: with a sign that is not
/// `=`, in a group, under `NOT` or `OR`, in a list of `IN`, or an older word.
pub(in crate::spl) open spec fn has_time_word(of: plain::Asked) -> bool {
    match of.asks {
        plain::Asks::Compare(c) => c.is_time || (c.field matches Some(name) && window_word(name@)),
        plain::Asks::Among(a) => a.field matches Some(name) && window_word(name@),
        _ => false,
    }
}

/// Whether a term is a subsearch that surely gives a word of the window: the search
/// says such a column. One that begins with `_` is left out (#5244, measured).
pub(in crate::spl) open spec fn surely_sets(of: plain::Asked) -> bool {
    of.asks matches plain::Asks::Rows(Some(p), _) && columns_said(p) matches Some(names) && exists|
        i: int,
    |
        0 <= i < names.len() && window_word(#[trigger] names[i]) && !(names[i].len() > 0
            && names[i][0] == '_')
}

/// Whether a term is a subsearch that only may give one: its columns are not said, or
/// it gives search text.
pub(in crate::spl) open spec fn may_set(of: plain::Asked) -> bool {
    match of.asks {
        plain::Asks::Rows(Some(p), _) => match columns_said(p) {
            Some(names) => exists|i: int| 0 <= i < names.len() && gives_text(#[trigger] names[i]),
            None => true,
        },
        plain::Asks::Rows(None, _) => true,
        _ => false,
    }
}

/// Whether the value of an `earliest` is `0`: "earliest=0 in the search string indicates that
/// time is not used in the search" (Search Manual, "Specify time modifiers in your search").
/// `0`, `00` and `"0"` alike; `"0 "` fails the search, so it is not one (#5244, measured).
pub(in crate::spl) open spec fn all_time(value: Text) -> bool {
    value.len() > 0 && leading(value) == value.len() && digits_value(value) == 0
}

/// Whether a word selects by `_indextime` and sets no window of `_time`: "Similar to
/// `earliest` and `latest` for the `_time` field, you can use ... `_index_earliest` and
/// `_index_latest` to search for events based on `_indextime`", and "your search must also
/// have an event-time window" (page "Time modifiers"). Beside one the window of the run, or
/// the one a subsearch gives, holds as it would without it (#5244, measured).
pub(in crate::spl) open spec fn by_index(word: Text) -> bool {
    index_start(word) || index_end(word)
}

/// Whether a text is a sign of a word of the window that is not `=`, as `plain::When` keeps
/// it behind its word.
pub open spec fn sign_text(t: Text) -> bool {
    t == "!="@ || t == "<"@ || t == ">"@ || t == "<="@ || t == ">="@
}

/// Whether a word is `base`, or `base` with a sign that is not `=`.
pub open spec fn signed_or_not(word: Text, base: Text) -> bool {
    word == base || word.len() > base.len() && word.take(base.len() as int) == base && sign_text(
        word.skip(base.len() as int),
    )
}

/// Whether a word is `_index_earliest`, with any sign: in `search`, `_index_earliest!=t`,
/// `<t`, `>t`, `<=t` and `>=t` keep the events indexed at `t` or after, as
/// `_index_earliest=t` does, beside the run's window (#5244, measured).
pub open spec fn index_start(word: Text) -> bool {
    signed_or_not(word, "_index_earliest"@)
}

/// The same of `_index_latest`: with any sign it keeps the events indexed before `t`
/// (#5244, measured).
pub open spec fn index_end(word: Text) -> bool {
    signed_or_not(word, "_index_latest"@)
}

/// Whether the window is replaced, so that both its ends are Splunk's: by an older
/// word, a sign that is not `=`, or a term inside the condition that sets the window
/// (#5530, #5244). What such a word asks of an event is its own box, at its place in the
/// condition.
pub(in crate::spl) open spec fn window_replaced(of: plain::Search) -> bool {
    ||| exists|i: int|
        0 <= i < of.times@.len() && !known_word((#[trigger] of.times@[i]).word@) && !by_index(
            of.times@[i].word@,
        )
    ||| of.terms matches Some(terms) && somewhere(terms, |part: plain::Asked| sets_window(part))
}

/// Whether `tstats` has a window that is Splunk's to say: one beside `_index_earliest` or
/// `_index_latest` with a sign that is not `=`. There `_index_earliest!=t` and
/// `_index_earliest>=t` find nothing, under every run (#5244, measured), which a box can
/// say; the other signs are not measured.
pub(in crate::spl) open spec fn tstats_unmeasured(of: plain::Search, last: bool) -> bool {
    &&& last
    &&& exists|i: int|
        0 <= i < of.times@.len() && by_index((#[trigger] of.times@[i]).word@) && !(
        of.times@[i].word@ == "_index_earliest"@ || of.times@[i].word@ == "_index_latest"@)
}

/// Whether the value that counts of `latest` in `tstats` is `0` where no start counts beside
/// it: then `tstats` has no end, nor a start, also under a run of three hours; with an
/// `earliest` that is not `0` it is the epoch, so that the start is after the end (#5244,
/// measured). In `search` `latest=0` is always the epoch, and finds nothing.
pub(in crate::spl) open spec fn tstats_all_time(of: plain::Search, last: bool) -> bool {
    &&& last
    &&& counting(of.times@, "latest"@, last, of.times@.len() as int) matches Some(value)
    &&& all_time(value)
    &&& !(counting(of.times@, "earliest"@, last, of.times@.len() as int) matches Some(from)
        && !all_time(from))
}

/// The terms that are written outside the condition and set the window, in the order
/// written, as the values their boxes are asked: each its word, with its sign where it is
/// not `=`, then its value as it is written. The word is asked too, since `earliest=-4h`
/// and `latest=-4h` beside one subsearch set other windows (review of #5752, measured).
/// Those of `_index_earliest` and `_index_latest` set none (`by_index`).
pub(in crate::spl) open spec fn written_setters(times: Seq<plain::When>, n: int) -> Seq<Value>
    decreases n,
{
    if n <= 0 || n > times.len() {
        Seq::empty()
    } else if by_index(times[n - 1].word@) {
        written_setters(times, n - 1)
    } else {
        written_setters(times, n - 1).push(Value::Str(times[n - 1].word@)).push(
            Value::Str(times[n - 1].value@),
        )
    }
}

/// The text of a term as it is written, for a term that has one of its own.
pub(in crate::spl) open spec fn term_text(of: plain::Asked) -> Text {
    match of.asks {
        plain::Asks::Compare(c) => c.text@,
        plain::Asks::Among(a) => a.text@,
        plain::Asks::Rows(_, written) => written@,
        _ => Seq::empty(),
    }
}

/// How many terms stand directly in a condition.
pub(in crate::spl) open spec fn count_inside(of: plain::Asked) -> int {
    match of.asks {
        plain::Asks::All(parts) => parts@.len() as int,
        plain::Asks::Any(parts) => parts@.len() as int,
        plain::Asks::Not(_) => 1,
        _ => 0,
    }
}

/// Whether a term of a condition sets the window from within: one with a word of the
/// window, a subsearch that surely gives one, or one that only may. A subsearch's window
/// replaces the run's as a written one does, also where nothing is written beside it: under
/// a run of the last three hours, `[| makeresults | eval search="earliest=-4h" | fields
/// search]` finds an event of three hours and twenty minutes ago (#5244, measured).
pub(in crate::spl) open spec fn sets_window(of: plain::Asked) -> bool {
    has_time_word(of) || surely_sets(of) || may_set(of)
}

/// What the terms inside a condition set, as texts and in the order they are written:
/// the term itself, then what is in it.
pub(in crate::spl) open spec fn inside_setters(of: plain::Asked) -> Seq<Value>
    decreases of, count_inside(of) + 1,
{
    let own = if sets_window(of) {
        seq![Value::Str(term_text(of))]
    } else {
        Seq::empty()
    };
    own + inside_first(of, count_inside(of))
}

/// The same of the first `n` terms that stand directly in a condition.
pub(in crate::spl) open spec fn inside_first(of: plain::Asked, n: int) -> Seq<Value>
    decreases of, n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        inside_first(of, n - 1) + match of.asks {
            plain::Asks::All(parts) => if n <= parts@.len() {
                inside_setters(parts@[n - 1])
            } else {
                Seq::empty()
            },
            plain::Asks::Any(parts) => if n <= parts@.len() {
                inside_setters(parts@[n - 1])
            } else {
                Seq::empty()
            },
            plain::Asks::Not(part) => if n == 1 {
                inside_setters(*part)
            } else {
                Seq::empty()
            },
            _ => Seq::empty(),
        }
    }
}

/// What sets a replaced window, as the box of each end of it is asked, before the
/// start of the run: first the terms written outside the condition, then the texts of
/// those inside it (#5244; measured).
pub(in crate::spl) open spec fn window_setters(of: plain::Search) -> Seq<Value> {
    written_setters(of.times@, of.times@.len() as int) + match of.terms {
        Some(terms) => inside_setters(terms),
        None => Seq::empty(),
    }
}

/// Where the window that the search sets starts, where it sets a start: `Missing` for the
/// start of time. `last` is for `tstats`. A written window replaces the run's, "A time range
/// that you specify in the Search bar ... overrides the time range that is selected in the
/// Time Range Picker" (Search Manual, "Specify time modifiers in your search"). `earliest=0`
/// is the start of time in `search` (under a run of three hours it finds older events too);
/// in `tstats` it is no start, as if it were not written (#5244, measured).
pub(in crate::spl) open spec fn window_from(on: On, of: plain::Search, last: bool) -> Option<
    Value,
> {
    if window_replaced(of) || tstats_unmeasured(of, last) {
        Some(answer(on.env, "earliest"@, window_setters(of).push(Value::Time(on.now))))
    } else {
        match counting(of.times@, "earliest"@, last, of.times@.len() as int) {
            Some(value) => if !all_time(value) {
                Some(end_of(on, "earliest"@, value))
            } else if last {
                None
            } else {
                Some(Value::Missing)
            },
            None => None,
        }
    }
}

/// Where it ends, where the search sets an end: `Missing` for none. With only `earliest`,
/// `search` ends at the start of the run, with its fraction of a second (#5244, measured;
/// "If you specify only the earliest time modifier, latest is set to the current time now by
/// default", Search Manual), and `tstats` has no end: it finds events of the future (#5244,
/// measured). `earliest=0` alone sets no end: "time is not used", and the run's end holds
/// (#5244, measured: it finds events of the future only where the run has them). In
/// `tstats` a `latest` of `0` is no end where no start counts (`tstats_all_time`).
pub(in crate::spl) open spec fn window_to(on: On, of: plain::Search, last: bool) -> Option<Value> {
    if window_replaced(of) || tstats_unmeasured(of, last) {
        Some(answer(on.env, "latest"@, window_setters(of).push(Value::Time(on.now))))
    } else {
        match counting(of.times@, "latest"@, last, of.times@.len() as int) {
            Some(value) => if tstats_all_time(of, last) {
                Some(Value::Missing)
            } else {
                Some(end_of(on, "latest"@, value))
            },
            None => match counting(of.times@, "earliest"@, last, of.times@.len() as int) {
                Some(value) => if all_time(value) {
                    None
                } else if last {
                    Some(Value::Missing)
                } else {
                    Some(Value::Time(on.now))
                },
                None => None,
            },
        }
    }
}

/// The two ends of the window that the events are read in, and whether each belongs to
/// it. Where the search sets neither, the run's own window and its edges: also beside
/// `_index_earliest` and `_index_latest` (#5244, measured). Where it sets an end, the run's
/// start no longer holds: `latest=-1h` alone is from the start of time, also under a run of
/// three hours, in `search` and in `tstats` (#5244, measured). Where it sets only a start
/// (`earliest=0`), the run's end. "From included, to excluded" (profile, "time"): a run of
/// Splunk is `[earliest_time, latest_time)` (#5244, measured), so the end is never in it.
/// A `Missing` end is no bound.
pub(in crate::spl) open spec fn time_ends(on: On, run: Run, of: plain::Search, last: bool) -> (
    Value,
    Value,
    Edges,
) {
    match (window_from(on, of, last), window_to(on, of, last)) {
        (None, None) => (time_or_missing(run.start), time_or_missing(run.end), run.edges),
        (Some(from), None) => (from, time_or_missing(run.end), Edges::RightOpen),
        (from, Some(to)) => (
            match from {
                Some(v) => v,
                None => Value::Missing,
            },
            to,
            Edges::RightOpen,
        ),
    }
}

/// The instant of a value that holds a time: a time, or a number of seconds.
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

/// Whether the event's time in a field is at the bound or after it, where the bound is a
/// time: a bound that is no time (what Splunk answers for a value it alone reads) is no
/// bound, as for the window of `_time` (`between_ends`).
pub open spec fn at_or_after(on: On, name: Text, bound: Value) -> bool {
    match one(bound) {
        Value::Time(b) => instant(field(on, name)) matches Some(t) && t >= b,
        _ => true,
    }
}

/// Whether it is before the bound, where the bound is a time.
pub open spec fn before(on: On, name: Text, bound: Value) -> bool {
    match one(bound) {
        Value::Time(b) => instant(field(on, name)) matches Some(t) && t < b,
        _ => true,
    }
}

/// `_index_earliest` and `_index_latest`, with any sign, select by `_indextime` (profile,
/// "time"), and every one of them holds (#5530). Each is asked by its word without the
/// sign.
pub(in crate::spl) open spec fn indexed_within(on: On, times: Seq<plain::When>) -> bool {
    &&& forall|i: int|
        0 <= i < times.len() && index_start((#[trigger] times[i]).word@) ==> at_or_after(
            on,
            "_indextime"@,
            end_of(on, "_index_earliest"@, times[i].value@),
        )
    &&& forall|i: int|
        0 <= i < times.len() && index_end((#[trigger] times[i]).word@) ==> before(
            on,
            "_indextime"@,
            end_of(on, "_index_latest"@, times[i].value@),
        )
}

/// Whether the start that the search sets is after its end: Splunk fails the search,
/// "Invalid time bounds in search: start=… > end=…", in `search` and in `tstats`
/// (`earliest=-1h latest=-2h`, `earliest=now latest=-1s`, `earliest=2147483647` alone,
/// `tstats` with `earliest=-4h latest=0`; review of #5752 and #5244, measured). Equal ends
/// are no fault: they find nothing. A box of the window says nothing of it.
pub(in crate::spl) open spec fn start_after_end(on: On, of: plain::Search, last: bool) -> bool {
    &&& !window_replaced(of)
    &&& !tstats_unmeasured(of, last)
    &&& window_from(on, of, last) matches Some(Value::Time(from))
    &&& window_to(on, of, last) matches Some(Value::Time(to))
    &&& from > to
}

/// Whether Splunk fails the search for its window, so that the run gives no rows: a value
/// of a word of the window, written outside the condition, that Splunk refuses
/// (`refused`), or a start after the end (`start_after_end`).
pub(in crate::spl) open spec fn window_fails(on: On, of: plain::Search, last: bool) -> bool {
    ||| exists|i: int|
        0 <= i < of.times@.len() && (known_word((#[trigger] of.times@[i]).word@) || by_index(
            of.times@[i].word@,
        )) && refused(on, of.times@[i].value@)
    ||| start_after_end(on, of, last)
}

/// Whether an event time is inside two ends, as a source reads them: an end that is no time
/// is no bound, and an event with no time is in none that is.
pub(in crate::spl) open spec fn between_ends(
    at: Option<int>,
    from: Value,
    to: Value,
    edges: Edges,
) -> bool {
    &&& match one(from) {
        Value::Time(t) => at matches Some(a) && (t < a || t == a && first_in(edges)),
        _ => true,
    }
    &&& match one(to) {
        Value::Time(t) => at matches Some(a) && (a < t || a == t && last_in(edges)),
        _ => true,
    }
}

/// Whether the event is in the window of a search: "A run selects by `_time`, from
/// included to excluded" (profile, "time"), and by `_indextime` where `_index_earliest`
/// or `_index_latest` say so. None is where Splunk fails the search (`window_fails`).
pub(in crate::spl) open spec fn in_window(on: On, run: Run, of: plain::Search, last: bool) -> bool {
    &&& !window_fails(on, of, last)
    &&& ({
        let (from, to, edges) = time_ends(on, run, of, last);
        between_ends(instant(field(on, "_time"@)), from, to, edges)
    })
    &&& indexed_within(on, of.times@)
}

/// What the whole command `search` asks of an event, where it reads the index: its
/// window and its terms. Where `window_fails` holds, Splunk fails the search: "When any
/// part fails the run, the run gives no rows", so a pipeline that reads it gives none
/// either, not even the row of a `stats` over nothing.
pub(in crate::spl) open spec fn search_holds(on: On, run: Run, of: plain::Search) -> bool {
    in_window(on, run, of, false) && (of.terms matches Some(terms) ==> holds(on, terms))
}

/// The same of a `search` further down, which sets no window: "a later
/// `| search earliest=x` tests a field" (#5244).
pub(in crate::spl) open spec fn later_search_holds(on: On, of: plain::Search) -> bool {
    &&& forall|i: int|
        0 <= i < of.times@.len() ==> compared(
            on,
            (#[trigger] of.times@[i]).word@,
            plain::Sign::Eq,
            of.times@[i].value@,
        ) is True
    &&& of.terms matches Some(terms) ==> later_holds(on, terms)
}

} // verus!
