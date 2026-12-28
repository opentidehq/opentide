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
use crate::told::{says_so, there};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{is_finite, number, real_times};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::in_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    civil, contains, day_number, digits_value, fold, has_word, leading, month_days, read_fraction,
    read_number, words,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::{Truth, not};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Order, Record, Text, Value, key, keys, listed, one, texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, WordPart};
#[cfg(verus_keep_ghost)]
use opentide_semantics::zone::shown_at;
use vstd::prelude::*;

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
/// `" 5"` and `"5 "` as it finds `+5`, `5.` and `5e0`, and `0x5` is a text (#5244).
pub open spec fn number_of(x: Value) -> Option<Value> {
    match x {
        Value::Str(s) => read_number(trimmed(s)),
        _ => number(x),
    }
}

/// The number that a value of the search writes. "A written number past a double is a
/// text": `v=10e399` finds `10e399` alone (#5244).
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
        // not measured: a field's value past a double beside a number.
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

/// Whether a value without quotes ends in a backslash that no backslash is before:
/// `v=x\` finds neither `x` nor `x\`, while `v=x\\` finds `x\` (#5244).
pub open spec fn loose_backslash(value: Text) -> bool {
    // not measured: three backslashes at the end.
    &&& !quoted(value)
    &&& value.len() > 0 && value.last() == '\\'
    &&& !(value.len() > 1 && value[value.len() - 2] == '\\')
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
        // not measured: a loose backslash in a list.
        plain::Given::Written(w) => equals(on, name, spoken(w@), quoted(w@)),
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

/// A text without the quotes around the whole of it, `"` or `'`.
pub open spec fn unquoted(s: Text) -> Text {
    if s.len() >= 2 && (s[0] == '"' || s[0] == '\'') && s.last() == s[0] {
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

/// A word or a phrase, in any case.
pub open spec fn word(on: On, written: Text) -> bool {
    // not measured: `\*`.
    worded(on, unescaped(unquoted(written)), Case::Ascii)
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

/// Whether what `TERM` or `CASE` holds still has a quote or a backtick.
pub open spec fn has_quote(t: Text) -> bool {
    t.contains('"') || t.contains('\'') || t.contains('`')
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
        worded(on, word_given(name, c.1)->0, Case::Ascii)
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
    truth_of(on, of, true) is True
}

/// The same of a `search` further down, which differs for `TERM` alone.
pub(in crate::spl) open spec fn later_holds(on: On, of: plain::Asked) -> bool {
    truth_of(on, of, false) is True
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
