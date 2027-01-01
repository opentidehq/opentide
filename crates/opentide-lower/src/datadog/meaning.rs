//! What a query of Datadog's log search means, clause by clause, apart from its
//! lowering: the answers of the profile (`data/catalogs/datadog/mir/profile.toml`)
//! as definitions.
//!
//! An event is found or it is not. Where Datadog's pages do not say what a form
//! finds, the profile lists what it may be, and `picks` is the one it is.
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
use opentide_datadog::Profile as Surface;
#[cfg(verus_keep_ghost)]
use opentide_datadog::reading::{Asks, Bound, Field, Kind, Part, Says, Sign, Value as Written};
#[cfg(verus_keep_ghost)]
use opentide_semantics::address::read_network;
#[cfg(verus_keep_ghost)]
use opentide_semantics::breaks::uax29;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{captured, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::visible;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{as_number, in_network};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks as Matches, Piece, cut, fold, glob, has_word, joined, read_number, regex_matches,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Order, Record, Text, Value, column, key, keys, leaves, listed, one, own, rank,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, WordPart};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::scan::Letter;
#[cfg(verus_keep_ghost)]
use super::words::Searched;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::told::{says_so, there};

verus! {

// ---- What is asked
/// What a query is asked of.
pub ghost struct Asked {
    /// What Datadog does where its pages do not say.
    pub env: Env,
    /// The tokenizers a module declares by itself; the language uses none of them.
    pub own: Map<Text, Text>,
    /// The text of the query.
    pub query: Text,
    /// Where it runs: a detection rule, or a log search.
    pub surface: Surface,
    /// The event's columns.
    pub row: Record,
}

/// What a query's text has at a place.
pub uninterp spec fn source_at(query: Text, at: ByteSpan) -> Text;

/// The name of what the profile leaves open.
pub open spec fn open_name(name: Text) -> Text {
    "datadog:"@ + name
}

/// Of what each field may answer in its own way.
pub open spec fn field_name(name: Text, field: Text) -> Text {
    open_name(name) + seq![':'] + field
}

/// Which of so many answers is the one.
pub open spec fn picks(q: Asked, id: Text, of: int) -> int {
    let nth = (q.env.opened)(id).nth;
    if nth < of {
        nth as int
    } else {
        0
    }
}

/// Whether it is the second of two.
pub open spec fn other(q: Asked, name: Text) -> bool {
    picks(q, open_name(name), 2) == 1
}

/// "A box": a form that no page gives a meaning. Whether it finds an event is
/// for Datadog to say, from the form and the event.
pub open spec fn unsaid(q: Asked, name: Text, at: ByteSpan) -> bool {
    says_so(q.env, name, seq![Value::Map(visible(q.row)), Value::Str(source_at(q.query, at))])
}

/// The same of a part of a field's values, whose text does not name the field:
/// `x~` in `@a:(x~ OR y)` asks something else than in `@b:(x~ OR y)`.
pub open spec fn unsaid_in(q: Asked, field: Option<Text>, name: Text, at: ByteSpan) -> bool {
    says_so(
        q.env,
        name,
        seq![
            Value::Map(visible(q.row)),
            Value::Str(source_at(q.query, at)),
            Value::Str(field_named(field)),
        ],
    )
}

/// The field as a box is told it. No column's name begins with a single `$`.
pub open spec fn field_named(field: Option<Text>) -> Text {
    match field {
        Some(name) => name,
        None => "$*"@,
    }
}

// ---- The text of a term
/// The characters of a term: "`\\` escapes" the one behind it, and nothing
/// between quotes is a wildcard or an operator. A `\\` with nothing behind it is
/// itself.
pub open spec fn letters_of(s: Text, quoted: bool, escaped: bool) -> Seq<Letter>
    decreases s.len(),
{
    if s.len() == 0 {
        if escaped {
            seq![Letter::Escaped('\\')]
        } else {
            Seq::empty()
        }
    } else if escaped {
        seq![Letter::Escaped(s[0])] + letters_of(s.skip(1), quoted, false)
    } else if s[0] == '\\' {
        letters_of(s.skip(1), quoted, true)
    } else if s[0] == '"' {
        seq![Letter::Quote] + letters_of(s.skip(1), !quoted, false)
    } else if quoted {
        seq![Letter::Quoted(s[0])] + letters_of(s.skip(1), quoted, false)
    } else {
        seq![Letter::Plain(s[0])] + letters_of(s.skip(1), quoted, false)
    }
}

/// What the query writes there.
pub open spec fn read(s: Text) -> Seq<Letter> {
    letters_of(s, false, false)
}

/// The character it stands for; none for a quote.
pub open spec fn shown(of: Letter) -> Text {
    match of {
        Letter::Quote => Seq::empty(),
        Letter::Escaped(c) | Letter::Quoted(c) | Letter::Plain(c) => seq![c],
    }
}

/// The text of a term: its escapes and its quotes taken away.
pub open spec fn text_of(of: Seq<Letter>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        text_of(of.drop_last()) + shown(of.last())
    }
}

/// Whether it writes a character as an operator or a wildcard is written.
pub open spec fn has(of: Seq<Letter>, c: char) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == Letter::Plain(c)
}

/// Whether it writes one twice, side by side.
pub open spec fn twice(of: Seq<Letter>, c: char) -> bool {
    exists|i: int|
        0 < i < of.len() && of[i - 1] == Letter::Plain(c) && #[trigger] of[i] == Letter::Plain(c)
}

/// Whether a term has `&&` together with something that no page combines with it:
/// `**` or `?`, or `*` where a side is more than one word; a `-` or a `+` behind it,
/// or an escaped space on either side; or a negation in front of it, which may be of
/// the first side or of both. `negated` says whether the term stands behind one.
pub open spec fn crossed(of: Seq<Letter>, negated: bool) -> bool {
    twice(of, '&') && (twice(of, '*') || has(of, '?') || negated || denied(of) || touched(of) || (
    has(of, '*') && !each_side_a_word(of)))
}

/// Whether each side of `&&` is one word, which may have a wildcard.
pub open spec fn each_side_a_word(of: Seq<Letter>) -> bool {
    let sides = sides(of, of.len());
    forall|k: int| 0 <= k < sides.len() ==> one_word(#[trigger] sides[k])
}

/// Whether a `&&` stands behind a `!`.
pub open spec fn denied(of: Seq<Letter>) -> bool {
    exists|i: int, j: int|
        0 <= i < j < of.len() && #[trigger] of[i] == Letter::Plain('!') && #[trigger] joins(of, j)
}

/// Whether a `&&` has a sign behind it, or an escaped space on either side.
pub open spec fn touched(of: Seq<Letter>) -> bool {
    exists|i: int| 0 <= i < of.len() && #[trigger] touched_at(of, i)
}

/// Whether it is this `&`.
pub open spec fn touched_at(of: Seq<Letter>, i: int) -> bool {
    joins(of, i) && ((i > 0 && of[i - 1] == Letter::Escaped(' ')) || (i + 1 < of.len() && (of[i + 1]
        == Letter::Escaped(' ') || of[i + 1] == Letter::Plain('-') || of[i + 1] == Letter::Plain(
        '+',
    ))))
}

/// Whether it has a wildcard.
pub open spec fn wild(of: Seq<Letter>) -> bool {
    has(of, '*') || has(of, '?')
}

/// Whether it is `*` alone, or several.
pub open spec fn starred(of: Seq<Letter>) -> bool {
    of.len() > 0 && forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] == Letter::Plain('*')
}

/// Whether it is a phrase and nothing else.
pub open spec fn alone(of: Seq<Letter>) -> bool {
    &&& of.len() >= 2
    &&& of[0] is Quote
    &&& of.last() is Quote
    &&& forall|i: int| 0 < i < of.len() - 1 ==> !((#[trigger] of[i]) is Quote)
}

/// "Quotes that touch the text before them", or behind them.
pub open spec fn glued(of: Seq<Letter>) -> bool {
    !alone(of) && exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]) is Quote
}

/// "They may group the text": the quotes are not characters of it.
pub open spec fn grouped(of: Seq<Letter>) -> Seq<Letter> {
    of.filter(|one: Letter| !(one is Quote))
}

/// "Or be characters of it": then what is between them is not quoted.
pub open spec fn as_character(of: Letter) -> Letter {
    match of {
        Letter::Quote => Letter::Escaped('"'),
        Letter::Quoted(c) => Letter::Plain(c),
        _ => of,
    }
}

/// The whole term so.
pub open spec fn as_characters(of: Seq<Letter>) -> Seq<Letter> {
    of.map_values(|one: Letter| as_character(one))
}

/// A term as one of the two.
pub open spec fn unglued(q: Asked, of: Seq<Letter>) -> Seq<Letter> {
    if glued(of) && other(q, "glued_quotes"@) {
        as_characters(of)
    } else {
        grouped(of)
    }
}

/// What is before a `!` in a term and what is behind it, where it has just one
/// and neither is empty.
pub open spec fn around_bang(of: Seq<Letter>, at: int) -> bool {
    &&& 0 < at < of.len() - 1
    &&& of[at] == Letter::Plain('!')
    &&& forall|i: int| 0 <= i < of.len() && #[trigger] of[i] == Letter::Plain('!') ==> i == at
}

/// Whether there is such a place.
pub open spec fn one_bang(of: Seq<Letter>) -> bool {
    exists|at: int| around_bang(of, at)
}

/// Where it is.
pub open spec fn bang(of: Seq<Letter>) -> int {
    choose|at: int| around_bang(of, at)
}

/// What a wildcard or a character of a term asks for. `*` is any run of
/// characters and `?` one.
pub open spec fn piece(of: Letter, case: Case) -> Seq<Piece> {
    match of {
        Letter::Quote => Seq::empty(),
        Letter::Plain('*') => seq![Piece::Run],
        Letter::Plain('?') => seq![Piece::One],
        Letter::Escaped(c) | Letter::Quoted(c) | Letter::Plain(c) => seq![
            Piece::Is(fold(case, seq![c])),
        ],
    }
}

/// A term with wildcards, as a pattern of a whole text.
pub open spec fn pattern(of: Seq<Letter>, case: Case) -> Seq<Piece>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        pattern(of.drop_last(), case) + piece(of.last(), case)
    }
}

/// Whether a character is written behind a `\` in a regular expression: each
/// ASCII mark, which may have a meaning of its own there, but for `_` and for
/// `<` and `>`, which have none and which a module reads no `\` before.
pub open spec fn marks(c: char) -> bool {
    ('!' <= c <= '/' || ':' <= c <= '@' || '[' <= c <= '`' || '{' <= c <= '~') && c != '_' && c
        != '<' && c != '>'
}

/// The same term as a regular expression, with one for `*` and one for `?`.
pub open spec fn expression(of: Seq<Letter>, any: Text, single: Text) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        expression(of.drop_last(), any, single) + match of.last() {
            Letter::Quote => Seq::empty(),
            Letter::Plain('*') => any,
            Letter::Plain('?') => single,
            Letter::Escaped(c) | Letter::Quoted(c) | Letter::Plain(c) => if marks(c) {
                seq!['\\', c]
            } else {
                seq![c]
            },
        }
    }
}

/// Whether a text has a match of an expression, or is one. `.` is any character.
pub open spec fn matches(expression: Text, case: Case, whole: bool, s: Text) -> bool {
    regex_matches(
        Dialect::Re2,
        expression,
        "s"@,
        case,
        if whole {
            Matches::Whole
        } else {
            Matches::Part
        },
        s,
    ) matches Some(found) && found.len() > 0
}

// ---- Fields
/// Whether a character is of upper case, and whether it is of either: Unicode's
/// `Uppercase` and `Lowercase`, which the standard library has.
pub uninterp spec fn is_upper(c: char) -> bool;

/// The same of lower case.
pub uninterp spec fn is_lower(c: char) -> bool;

/// A name in lower case, as the standard library writes it.
pub uninterp spec fn lower(name: Text) -> Text;

/// "The column of the name": a name that begins with `$` has one more, for a
/// module's own columns begin so. `None` for `*`, "every value of the event".
pub open spec fn field_of(of: Field) -> Option<Text> {
    match of.kind {
        Kind::All => None,
        _ => Some(doubled(text_of(read(of.text@)))),
    }
}

/// Whether a field's name has a wildcard, or nothing in it. "Which fields that
/// would be is in no page."
pub open spec fn odd_field(of: Field) -> bool {
    !(of.kind is All) && odd_name(read(of.text@))
}

/// The same of a name. A sigil alone, `@` or `#`, is a field without a name.
pub open spec fn odd_name(of: Seq<Letter>) -> bool {
    wild(of) || text_of(of).len() == 0 || text_of(of) == "@"@ || text_of(of) == "#"@
}

/// The reserved attributes.
pub open spec fn reserved(name: Text) -> bool {
    name == "host"@ || name == "message"@ || name == "service"@ || name == "source"@ || name
        == "status"@ || name == "trace_id"@
}

/// "A bare key is a reserved attribute or a tag."
pub open spec fn is_tag(name: Text) -> bool {
    !(name.len() > 0 && (name[0] == '@' || name[0] == '#')) && !reserved(name)
}

/// The key that is looked for: "nothing says whether a key with a capital in a
/// query finds" the tag in lower case.
pub open spec fn key_of(q: Asked, name: Text) -> Text {
    if is_tag(name) && (exists|i: int| 0 <= i < name.len() && is_upper(#[trigger] name[i]))
        && other(q, "tag_key_case"@) {
        lower(name)
    } else {
        name
    }
}

/// What an event has there.
pub open spec fn value_of(q: Asked, name: Text) -> Value {
    one(column(Value::Map(q.row), name))
}

/// "An attribute or a tag with several values matches where any of them does",
/// and it "is compared as text, so 200 matches `200`".
pub open spec fn some_text(v: Value, is: spec_fn(Text) -> bool) -> bool {
    exists|i: int|
        0 <= i < listed(one(v)).len() && (as_text(#[trigger] listed(one(v))[i]) matches Some(s)
            && is(s))
}

/// "Attribute values compare with their case": but that of a tag is open, and
/// that of a status whose value is not in lower case, as Datadog writes it.
pub open spec fn value_case(q: Asked, name: Text, values: Seq<Seq<Letter>>) -> Case {
    let any = |is: spec_fn(char) -> bool|
        exists|i: int, j: int|
            0 <= i < values.len() && 0 <= j < text_of(values[i]).len() && is(
                #[trigger] text_of(values[i])[j],
            );
    let ignored = if name == "status"@ && any(|c: char| is_upper(c)) {
        other(q, "status_case"@)
    } else {
        is_tag(name) && any(|c: char| is_upper(c) || is_lower(c)) && other(q, "tag_case"@)
    };
    if ignored {
        Case::Simple
    } else {
        Case::Exact
    }
}

/// Whether a column has one of some texts. `?` is "documented for one special
/// character or space. Nothing says whether it also matches a letter or a digit."
pub open spec fn attribute(q: Asked, name: Text, values: Seq<Seq<Letter>>) -> bool {
    let name = key_of(q, name);
    let case = value_case(q, name, values);
    let special = other(q, "question_mark"@);
    some_text(
        value_of(q, name),
        |s: Text|
            exists|i: int|
                0 <= i < values.len() && is_value(
                    #[trigger] values[i],
                    case,
                    exists|i: int| 0 <= i < values.len() && wild(#[trigger] values[i]),
                    special && exists|i: int|
                        0 <= i < values.len() && has(#[trigger] values[i], '?'),
                    s,
                ),
    )
}

/// Whether a text is a value of the query: beside a value with a wildcard, one
/// without is a pattern too, of itself.
pub open spec fn is_value(
    of: Seq<Letter>,
    case: Case,
    patterns: bool,
    special: bool,
    s: Text,
) -> bool {
    if special {
        matches(expression(of, ".*"@, r"(?-i:[^\p{L}\p{M}\p{N}])"@), case, true, s)
    } else if patterns {
        glob(fold(case, s), pattern(of, case))
    } else {
        fold(case, s) == fold(case, text_of(of))
    }
}

/// `field:*`: "the logs with the attribute".
pub open spec fn is_there(q: Asked, field: Option<Text>) -> bool {
    match field {
        None => true,
        Some(name) => there(value_of(q, key_of(q, name))),
    }
}

// ---- Words
/// The values it reads.
pub open spec fn searched(q: Asked, of: Searched) -> Value {
    match of {
        Searched::Text => Value::List(
            present(
                seq![
                    value_of(q, "message"@),
                    value_of(q, "@title"@),
                    value_of(q, "@error.message"@),
                    value_of(q, "@error.stack"@),
                ].map_values(|v: Value| listed(v)).flatten(),
            ),
        ),
        Searched::All => Value::List(
            leaves(Value::Map(q.row.filter(|c: (Text, Value)| !own(c.0)))),
        ),
        Searched::Message => value_of(q, "message"@),
    }
}

/// "Free text ignores case. Nothing says that it does so beyond the ASCII letters."
pub open spec fn text_case(q: Asked, text: Text) -> Case {
    if (exists|i: int|
        0 <= i < text.len() && (#[trigger] text[i]) as u32 > 127 && (is_upper(text[i]) || is_lower(
            text[i],
        ))) && !other(q, "free_text_case"@) {
        Case::Ascii
    } else {
        Case::Simple
    }
}

/// "Free text is split into words at Unicode word boundaries and matches whole
/// words." The words of the query stand in a row, or anywhere.
pub open spec fn has_words(q: Asked, of: Searched, text: Text, part: WordPart) -> bool {
    if uax29(text).len() == 0 {
        // "A term of punctuation alone has no word. Nothing says what it finds":
        // nothing, or whatever has a text.
        other(q, "no_words"@) && (of is All || there(value_of(q, "message"@)))
    } else {
        let case = text_case(q, text);
        some_text(
            searched(q, of),
            |s: Text| has_word(q.own, "uax29"@, part, fold(case, s), fold(case, text)),
        )
    }
}

/// A word, by "the Unicode word boundary rules": `my.friend` is one, `version.2`
/// two, and each character of `日本語` is one. No proof says that the pattern cuts
/// a text as [`uax29`] does: a test compares the two.
pub open spec fn word() -> Text {
    super::word::WORD@
}

/// The words of a text that a pattern is held to: each match of [`word`].
pub open spec fn words_in(s: Text) -> Seq<Text> {
    match regex_matches(Dialect::Pcre, word(), Seq::empty(), Case::Exact, Matches::Groups, s) {
        Some(found) => captured(found, CaptureGroup::Number(0)).map_values(|v: Value| v->Str_0),
        None => Seq::empty(),
    }
}

/// A term as a text to cut into words, with one of two characters for each
/// wildcard: two that have a single character between them get one each.
pub open spec fn stand_in(of: Seq<Letter>, first: char, second: char) -> Text {
    Seq::new(
        of.len(),
        |i: int|
            match of[i] {
                Letter::Quote => '"',
                Letter::Plain('*') | Letter::Plain('?') => if i % 4 < 2 {
                    first
                } else {
                    second
                },
                Letter::Escaped(c) | Letter::Quoted(c) | Letter::Plain(c) => c,
            },
    )
}

/// Whether one of some words has the character at a place.
pub open spec fn has_place(cut: Seq<(nat, nat)>, i: int) -> bool {
    exists|k: int| 0 <= k < cut.len() && (#[trigger] cut[k]).0 <= i < cut[k].1
}

/// Whether it has the one before it as well.
pub open spec fn goes_on(cut: Seq<(nat, nat)>, i: int) -> bool {
    exists|k: int| 0 <= k < cut.len() && (#[trigger] cut[k]).0 < i < cut[k].1
}

/// Whether a character of a term is inside a word, whatever a wildcard stands
/// for: "Datadog splits both the log message and your query into words", and
/// `my.friend` is one. `my.*` may be one, as `my.friend` is, or two, as `my.2` is:
/// no page says which, so a separator beside a wildcard is outside. Alone
/// between two it is as well, since one may be a letter and the other a digit.
pub open spec fn inside(of: Seq<Letter>, i: int) -> bool {
    &&& has_place(uax29(stand_in(of, 'a', 'a')), i)
    &&& has_place(uax29(stand_in(of, '1', '1')), i)
    &&& has_place(uax29(stand_in(of, 'a', '1')), i)
}

/// Whether it is in the word of the one before it. "`*` matches characters within
/// a single word", so it stays in the word that it touches: `日*語` is one word,
/// and `日本*` two. Of `?` no page says so.
pub open spec fn follows(of: Seq<Letter>, i: int) -> bool {
    (goes_on(uax29(stand_in(of, 'a', 'a')), i) && goes_on(uax29(stand_in(of, '1', '1')), i)
        && goes_on(uax29(stand_in(of, 'a', '1')), i)) || of[i - 1] == Letter::Plain('*') || of[i]
        == Letter::Plain('*')
}

/// The words of a term among its first characters.
pub open spec fn words_of(of: Seq<Letter>, n: nat) -> Seq<Seq<Letter>>
    decreases n,
{
    if n == 0 || n > of.len() {
        Seq::empty()
    } else {
        let before = words_of(of, (n - 1) as nat);
        if !inside(of, n - 1) {
            before
        } else if n > 1 && inside(of, n - 2) && follows(of, n - 1) && before.len() > 0 {
            before.drop_last().push(before.last().push(of[n - 1]))
        } else {
            before.push(seq![of[n - 1]])
        }
    }
}

/// Whether a term has signs and wildcards and no word, as `_*` does. "A term of
/// punctuation alone has no word. Nothing says what it finds."
pub open spec fn wordless(of: Seq<Letter>) -> bool {
    &&& uax29(stand_in(of, ' ', ' ')).len() == 0
    &&& exists|i: int|
        0 <= i < of.len() && (#[trigger] of[i]) != Letter::Plain('*') && of[i] != Letter::Plain('?')
}

/// Whether a term is one word, whole.
pub open spec fn one_word(of: Seq<Letter>) -> bool {
    &&& of.len() > 0
    &&& !wordless(of)
    &&& forall|i: int| 0 <= i < of.len() ==> #[trigger] inside(of, i)
    &&& forall|i: int| 0 < i < of.len() ==> #[trigger] follows(of, i)
}

/// A term cut at its spaces, which it escapes: the parts that are not empty.
pub open spec fn segments(of: Seq<Letter>, n: nat) -> Seq<Seq<Letter>>
    decreases n,
{
    if n == 0 || n > of.len() {
        Seq::empty()
    } else {
        let before = segments(of, (n - 1) as nat);
        if shown(of[n - 1]) == seq![' '] {
            before
        } else if n > 1 && shown(of[n - 2]) != seq![' '] && before.len() > 0 {
            before.drop_last().push(before.last().push(of[n - 1]))
        } else {
            before.push(seq![of[n - 1]])
        }
    }
}

/// The words of each part, one behind the other.
pub open spec fn all_words(of: Seq<Seq<Letter>>) -> Seq<Seq<Letter>>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        all_words(of.drop_last()) + words_of(of.last(), of.last().len())
    }
}

/// `*` alone, which at an end asks for nothing.
pub open spec fn anything() -> Seq<Letter> {
    seq![Letter::Plain('*')]
}

/// Some words without those `*` at the end.
pub open spec fn ended(of: Seq<Seq<Letter>>) -> Seq<Seq<Letter>>
    decreases of.len(),
{
    if of.len() > 0 && of.last() == anything() {
        ended(of.drop_last())
    } else {
        of
    }
}

/// And without those at the start.
pub open spec fn begun(of: Seq<Seq<Letter>>) -> Seq<Seq<Letter>>
    decreases of.len(),
{
    if of.len() > 0 && of[0] == anything() {
        begun(of.skip(1))
    } else {
        of
    }
}

/// Words in a row, each matching its pattern: an expression for the words of a
/// text with a space between them.
pub open spec fn row_of(of: Seq<Seq<Letter>>) -> Text {
    "(?:^| )"@ + joined(of.map_values(|one: Seq<Letter>| expression(one, "[^ ]*"@, "[^ ]"@)), " "@)
        + "(?: |$)"@
}

/// Whether one of the texts that are searched has words in a row that match
/// these patterns.
pub open spec fn in_a_row(q: Asked, of: Searched, parts: Seq<Seq<Letter>>, case: Case) -> bool {
    some_text(
        searched(q, of),
        |s: Text|
            if parts.len() == 1 {
                exists|i: int|
                    0 <= i < words_in(s).len() && glob(
                        fold(case, #[trigger] words_in(s)[i]),
                        pattern(parts[0], case),
                    )
            } else {
                words_in(s).len() > 0 && matches(
                    row_of(parts),
                    case,
                    false,
                    joined(words_in(s), " "@),
                )
            },
    )
}

/// Whether a text has a word that matches a pattern.
pub open spec fn a_word(s: Text, part: Seq<Letter>, case: Case) -> bool {
    exists|i: int|
        0 <= i < words_in(s).len() && glob(
            fold(case, #[trigger] words_in(s)[i]),
            pattern(part, case),
        )
}

/// Whether one of the texts that are searched has, for each of these patterns, a
/// word that matches it, wherever the words stand in it.
pub open spec fn in_any_order(q: Asked, of: Searched, parts: Seq<Seq<Letter>>, case: Case) -> bool {
    some_text(
        searched(q, of),
        |s: Text| forall|k: int| 0 <= k < parts.len() ==> a_word(s, #[trigger] parts[k], case),
    )
}

/// Whether there is for each of these patterns a word that matches it, each in
/// any of the texts that are searched.
pub open spec fn in_any_text(q: Asked, of: Searched, parts: Seq<Seq<Letter>>, case: Case) -> bool {
    forall|k: int| 0 <= k < parts.len() ==> in_a_row(q, of, seq![#[trigger] parts[k]], case)
}

/// Whether one of them has the pattern anywhere.
pub open spec fn anywhere(q: Asked, of: Searched, term: Seq<Letter>, case: Case) -> bool {
    some_text(
        searched(q, of),
        |s: Text| glob(fold(case, s), seq![Piece::Run] + pattern(term, case) + seq![Piece::Run]),
    )
}

/// Whether one of them has it from where a word may start to where one may end,
/// `?` being a special character or a space.
pub open spec fn between_words(
    q: Asked,
    of: Searched,
    term: Seq<Letter>,
    any: Text,
    case: Case,
) -> bool {
    some_text(
        searched(q, of),
        |s: Text|
            matches(
                r"(?:^|(?-i:[^\p{L}\p{M}\p{N}_]))"@ + expression(
                    term,
                    any,
                    r"(?-i:[^\p{L}\p{M}\p{N}])"@,
                ) + r"(?:(?-i:[^\p{L}\p{M}\p{N}_])|$)"@,
                case,
                false,
                s,
            ),
    )
}

/// A search of a term with wildcards. "A wildcard matches within one word", and
/// "`**` matches across words".
pub open spec fn has_pattern(q: Asked, of: Searched, term: Seq<Letter>) -> bool {
    let case = text_case(q, text_of(term));
    if twice(term, '*') {
        // "Nothing says whether what it matches starts and ends where words do."
        if other(q, "double_star"@) {
            between_words(q, of, term, ".*"@, case)
        } else {
            anywhere(q, of, term, case)
        }
    } else if has(term, '?') && other(q, "question_mark"@) {
        between_words(q, of, term, r"(?-i:[\p{L}\p{M}\p{N}_])*"@, case)
    } else {
        let parts = segments(term, term.len());
        if parts.len() == 0 {
            anywhere(q, of, term, case)
        } else if forall|i: int| 0 <= i < parts.len() ==> one_word(#[trigger] parts[i]) {
            in_a_row(q, of, parts, case)
        } else {
            // "It may be a pattern of one word, or be cut into words that follow each
            // other, as the page says of a query, or match across the message, or
            // ask for those words wherever they are in one attribute, or each in any
            // attribute that is searched."
            let cut = begun(ended(all_words(parts)));
            let nth = picks(q, open_name("wildcard_separators"@), 5);
            if nth == 0 || (nth != 2 && cut.len() == 0) {
                in_a_row(q, of, parts, case)
            } else if nth == 1 {
                in_a_row(q, of, cut, case)
            } else if nth == 2 {
                anywhere(q, of, term, case)
            } else if nth == 3 {
                in_any_order(q, of, cut, case)
            } else {
                in_any_text(q, of, cut, case)
            }
        }
    }
}

/// Whether a term is words that follow each other for certain: it has two parts
/// or more between its spaces, each of one word. "Escaped space: Matches
/// consecutive words." The other spaces that a term has stand in quotes that
/// group its text.
pub open spec fn in_row(of: Seq<Letter>) -> bool {
    let parts = segments(of, of.len());
    parts.len() >= 2 && forall|i: int|
        0 <= i < parts.len() ==> uax29(text_of(#[trigger] parts[i])).len() == 1
}

/// Whether the words of a term stand in a row for certain. `phrase` says whether
/// it is written as a phrase.
pub open spec fn settled(term: Seq<Letter>, phrase: bool) -> bool {
    phrase || in_row(term) || uax29(text_of(term)).len() < 2
}

/// Whether each word of a text is in one of the texts that are searched, each in
/// any of them.
pub open spec fn each_word(q: Asked, of: Searched, text: Text) -> bool {
    let own = cut(text, uax29(text));
    forall|i: int| 0 <= i < own.len() ==> has_words(q, of, #[trigger] own[i], WordPart::Phrase)
}

/// A search of a term without wildcards. `phrase` says whether it is written
/// as one. "The same rules apply to full-text searches that use `*:`."
pub open spec fn has_several(q: Asked, of: Searched, term: Seq<Letter>, phrase: bool) -> bool {
    let text = text_of(term);
    // "A term without quotes that holds a separator other than an escaped space
    // is several words. Nothing says what they ask for."
    let nth = picks(q, open_name("term_words"@), 3);
    if settled(term, phrase) || nth == 0 {
        has_words(q, of, text, WordPart::Phrase)
    } else if nth == 1 {
        has_words(q, of, text, WordPart::AllWords)
    } else {
        each_word(q, of, text)
    }
}

/// Whether a character of a term is one of a `&&`. More than two in a row are one
/// `&&`.
pub open spec fn joins(of: Seq<Letter>, i: int) -> bool {
    of[i] == Letter::Plain('&') && ((i > 0 && of[i - 1] == Letter::Plain('&')) || (i + 1 < of.len()
        && of[i + 1] == Letter::Plain('&')))
}

/// What `&&` stands between in a term: the parts that are not empty.
pub open spec fn sides(of: Seq<Letter>, n: nat) -> Seq<Seq<Letter>>
    decreases n,
{
    if n == 0 || n > of.len() {
        Seq::empty()
    } else {
        let before = sides(of, (n - 1) as nat);
        if joins(of, n - 1) {
            before
        } else if n > 1 && !joins(of, n - 2) && before.len() > 0 {
            before.drop_last().push(before.last().push(of[n - 1]))
        } else {
            before.push(seq![of[n - 1]])
        }
    }
}

/// Whether a side is all between quotes: "a sequence is a group of words
/// surrounded by double quotes".
pub open spec fn quoted(of: Seq<Letter>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]) is Quoted
}

/// Whether one value has what a side asks for.
pub open spec fn side_in(q: Asked, side: Seq<Letter>, v: Value) -> bool {
    let text = text_of(side);
    if uax29(text).len() == 0 {
        other(q, "no_words"@)
    } else {
        let case = text_case(q, text);
        let part = if settled(side, quoted(side)) || picks(q, open_name("term_words"@), 3) == 0 {
            WordPart::Phrase
        } else {
            WordPart::AllWords
        };
        some_text(v, |s: Text| has_word(q.own, "uax29"@, part, fold(case, s), fold(case, text)))
    }
}

/// Whether one of the values that are searched has every side.
pub open spec fn in_one_value(q: Asked, of: Searched, sides: Seq<Seq<Letter>>) -> bool {
    let all = listed(searched(q, of));
    !(searched(q, of) is Missing) && exists|i: int|
        0 <= i < all.len() && has_sides(q, sides, #[trigger] all[i])
}

/// Whether a value has each of them.
pub open spec fn has_sides(q: Asked, sides: Seq<Seq<Letter>>, v: Value) -> bool {
    forall|k: int| 0 <= k < sides.len() ==> side_in(q, #[trigger] sides[k], v)
}

/// What a wildcard reads: of free text, the message alone.
pub open spec fn for_wildcards(of: Searched) -> Searched {
    match of {
        Searched::Text => Searched::Message,
        _ => of,
    }
}

/// A term without an operator in it. `*` alone asks that the field is there.
pub open spec fn has_one(q: Asked, of: Searched, term: Seq<Letter>, phrase: bool) -> bool {
    if starred(term) {
        of is Message ==> is_there(q, Some("message"@))
    } else if wild(term) {
        has_pattern(q, for_wildcards(of), term)
    } else {
        has_several(q, of, term, phrase)
    }
}

/// `a&&b`: "both terms are in the selected events", each asked for by itself as
/// it would be alone. Or `&&` asks that one text has both, in any order.
/// `alpha&&beta` was measured to find `beta alpha`, which both explain.
pub open spec fn has_both(q: Asked, of: Searched, term: Seq<Letter>) -> bool {
    let sides = sides(term, term.len());
    if !other(q, "glued_and"@) {
        forall|k: int|
            0 <= k < sides.len() ==> has_one(q, of, #[trigger] sides[k], quoted(sides[k]))
    } else if wild(term) {
        // Each side is one word here: what is not is a box.
        in_any_order(q, for_wildcards(of), sides, text_case(q, text_of(term)))
    } else {
        in_one_value(q, of, sides)
    }
}

/// Whether a term has `&&` and something for it to stand beside.
pub open spec fn has_and(of: Seq<Letter>) -> bool {
    twice(of, '&') && sides(of, of.len()).len() > 0
}

/// A term without a field or a `!` in it: "a term is a word of the message", or
/// several. `phrase` says whether it is written as one.
pub open spec fn has_term(q: Asked, term: Seq<Letter>, phrase: bool) -> bool {
    if has_and(term) {
        has_both(q, Searched::Text, term)
    } else {
        has_one(q, Searched::Text, term, phrase)
    }
}

/// Free text: a term or a phrase that no field stands before. `negated`
/// says whether a negation does.
pub open spec fn free(q: Asked, source: Text, at: ByteSpan, negated: bool) -> bool {
    free_letters(q, read(source), at, negated)
}

/// The same of its letters.
pub open spec fn free_letters(q: Asked, term: Seq<Letter>, at: ByteSpan, negated: bool) -> bool {
    let phrase = alone(term);
    let term = unglued(q, term);
    if has(term, '~') || has(term, '^') {
        unsaid(q, "~"@, at)
    } else if crossed(term, negated) {
        unsaid(q, "&&"@, at)
    } else if !self::has(term, '!') {
        has_term(q, term, phrase)
    } else if one_bang(term) {
        // "`!` is one of the characters that need a `\`", and no page says what
        // one inside a term does: `a!b` is `a` and not `b`, finds nothing, or has
        // a separator like other punctuation.
        let nth = picks(q, open_name("bang_in_text"@), 3);
        if nth == 0 {
            has_term(q, term.take(bang(term)), false) && !self::has_term(
                q,
                term.skip(bang(term) + 1),
                false,
            )
        } else if nth == 1 {
            false
        } else {
            self::has_term(q, term, false)
        }
    } else {
        unsaid(q, "!"@, at)
    }
}

// ---- Values of a field
/// Whether what a clause reads is one of some texts, as the query writes them. `at` is
/// where it writes them, and what a box is asked of: the whole clause where one value or
/// one group is all that the field has, as in `*:prod`, and else the place of the
/// term or the group inside the outer group. Before a `!` it is the place of the
/// whole term, though the texts are only what stands before the `!`.
pub open spec fn matched(
    q: Asked,
    field: Option<Text>,
    written: Seq<Seq<Letter>>,
    at: ByteSpan,
) -> bool {
    let values = written.map_values(|one: Seq<Letter>| unglued(q, one));
    // Which are phrases, as written: without their quotes none is.
    let phrases = written.map_values(|one: Seq<Letter>| alone(one));
    match field {
        // `*:` searches "all log attributes, including the log message", and no
        // page says whether tags are among them. So what the message has is found.
        // Where tags are not read, what only another column has is for Datadog to
        // say: a module cannot tell the columns apart, so it is asked of the
        // attributes too. What no value of the event has is not found.
        None => some_search(q, Searched::All, values, phrases) && (other(q, "full_text_tags"@) ==> (
        some_search(q, Searched::Message, values, phrases) || unsaid_in(q, None, "*:"@, at))),
        // "Nothing says whether `message:` searches the words of the message, as
        // free text does, or compares its whole value, as an attribute does."
        Some(name) => if name == "message"@ && !other(q, "message_search"@) {
            some_search(q, Searched::Message, values, phrases)
        } else {
            attribute(q, name, values)
        },
    }
}

/// A search for one of some texts. `phrases` says of each whether it is written
/// as a phrase.
pub open spec fn some_search(
    q: Asked,
    of: Searched,
    values: Seq<Seq<Letter>>,
    phrases: Seq<bool>,
) -> bool {
    exists|i: int| 0 <= i < values.len() && found(q, of, #[trigger] values[i], phrases[i])
}

/// A search for one of them. Nothing says whether `&&` in it separates words, as
/// other marks do, or asks for both sides, as in free text.
pub open spec fn found(q: Asked, of: Searched, value: Seq<Letter>, phrase: bool) -> bool {
    if has_and(value) && other(q, "searched_and"@) {
        has_both(q, of, value)
    } else if wild(value) {
        has_pattern(q, of, value)
    } else {
        has_several(q, of, value, phrase)
    }
}

/// What a term or a phrase is as a value.
pub ghost enum Leaf {
    /// A text, with or without wildcards.
    Plain,
    /// `*`: "the field is there".
    Presence,
    /// A text, then `!` and more. What that does is open.
    Bang,
    /// A form that the APIs refuse, or that no page describes.
    Odd,
}

/// Which one a term is. A list of tags holds `key:value`. `negated` says whether a
/// negation stands before the term, inside the field's parentheses.
///
/// It looks at the letters as written, before the quotes are settled. So a gap is
/// known: in `*:a**"b&&c"`, where the quotes may be characters and the `&&` then
/// stands beside `**`, the term is no box, under `*:` as under `message:`.
pub open spec fn leaf(field: Option<Text>, term: Seq<Letter>, negated: bool) -> Leaf {
    if starred(term) {
        Leaf::Presence
    } else if has(term, '~') || has(term, '^') || (has(term, ':') && field != Some("tags"@)) || (
    term.len() > 0 && (term[0] == Letter::Plain('-') || term[0] == Letter::Plain('!'))) || (crossed(
        term,
        negated,
    ) && (field is None || field == Some("message"@))) {
        // The last is what searches words: `*:` and `message:`.
        Leaf::Odd
    } else if has(term, '!') {
        Leaf::Bang
    } else {
        Leaf::Plain
    }
}

/// Whether a field's values may be searched by words: those of `*:` and of
/// `message:`.
pub open spec fn may_read_words(field: Option<Text>) -> bool {
    match field {
        Some(name) => name == "message"@,
        None => true,
    }
}

/// A term or a phrase as a value of a field.
pub open spec fn has_value(
    q: Asked,
    field: Option<Text>,
    source: Text,
    at: ByteSpan,
    negated: bool,
) -> bool {
    let term = read(source);
    match leaf(field, term, negated) {
        Leaf::Presence => is_there(q, field),
        Leaf::Plain => matched(q, field, seq![term], at),
        Leaf::Odd => unsaid_in(q, field, "value"@, at),
        // `value!rest`: the value, and not the free text behind the `!`; or it
        // finds nothing, which the pages allow as well. Where words are searched
        // the `!` may also separate them, as other punctuation does: the whole
        // term is then the value.
        Leaf::Bang => if one_bang(term) {
            let value = term.take(bang(term));
            let apart = (if starred(value) {
                is_there(q, field)
            } else {
                matched(q, field, seq![value], at)
            }) && !free_letters(q, term.skip(bang(term) + 1), at, true);
            if may_read_words(field) {
                let nth = picks(q, open_name("bang_in_text"@), 3);
                if nth == 0 {
                    apart
                } else if nth == 1 {
                    false
                } else {
                    matched(q, field, seq![term], at)
                }
            } else {
                !other(q, "bang_in_value"@) && apart
            }
        } else {
            unsaid_in(q, field, "!"@, at)
        },
    }
}

/// The text of a value that is a term or a phrase.
pub open spec fn text_in(of: Written) -> Option<Text> {
    match of.asks {
        Asks::Term(source) | Asks::Phrase(source) => Some(source@),
        _ => None,
    }
}

/// Whether each of some values is a text.
pub open spec fn all_plain(field: Option<Text>, of: Seq<Written>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> (text_in(#[trigger] of[i]) matches Some(source) && leaf(
            field,
            read(source),
            false,
        ) is Plain)
}

// ---- Numbers
/// The units of a number: "ns, us, µs, ms, s, m, min, h, d, day, days, w", in
/// nanoseconds.
pub open spec fn units() -> Seq<(Text, int)> {
    seq![
        ("ns"@, 1),
        ("us"@, 1_000),
        ("µs"@, 1_000),
        ("ms"@, 1_000_000),
        ("s"@, 1_000_000_000),
        ("min"@, 60_000_000_000),
        ("m"@, 60_000_000_000),
        ("h"@, 3_600_000_000_000),
        ("days"@, 86_400_000_000_000),
        ("day"@, 86_400_000_000_000),
        ("d"@, 86_400_000_000_000),
        ("w"@, 604_800_000_000_000),
    ]
}

/// The units a measure of time may have, on Datadog's page of facets: from the
/// nanosecond to the week.
pub open spec fn measures() -> Seq<int> {
    seq![
        1,
        1_000,
        1_000_000,
        1_000_000_000,
        60_000_000_000,
        3_600_000_000_000,
        86_400_000_000_000,
        604_800_000_000_000,
    ]
}

/// Whether a character may be in a number.
pub open spec fn numeral(c: char) -> bool {
    '0' <= c <= '9' || c == '.' || c == 'E' || c == '-'
}

/// A text without the `-` it begins with.
pub open spec fn unsigned(text: Text) -> Text {
    if text.len() > 0 && text[0] == '-' {
        text.skip(1)
    } else {
        text
    }
}

/// Whether a text is written with the characters of a number, a digit first.
pub open spec fn has_digits(text: Text) -> bool {
    let digits = unsigned(text);
    digits.len() > 0 && '0' <= digits[0] <= '9' && forall|i: int|
        0 <= i < digits.len() ==> numeral(#[trigger] digits[i])
}

/// The number a text is: a digit first, or `-` and one, and then digits, a point
/// and an exponent, `E` in upper case. One that no double holds is none.
pub open spec fn number_of(text: Text) -> Option<Value> {
    if has_digits(text) {
        match read_number(text) {
            Some(Value::Real(bits)) => if is_finite(bits) {
                Some(Value::Real(bits))
            } else {
                None
            },
            of => of,
        }
    } else {
        None
    }
}

/// What a comparison or an end of a range compares with.
pub ghost enum Operand {
    /// A number.
    Number(Value),
    /// A number with a unit of time, and that unit in nanoseconds.
    Duration(Value, int),
    /// Anything else.
    Other,
}

/// The number before one of the units from the `i`th on.
pub open spec fn with_unit(text: Text, i: int) -> Option<(Value, int)>
    decreases units().len() - i,
{
    if 0 <= i < units().len() {
        let (name, unit) = units()[i];
        let before = text.len() - name.len();
        if before >= 0 && text.skip(before) == name && number_of(text.take(before)) is Some {
            Some((number_of(text.take(before))->0, unit))
        } else {
            with_unit(text, i + 1)
        }
    } else {
        None
    }
}

/// What a text is.
pub open spec fn operand(text: Text) -> Operand {
    match number_of(text) {
        Some(n) => Operand::Number(n),
        None => match with_unit(text, 0) {
            Some((n, unit)) => Operand::Duration(n, unit),
            None => Operand::Other,
        },
    }
}

/// Whether a character may stand at a place before a unit: it is of a number,
/// or a sign at its start.
pub open spec fn before_unit(c: char, at: int) -> bool {
    '0' <= c <= '9' || c == '.' || c == ',' || c == ' ' || (at == 0 && (c == '+' || c == '-'))
}

/// Whether a unit may begin with a character: a letter, `%` or either mu.
pub open spec fn begins_unit(c: char) -> bool {
    'a' <= c <= 'z' || 'A' <= c <= 'Z' || c == '%' || c == 'µ' || c == 'μ'
}

/// Whether a text begins as a number and goes on as a unit, and is neither a
/// number nor a time that is read here. "Measures support units in time or
/// size": no page says how a size is written, nor a unit's whole name.
pub open spec fn odd_unit(text: Text) -> bool {
    operand(text) is Other && exists|i: int|
        0 < i < text.len() && begins_unit(#[trigger] text[i]) && (forall|k: int|
            0 <= k < i ==> before_unit(#[trigger] text[k], k)) && exists|k: int|
            0 <= k < i && '0' <= #[trigger] text[k] <= '9'
}

/// Whether a comparison or an end of a range writes what no page gives a
/// meaning: a `!`, `~`, `^`, `*` or `?` by itself, or such a unit, between
/// quotes and escaped as well.
pub open spec fn odd_bound(text: Text) -> bool {
    let of = read(text);
    has(of, '!') || has(of, '~') || has(of, '^') || wild(of) || odd_unit(text_of(of))
}

/// The same of an end of a range, where `*` alone leaves the side open.
pub open spec fn odd_end(text: Text) -> bool {
    text != "*"@ && odd_bound(text)
}

/// A number of one unit in another, as a double.
pub uninterp spec fn quotient(n: Value, unit: int, measure: int) -> Value;

/// A number of one unit in another: a whole one where it is.
pub open spec fn in_measure(n: Value, unit: int, measure: int) -> Value {
    match n {
        Value::Int(n) if n * unit % measure == 0 && -0x8000_0000_0000_0000 <= n * unit / measure
            <= 0x7fff_ffff_ffff_ffff => Value::Int(n * unit / measure),
        _ => quotient(n, unit, measure),
    }
}

/// How the two sides of a comparison are read.
#[derive(Clone, Copy)]
pub ghost enum Reading {
    /// Both as numbers.
    Number,
    /// As they are: a text is no number.
    AsItIs,
    /// The bound as a text, which only a text compares with.
    Text,
    /// Both as their texts.
    AsText,
    /// Each bound by its own kind. A number compares with a number bound as a
    /// number, and every other value as a text with the bound's number written
    /// out: `>1.10` compares with `1.1`. A time is no number in a rule: a number
    /// does not compare with it, and all else does as a text. In a search it is
    /// one, in the unit of the measure. A text compares as a text.
    ByKind,
}

/// How a value stands to another: they compare where they are of one kind.
pub open spec fn stands(sign: Sign, a: Value, b: Value) -> bool {
    let (a, b) = (key(a), key(b));
    rank(a) == rank(b) && match sign {
        Sign::Gt => keys(a, b) is After,
        Sign::Ge => !(keys(a, b) is Before),
        Sign::Lt => keys(a, b) is Before,
        Sign::Le => !(keys(a, b) is After),
    }
}

/// The same of two numbers, or of what is read as one.
pub open spec fn stands_as_number(sign: Sign, a: Value, b: Value) -> bool {
    match (as_number(a), as_number(b)) {
        (Some(a), Some(b)) => stands(sign, a, b),
        _ => false,
    }
}

/// The same of the text a value has and a text: a value with no text stands in no
/// way to it.
pub open spec fn stands_as_text(sign: Sign, a: Value, b: Text) -> bool {
    match as_text(a) {
        Some(a) => stands(sign, Value::Str(a), Value::Str(b)),
        None => false,
    }
}

/// Whether one value is within one bound.
pub open spec fn within(q: Asked, name: Text, bound: (Sign, Text), how: Reading, v: Value) -> bool {
    let (sign, text) = bound;
    let v = one(v);
    there(v) && match operand(text) {
        Operand::Number(n) => match how {
            Reading::Number => stands_as_number(sign, v, n),
            Reading::AsItIs => stands(sign, v, n),
            Reading::Text => stands(sign, v, Value::Str(text)),
            Reading::AsText => stands_as_text(sign, v, text),
            Reading::ByKind => if v is Int || v is Real {
                stands(sign, v, n)
            } else {
                match as_text(n) {
                    Some(written) => stands_as_text(sign, v, written),
                    None => false,
                }
            },
        },
        // "A search reads the unit" in that of the field's measure, which "nothing
        // in a query says", or the field has none. On a facet of texts it
        // compares what is written. "A rule does not": there the bound is a text.
        // No number was found above one, nor within two. That none is found below
        // one follows from the range: as texts, 2 is within `1s` and `5s`.
        Operand::Duration(n, unit) => match q.surface {
            Surface::Rule => match how {
                Reading::Number | Reading::AsItIs => stands_as_number(sign, v, Value::Str(text)),
                Reading::Text => stands(sign, v, Value::Str(text)),
                Reading::AsText => stands_as_text(sign, v, text),
                Reading::ByKind => !(v is Int || v is Real) && stands_as_text(sign, v, text),
            },
            Surface::Search => if how is AsText {
                stands_as_text(sign, v, text)
            } else {
                let nth = picks(q, field_name("facet_unit"@, name), 9);
                nth < 8 && stands_as_number(sign, v, in_measure(n, unit, measures()[nth]))
            },
        },
        Operand::Other => match how {
            Reading::Number => stands_as_number(sign, v, Value::Str(text)),
            Reading::AsText | Reading::ByKind => stands_as_text(sign, v, text),
            _ => stands(sign, v, Value::Str(text)),
        },
    }
}

/// How many ways a facet may have a field. "To search on a numerical attribute,
/// first add it as a facet": in a log search a number may not compare as one. In a
/// rule it does, as the recorded probes show.
pub open spec fn facet_answers(q: Asked) -> int {
    if q.surface is Search {
        5
    } else {
        3
    }
}

/// How the bounds of a clause are read, or nothing where they find nothing.
pub open spec fn reading(q: Asked, name: Text, bounds: Seq<(Sign, Text)>) -> Option<Reading> {
    if exists|i: int| 0 <= i < bounds.len() && operand((#[trigger] bounds[i]).1) is Other {
        // "Nothing says how a bound that is no number compares."
        let nth = picks(q, field_name("range_of_text"@, name), 4);
        if nth == 1 {
            Some(Reading::Number)
        } else if nth == 2 {
            Some(Reading::AsText)
        } else if nth == 3 {
            // As the open source of Observability Pipelines has a range.
            Some(Reading::ByKind)
        } else {
            Some(Reading::Text)
        }
    } else {
        // "What becomes of a text is the facet's to say", and in a search what a
        // time unit is as well.
        let nth = picks(q, field_name("facet_type"@, name), facet_answers(q));
        if nth == 0 {
            Some(Reading::Number)
        } else if nth == 1 {
            Some(Reading::AsItIs)
        } else if nth == 2 {
            // As the open source of Observability Pipelines has a comparison.
            Some(Reading::ByKind)
        } else if nth == 3 {
            // That a facet of texts compares texts is assumed: no page says it.
            Some(Reading::AsText)
        } else {
            // Without a facet nothing is found.
            None
        }
    }
}

/// Whether a column has a value within all of some bounds: where it has several,
/// one of them is within both.
pub open spec fn bounded(q: Asked, name: Text, bounds: Seq<(Sign, Text)>) -> bool {
    let name = key_of(q, name);
    let v = value_of(q, name);
    match reading(q, name, bounds) {
        Some(how) => exists|i: int|
            0 <= i < listed(v).len() && all_within(q, name, bounds, how, #[trigger] listed(v)[i]),
        None => false,
    }
}

/// Whether one value is within each of them.
pub open spec fn all_within(
    q: Asked,
    name: Text,
    bounds: Seq<(Sign, Text)>,
    how: Reading,
    v: Value,
) -> bool {
    forall|i: int| 0 <= i < bounds.len() ==> within(q, name, #[trigger] bounds[i], how, v)
}

/// A bound: `*` is none.
pub open spec fn bound(sign: Sign, of: Bound) -> Seq<(Sign, Text)> {
    if of.text@ == "*"@ {
        Seq::empty()
    } else {
        seq![(sign, text_of(read(of.text@)))]
    }
}

// ---- Clauses
/// How deep connectives may be in each other and still be lowered. What is
/// deeper, a module cannot hold: it is a box.
pub open spec fn deep() -> nat {
    14
}

/// A value of a field, `depth` connectives deep.
pub open spec fn value_holds(q: Asked, field: Option<Text>, of: Written, depth: nat) -> bool
    decreases of,
{
    match of.asks {
        Asks::Or(parts) => if depth >= deep() {
            unsaid_in(q, field, "group"@, of.at)
        } else if all_plain(field, parts@) {
            matched(q, field, parts@.map_values(|one: Written| read(text_in(one)->0)), of.at)
        } else {
            exists|i: int|
                0 <= i < parts@.len() && value_holds(q, field, #[trigger] parts@[i], depth + 1)
        },
        Asks::And(parts) => if depth >= deep() {
            unsaid_in(q, field, "group"@, of.at)
        } else {
            forall|i: int|
                0 <= i < parts@.len() ==> value_holds(q, field, #[trigger] parts@[i], depth + 1)
        },
        Asks::Not(part) => if depth >= deep() {
            unsaid_in(q, field, "group"@, of.at)
        } else {
            match part.asks {
                Asks::Term(source) | Asks::Phrase(source) => !has_value(
                    q,
                    field,
                    source@,
                    part.at,
                    true,
                ),
                _ => !value_holds(q, field, *part, depth + 2),
            }
        },
        Asks::Comparison(sign, than) => match field {
            None => unsaid_in(q, field, "comparison"@, of.at),
            Some(name) => if odd_bound(than.text@) {
                unsaid_in(q, field, "comparison"@, of.at)
            } else {
                bounded(q, name, seq![(sign, text_of(read(than.text@)))])
            },
        },
        Asks::Range(low, from, high, to) => match field {
            None => unsaid_in(q, field, "range"@, of.at),
            Some(name) => {
                let bounds = bound(low, from) + bound(high, to);
                if odd_end(from.text@) || odd_end(to.text@) {
                    unsaid_in(q, field, "range"@, of.at)
                } else if bounds.len() == 0 {
                    is_there(q, field)
                } else {
                    bounded(q, name, bounds)
                }
            },
        },
        Asks::Term(source) | Asks::Phrase(source) => has_value(q, field, source@, of.at, false),
        Asks::Deep => unsaid_in(q, field, "group"@, of.at),
        Asks::Broken => unsaid_in(q, field, "field"@, of.at),
    }
}

/// `_exists_:field` and `_missing_:field`: whether the event has the field.
/// "Nothing says" that the second is a word of the syntax: it may be a tag.
pub open spec fn exists_holds(q: Asked, missing: bool, of: Written) -> bool {
    match text_in(of) {
        None => unsaid(q, "_exists_"@, of.at),
        Some(source) => {
            let term = grouped(read(source));
            if odd_name(term) || !(leaf(Some("_exists_"@), term, false) is Plain) {
                unsaid(q, "_exists_"@, of.at)
            } else if !missing {
                is_there(q, Some(doubled(text_of(term))))
            } else if other(q, "missing_word"@) {
                attribute(q, "_missing_"@, seq![term])
            } else {
                !is_there(q, Some(doubled(text_of(term))))
            }
        },
    }
}

/// `field:value`.
pub open spec fn clause_holds(q: Asked, field: Field, of: Written, depth: nat) -> bool {
    let name = field_of(field);
    // "Quotes around a field: the page of the syntax has none", so it may find
    // nothing.
    !(field.kind is Quoted && other(q, "quoted_field"@)) && if odd_field(field) {
        unsaid(q, "field"@, of.at)
    } else if name == Some("_exists_"@) {
        exists_holds(q, false, of)
    } else if name == Some("_missing_"@) {
        exists_holds(q, true, of)
    } else {
        value_holds(q, name, of, depth)
    }
}

/// Whether each of some texts writes a block or an address. What another text
/// finds is in no page.
pub open spec fn all_blocks(of: Seq<String>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> read_network(text_of(read((#[trigger] of[i])@))) is Some
}

/// `CIDR(field,block,…)`: whether an address of the field is in one of the blocks.
pub open spec fn cidr_holds(q: Asked, field: Field, blocks: Seq<String>, at: ByteSpan) -> bool {
    match field_of(field) {
        None => unsaid(q, "CIDR"@, at),
        Some(name) => if odd_field(field) || blocks.len() == 0 || !all_blocks(blocks) {
            unsaid(q, "CIDR"@, at)
        } else {
            let v = value_of(q, key_of(q, name));
            exists|i: int, j: int|
                0 <= i < listed(v).len() && 0 <= j < blocks.len() && in_network(
                    #[trigger] listed(v)[i],
                    Value::Str(text_of(read((#[trigger] blocks[j])@))),
                ) is True
        },
    }
}

/// A clause of a query, `depth` connectives deep. "A space is AND", and a clause
/// is true or false for every event: what an event lacks, it does not match, so
/// `-field:value` finds the events without the field.
pub open spec fn clause(q: Asked, of: Part, depth: nat) -> bool
    decreases of,
{
    match of.says {
        Says::Or(parts) => if depth >= deep() {
            unsaid(q, "group"@, of.at)
        } else {
            exists|i: int| 0 <= i < parts@.len() && clause(q, #[trigger] parts@[i], depth + 1)
        },
        Says::And(parts) => if depth >= deep() {
            unsaid(q, "group"@, of.at)
        } else {
            forall|i: int| 0 <= i < parts@.len() ==> clause(q, #[trigger] parts@[i], depth + 1)
        },
        Says::Not(part) => if depth >= deep() {
            unsaid(q, "group"@, of.at)
        } else {
            match part.says {
                Says::Term(source) | Says::Phrase(source) => !free(q, source@, part.at, true),
                _ => !clause(q, *part, depth + 2),
            }
        },
        // No page says what `+` does.
        Says::Plus => unsaid(q, "+"@, of.at),
        Says::All => true,
        Says::Cidr(field, blocks, _) => cidr_holds(q, field, blocks@, of.at),
        Says::Clause(field, value) => clause_holds(q, field, value, depth),
        Says::Term(source) | Says::Phrase(source) => free(q, source@, of.at, false),
        // Without a field there is nothing to compare.
        Says::Comparison => unsaid(q, "comparison"@, of.at),
        Says::Range => unsaid(q, "range"@, of.at),
        Says::Deep => unsaid(q, "group"@, of.at),
        Says::Broken => unsaid(q, "field"@, of.at),
    }
}

/// Whether an event is found by a query.
pub open spec fn holds(q: Asked, of: Part) -> bool {
    clause(q, of, 0)
}

} // verus!
