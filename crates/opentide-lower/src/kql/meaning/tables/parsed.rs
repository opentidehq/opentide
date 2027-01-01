//! `parse` and `parse-where`: Microsoft's page of `parse`, the profile
//! ("`capture` with one pattern over the whole text") and the measured cases.
//!
//! A pattern is its pieces in turn: a text stands as it is written, `*` and a column for
//! any text. As measured, a match may begin anywhere ("`parse s with '10.' x`" of `10x5
//! 10.7` gives `7`) and must end at the end ("`'k=' x ' end'`" of `k=1 end tail` gives
//! none), but for a pattern with no column behind its last `*`: "`x 'a' * 'b'`" of `1a2b3`
//! gives `1`, whatever follows the `b`.
//!
//! As measured too, what stands behind a `string` column decides what it may be. The texts
//! behind it, with no column or `*` between them, count as one text. Where that is made of
//! spaces (U+0020, one or more, no other white space), the column's text ends in a character
//! that is no space: "`x ' '`" of `a b ` gives `a b`, and has no match in `a  `. Where it
//! begins with a space and has another character, the column's text has a character that is
//! no space somewhere: "`x ' b=' z`" of `a  b=c` gives `x` the text `a `. Before any other
//! text, and before a `*`, there is no condition.
//!
//! A column of a `long`, `int`, `real`, `bool` or `guid` is scanned where it stands, unless
//! the parse is relaxed and no `*` is directly behind the column. A scanned column takes
//! white space, then a token, then white space. The token is the longest start of what is
//! left of the text that reads as the type and is in its range: `n=55x` gives 55, and an
//! `int` of eleven nines gives nine of them. A `guid` is 32 hexadecimal digits, or 8, 4, 4, 4
//! and 12 of them with a `-` between, bare or in braces. A `guid`
//! takes no white space in front of it, and none behind it when it is last. Where the texts
//! behind are one space, the white space behind has no U+0020.
//!
//! The token is exact. The value of the column is not: it is whatever a conversion of the
//! token may be, as this meaning says of `tolong` and its like everywhere. Where such a
//! conversion may stop, so may the row.
//!
//! A pattern that begins with a scanned column matches at the start of the text only:
//! `x:long ";" y` has no match in `a5;6`.
//!
//! With `kind=relaxed` such a column that is not scanned is cut out as a `string` is, with
//! the same two conditions before spaces. Its value is whatever a conversion of its text
//! without the white space around it may be (of a `guid`, of its text as it is).
//!
//! A column of another type reads its text as that type. Where it can't, there is no match,
//! or with `kind=relaxed` a null.
//!
//! Of several matches, it is the one that begins first, then whose columns and `*`s are
//! each as short as can be, the last column taking what is left. A scanned column has only
//! one token from where it starts. With no match every column is null (a `string` is ""),
//! and `parse-where` drops the row.
//!
//! With `kind=relaxed` the search looks no further: a match begins no later than any split of
//! the texts does, whether or not its scanned columns read. `n=a n=5 m=3` with
//! `"n=" x:long * " m=" y` has no match.
//!
//! # `kind=regex`
//!
//! Kusto writes one regular expression for the stage and takes its first match, and
//! `.show queryplan` prints it ([`regex_of`]). A `string` column is what its group takes, `""`
//! where that takes no part; another is the conversion of what its group takes, without the
//! white space around it. Where such a value is null the row has no match: Kusto looks for no
//! other. Asked of the emulator 1.0.9861 on 2027-01-01
//! (`kql-measured/2027-01-01-parse-regex-meaning.txt`): `"a=" x "|b=" y:int` of `a=foo` gives
//! `x` `""`, for `y` takes no part, and `a=9999999999` is no match of an `int`.
//!
//! # Known differences
//!
//! - `kind=regex` outside [`regex_covered`] is the box of `parse`.
//! - What Kusto refuses is given rows here: a pattern with no column, two columns or `*`s in
//!   a row, an empty text behind a column, and `parse-where` with `kind=relaxed`.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{Does, Expr, Parse, Piece, Stage};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::values::read_constant;
#[cfg(verus_keep_ghost)]
use super::super::values::{as_written, converted, has_room, written_text};
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, type_of, value};
#[cfg(verus_keep_ghost)]
use super::on_row;
#[cfg(verus_keep_ghost)]
use super::rows::{Rows, boxed_each, refused_table, row_by_row, set_column, set_value, then};
#[cfg(verus_keep_ghost)]
use crate::clock::ten_to;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::just;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{group_text, numbered_group};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    Asks, Match, digits_value, fold, is_number, leading, read_number, read_pattern, regex_matches,
    unsigned,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::unicode_space;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

verus! {

/// Whether a match may end before its text does: no column is behind the last `*`.
pub(in crate::kql) open spec fn may_stop(parts: Seq<Piece>) -> bool
    decreases parts.len(),
{
    parts.len() > 0 && match parts.last() {
        Piece::Skip => true,
        Piece::Text(_) => may_stop(parts.drop_last()),
        _ => false,
    }
}

/// Whether what a match covers is all of a text, or its start where the match may stop.
pub(in crate::kql) open spec fn covers_all(stops: bool, of: Text, text: Text) -> bool {
    if stops {
        of.len() <= text.len() && of == text.take(of.len() as int)
    } else {
        of == text
    }
}

/// The texts from the piece at `i` on, up to the first piece that is none, as one.
pub(in crate::kql) open spec fn texts_from(parts: Seq<Piece>, i: int) -> Text
    decreases parts.len() - i,
{
    if 0 <= i < parts.len() {
        match parts[i] {
            Piece::Text(t) => t@ + texts_from(parts, i + 1),
            _ => Seq::empty(),
        }
    } else {
        Seq::empty()
    }
}

/// Whether the piece at `i` is a `string` column.
pub(in crate::kql) open spec fn is_string_column(parts: Seq<Piece>, i: int) -> bool {
    0 <= i < parts.len() && (parts[i] matches Piece::Column(_, ty, _) && ty == Type::Str)
}

/// Whether a text is made of spaces (U+0020) alone, one or more.
pub(in crate::kql) open spec fn is_spaces(of: Text) -> bool {
    of.len() > 0 && forall|k: int| 0 <= k < of.len() ==> #[trigger] of[k] == ' '
}

/// Whether the text of the piece at `i` must end in a character that is no space: it is a
/// `string` column before a text of spaces.
pub(in crate::kql) open spec fn must_end_without_space(parts: Seq<Piece>, i: int) -> bool {
    is_string_column(parts, i) && is_spaces(texts_from(parts, i + 1))
}

/// Whether it must have such a character: it is a `string` column before a text that begins
/// with a space and has another character too.
pub(in crate::kql) open spec fn must_have_no_space(parts: Seq<Piece>, i: int) -> bool {
    let behind = texts_from(parts, i + 1);
    is_string_column(parts, i) && behind.len() > 0 && behind[0] == ' ' && !is_spaces(behind)
}

/// Whether a text has a character that is no space (U+0020).
pub(in crate::kql) open spec fn has_no_space_character(of: Text) -> bool {
    exists|k: int| 0 <= k < of.len() && #[trigger] of[k] != ' '
}

/// Whether a text ends in a character that is no space (U+0020).
pub(in crate::kql) open spec fn ends_in_no_space_character(of: Text) -> bool {
    of.len() > 0 && of.last() != ' '
}

/// Whether the text of the piece at `i` is one that what stands behind it allows.
pub(in crate::kql) open spec fn allowed_there(parts: Seq<Piece>, i: int, of: Text) -> bool {
    &&& must_end_without_space(parts, i) ==> ends_in_no_space_character(of)
    &&& must_have_no_space(parts, i) ==> has_no_space_character(of)
}

/// Whether a split of a text is one of a pattern: what comes before the
/// match, then the text each piece stands for, which together are the text,
/// or its start where the match may stop there. A `string` column before a text that
/// begins with a space stands only for what that text allows.
pub(in crate::kql) open spec fn is_split(
    text: Text,
    parts: Seq<Piece>,
    pre: Text,
    of: Seq<Text>,
) -> bool {
    &&& of.len() == parts.len()
    &&& covers_all(may_stop(parts), pre + of.flatten(), text)
    &&& forall|i: int|
        0 <= i < parts.len() ==> match #[trigger] parts[i] {
            Piece::Text(t) => of[i] == t@,
            _ => allowed_there(parts, i, of[i]),
        }
}

// ------------------------------------------------------------------ typed columns
/// Whether a column of this type is one that Kusto scans.
pub(in crate::kql) open spec fn scanned_type(ty: Type) -> bool {
    ty == Type::Int || ty == Type::Long || ty == Type::Real || ty == Type::Bool || ty == Type::Guid
}

pub(in crate::kql) open spec fn is_decimal_digit(c: char) -> bool {
    '0' <= c && c <= '9'
}

pub(in crate::kql) open spec fn is_hex_character(c: char) -> bool {
    is_decimal_digit(c) || ('a' <= c && c <= 'f') || ('A' <= c && c <= 'F')
}

/// Digits, one at least.
pub(in crate::kql) open spec fn digit_run(t: Text) -> bool {
    t.len() > 0 && forall|k: int| 0 <= k < t.len() ==> is_decimal_digit(#[trigger] t[k])
}

/// `0x` or `0X` and hexadecimal digits, one at least.
pub(in crate::kql) open spec fn hex_number(t: Text) -> bool {
    &&& t.len() >= 3
    &&& t[0] == '0'
    &&& t[1] == 'x' || t[1] == 'X'
    &&& forall|k: int| 2 <= k < t.len() ==> is_hex_character(#[trigger] t[k])
}

pub(in crate::kql) open spec fn without_sign(t: Text) -> Text {
    if t.len() > 0 && (t[0] == '+' || t[0] == '-') {
        t.skip(1)
    } else {
        t
    }
}

/// A `long` or an `int`: `[+-]?\d+`, or hexadecimal without a sign.
pub(in crate::kql) open spec fn whole_written(t: Text) -> bool {
    digit_run(without_sign(t)) || hex_number(t)
}

/// `(\d*\.)?\d+`.
pub(in crate::kql) open spec fn mantissa_written(t: Text) -> bool {
    digit_run(t) || exists|dot: int|
        0 <= dot < t.len() && #[trigger] t[dot] == '.' && (forall|k: int|
            0 <= k < dot ==> is_decimal_digit(#[trigger] t[k])) && digit_run(t.skip(dot + 1))
}

/// `e[-+\d]\d+`.
pub(in crate::kql) open spec fn exponent_written(t: Text) -> bool {
    &&& t.len() >= 3
    &&& t[0] == 'e' || t[0] == 'E'
    &&& t[1] == '+' || t[1] == '-' || is_decimal_digit(t[1])
    &&& digit_run(t.skip(2))
}

/// A `real`: digits with a point and an exponent, `inf` or `nan`, or hexadecimal.
pub(in crate::kql) open spec fn real_written(t: Text) -> bool {
    let u = without_sign(t);
    ||| hex_number(t)
    ||| fold(Case::Ascii, u) == "inf"@
    ||| fold(Case::Ascii, u) == "nan"@
    ||| mantissa_written(u)
    ||| exists|at: int|
        0 <= at <= u.len() && mantissa_written(#[trigger] u.take(at)) && exponent_written(
            u.skip(at),
        )
}

/// 32 hexadecimal digits, or 8, 4, 4, 4 and 12 of them with a `-` between.
pub(in crate::kql) open spec fn guid_bare(t: Text) -> bool {
    ||| t.len() == 32 && forall|k: int| 0 <= k < 32 ==> is_hex_character(#[trigger] t[k])
    ||| t.len() == 36 && forall|k: int|
        0 <= k < 36 ==> if k == 8 || k == 13 || k == 18 || k == 23 {
            #[trigger] t[k] == '-'
        } else {
            is_hex_character(t[k])
        }
}

/// A `guid`: bare, or in braces.
pub(in crate::kql) open spec fn guid_written(t: Text) -> bool {
    guid_bare(t) || (t.len() >= 2 && t[0] == '{' && t.last() == '}' && guid_bare(
        t.subrange(1, t.len() - 1),
    ))
}

/// Whether a text is written as Kusto's scanner reads a type.
pub(in crate::kql) open spec fn written_as(ty: Type, t: Text) -> bool {
    match ty {
        Type::Int | Type::Long => whole_written(t),
        Type::Real => real_written(t),
        Type::Bool => fold(Case::Ascii, t) == "true"@ || fold(Case::Ascii, t) == "false"@
            || whole_written(t),
        Type::Guid => guid_written(t),
        _ => false,
    }
}

/// Whether a token reads as a type: it is written so, and has a value in the type's range.
/// Digits where a `long` is read must be a number that 64 bits hold.
pub(in crate::kql) open spec fn scans(ty: Type, tok: Text) -> bool {
    &&& written_as(ty, tok)
    &&& if (ty == Type::Int || ty == Type::Long || ty == Type::Bool) && digit_run(
        without_sign(tok),
    ) {
        read_number(tok) matches Some(v) && v is Int && has_room(ty, v)
    } else {
        written_text(ty, tok) matches Some(v) && !(v is Missing) && has_room(ty, v)
    }
}

/// Whether a text is white space alone.
pub(in crate::kql) open spec fn white_alone(t: Text) -> bool {
    forall|k: int| 0 <= k < t.len() ==> unicode_space(#[trigger] t[k])
}

/// A text without the white space at its start.
pub(in crate::kql) open spec fn trimmed_front(t: Text) -> Text
    decreases t.len(),
{
    if t.len() > 0 && unicode_space(t[0]) {
        trimmed_front(t.skip(1))
    } else {
        t
    }
}

/// A text without the white space at its end.
pub(in crate::kql) open spec fn trimmed_back(t: Text) -> Text
    decreases t.len(),
{
    if t.len() > 0 && unicode_space(t.last()) {
        trimmed_back(t.drop_last())
    } else {
        t
    }
}

/// Whether the piece at `i` is a column that is scanned where it stands.
pub(in crate::kql) open spec fn is_scanned(parts: Seq<Piece>, i: int, relaxed: bool) -> bool {
    &&& 0 <= i < parts.len()
    &&& parts[i] matches Piece::Column(_, ty, _) && scanned_type(ty)
    &&& relaxed ==> i + 1 < parts.len() && parts[i + 1] is Skip
}

/// Whether it is a column of such a type that is cut out by the texts.
pub(in crate::kql) open spec fn is_cut(parts: Seq<Piece>, i: int, relaxed: bool) -> bool {
    &&& 0 <= i < parts.len()
    &&& parts[i] matches Piece::Column(_, ty, _) && scanned_type(ty)
    &&& !is_scanned(parts, i, relaxed)
}

/// Whether `of` is white space, the token from `a` to `b`, and white space, as the scanned
/// column at `i` takes it where `rest` is the text from where it starts.
pub(in crate::kql) open spec fn token_at(
    parts: Seq<Piece>,
    i: int,
    rest: Text,
    of: Text,
    a: int,
    b: int,
) -> bool {
    parts[i] matches Piece::Column(_, ty, _) && {
        &&& 0 <= a <= b <= of.len() <= rest.len()
        &&& of == rest.take(of.len() as int)
        &&& white_alone(of.take(a))
        &&& white_alone(of.skip(b))
        &&& scans(ty, of.subrange(a, b))
        &&& forall|n: int| b < n <= rest.len() ==> !scans(ty, #[trigger] rest.subrange(a, n))
        &&& ty == Type::Guid ==> a == 0 && (i + 1 == parts.len() ==> b == of.len())
        &&& texts_from(parts, i + 1) == seq![' '] ==> forall|k: int|
            b <= k < of.len() ==> #[trigger] of[k] != ' '
    }
}

/// Whether the scanned column at `i` may take `of` where `rest` is what is left.
pub(in crate::kql) open spec fn scanned_there(
    parts: Seq<Piece>,
    i: int,
    rest: Text,
    of: Text,
) -> bool {
    exists|a: int, b: int| #[trigger] token_at(parts, i, rest, of, a, b)
}

/// The two conditions before spaces, of a column that is cut out.
pub(in crate::kql) open spec fn cut_there(parts: Seq<Piece>, i: int, of: Text) -> bool {
    let behind = texts_from(parts, i + 1);
    &&& is_spaces(behind) ==> ends_in_no_space_character(of)
    &&& behind.len() > 0 && behind[0] == ' ' && !is_spaces(behind) ==> has_no_space_character(of)
}

/// Where in a text the piece at `i` of a split starts.
pub(in crate::kql) open spec fn starts_at(pre: Text, of: Seq<Text>, i: int) -> int {
    (pre.len() + of.take(i).flatten().len()) as int
}

/// Whether each column of a scanned type that is cut out has what the texts allow it.
pub(in crate::kql) open spec fn cut_fit(parts: Seq<Piece>, relaxed: bool, of: Seq<Text>) -> bool {
    forall|i: int|
        #![trigger is_cut(parts, i, relaxed)]
        is_cut(parts, i, relaxed) ==> cut_there(parts, i, of[i])
}

/// Whether the columns of the scanned types take what such a column may.
pub(in crate::kql) open spec fn typed_fit(
    text: Text,
    parts: Seq<Piece>,
    relaxed: bool,
    pre: Text,
    of: Seq<Text>,
) -> bool {
    &&& forall|i: int|
        #![trigger is_scanned(parts, i, relaxed)]
        is_scanned(parts, i, relaxed) ==> scanned_there(
            parts,
            i,
            text.skip(starts_at(pre, of, i)),
            of[i],
        )
    &&& cut_fit(
        parts,
        relaxed,
        of,
    )
    // A typed column that is first stands at the start of the text.
    &&& is_scanned(parts, 0, relaxed) ==> pre.len() == 0
}

/// Whether no split of the texts begins earlier, whether or not its scanned columns read.
pub(in crate::kql) open spec fn begins_first(
    text: Text,
    parts: Seq<Piece>,
    relaxed: bool,
    pre: Text,
) -> bool {
    forall|p: Text, o: Seq<Text>|
        #![trigger is_split(text, parts, p, o)]
        is_split(text, parts, p, o) && cut_fit(parts, relaxed, o) ==> pre.len() <= p.len()
}

/// Whether a split reads its columns as their types, where it must. What a scanned column
/// must read is said by [`typed_fit`].
pub(in crate::kql) open spec fn reads(parts: Seq<Piece>, of: Seq<Text>, relaxed: bool) -> bool {
    relaxed || forall|i: int|
        0 <= i < parts.len() ==> match #[trigger] parts[i] {
            Piece::Column(_, ty, _) => ty == Type::Str || scanned_type(ty) || (written_text(
                ty,
                of[i],
            ) matches Some(v) && !(v is Missing)),
            _ => true,
        }
}

/// Whether one split comes before another: it begins first, or the first
/// piece that differs is shorter.
pub(in crate::kql) open spec fn before(
    a_pre: Text,
    a: Seq<Text>,
    b_pre: Text,
    b: Seq<Text>,
) -> bool {
    a_pre.len() < b_pre.len() || (a_pre.len() == b_pre.len() && exists|i: int|
        0 <= i < a.len() && i < b.len() && (#[trigger] a[i]).len() < b[i].len() && forall|k: int|
            0 <= k < i ==> (#[trigger] a[k]).len() == b[k].len())
}

/// Whether a split is the match: one of the pattern that reads, and no other
/// comes before it.
pub(in crate::kql) open spec fn is_match(
    text: Text,
    parts: Seq<Piece>,
    relaxed: bool,
    pre: Text,
    of: Seq<Text>,
) -> bool {
    &&& is_split(text, parts, pre, of)
    &&& typed_fit(text, parts, relaxed, pre, of)
    &&& reads(parts, of, relaxed)
    &&& relaxed ==> begins_first(text, parts, relaxed, pre)
    &&& forall|p: Text, o: Seq<Text>|
        #![trigger is_split(text, parts, p, o)]
        is_split(text, parts, p, o) && typed_fit(text, parts, relaxed, p, o) && reads(
            parts,
            o,
            relaxed,
        ) ==> !before(p, o, pre, of)
}

/// Whether a text has a match.
pub(in crate::kql) open spec fn has_match(text: Text, parts: Seq<Piece>, relaxed: bool) -> bool {
    exists|p: Text, o: Seq<Text>| #[trigger] is_match(text, parts, relaxed, p, o)
}

/// The text that the value of a scanned or cut column is converted from: its token, which
/// is the text without the white space around it; a `guid` that is `cut` out reads its
/// text as it is.
pub(in crate::kql) open spec fn token_read(ty: Type, cut: bool, s: Text) -> Text {
    if ty == Type::Guid && cut {
        s
    } else {
        trimmed_back(trimmed_front(s))
    }
}

/// What the value of a column of a match may be. Of a `string` it is the text. Of a scanned
/// type it is what a conversion of its token to the type may be. Of another type the text
/// is read, and it is null where that does not read.
pub(in crate::kql) open spec fn read_piece(q: Asked, ty: Type, cut: bool, s: Text) -> spec_fn(
    Fate<Value>,
) -> bool {
    if ty == Type::Str {
        just(Value::Str(s))
    } else if scanned_type(ty) {
        let tok = Value::Str(token_read(ty, cut, s));
        as_written(converted(q, just(tok), Type::Str, ty), Type::Str, ty, Some(tok))
    } else {
        just(
            match written_text(ty, s) {
                Some(v) => v,
                None => Value::Missing,
            },
        )
    }
}

/// What a column takes of a text with no match: null, and a `string` is "".
pub(in crate::kql) open spec fn read_nothing(ty: Type) -> Value {
    if ty == Type::Str {
        Value::Str(Seq::empty())
    } else {
        Value::Missing
    }
}

/// Whether a column may take `got`: a value that its piece of a match may be, or what it
/// takes of a text with no match.
pub(in crate::kql) open spec fn takes(
    q: Asked,
    parts: Seq<Piece>,
    relaxed: bool,
    of: Option<Seq<Text>>,
    n: nat,
    got: Value,
) -> bool {
    parts[n - 1] matches Piece::Column(_, read, _) && match of {
        Some(of) => read_piece(q, read, is_cut(parts, n - 1, relaxed), of[n - 1])(Ok(got)),
        None => got == read_nothing(read),
    }
}

/// Whether a row is another with the column of the `n`th piece set from a match, or to
/// nothing where there is none.
pub(in crate::kql) open spec fn sets_piece(
    q: Asked,
    t: Tabled,
    parts: Seq<Piece>,
    relaxed: bool,
    of: Option<Seq<Text>>,
    n: nat,
    before: Record,
    out: Record,
) -> bool {
    parts[n - 1] matches Piece::Column(name, read, declared) && exists|got: Value| #[trigger]
        takes(q, parts, relaxed, of, n, got) && sets_read(
            q,
            t,
            read,
            declared,
            name@,
            got,
            before,
            out,
        )
}

/// Whether a row is another with a column set to what was read, as the type that the column
/// is declared with.
pub(in crate::kql) open spec fn sets_read(
    q: Asked,
    t: Tabled,
    read: Type,
    declared: Type,
    name: Text,
    got: Value,
    before: Record,
    out: Record,
) -> bool {
    exists|v: Value| #[trigger]
        as_declared(q, read, declared, got, v) && out == set_value(t.stored, before, name, v)
}

/// A row with the first `n` columns of a pattern set from a match, or null
/// where there is none, each converted to the type it is declared with.
pub(in crate::kql) open spec fn with_pieces(
    q: Asked,
    t: Tabled,
    parts: Seq<Piece>,
    relaxed: bool,
    row: Record,
    of: Option<Seq<Text>>,
    n: nat,
    out: Record,
) -> bool
    decreases n,
{
    if 0 < n <= parts.len() {
        let m = (n - 1) as nat;
        match parts[n - 1] {
            Piece::Column(..) => exists|before: Record|
                with_pieces(q, t, parts, relaxed, row, of, m, before) && #[trigger] sets_piece(
                    q,
                    t,
                    parts,
                    relaxed,
                    of,
                    n,
                    before,
                    out,
                ),
            _ => with_pieces(q, t, parts, relaxed, row, of, m, out),
        }
    } else {
        out == row
    }
}

/// Whether a column's value, read as one type, is `v` as the type it is
/// declared with.
pub(in crate::kql) open spec fn as_declared(
    q: Asked,
    read: Type,
    declared: Type,
    got: Value,
    v: Value,
) -> bool {
    if read == declared {
        v == got
    } else {
        converted(q, just(got), read, declared)(Ok(v))
    }
}

/// The columns a pattern gives, of the types they are declared with.
pub(in crate::kql) open spec fn piece_columns(
    columns: Seq<(Text, Type)>,
    parts: Seq<Piece>,
    n: nat,
) -> Seq<(Text, Type)>
    decreases n,
{
    if 0 < n <= parts.len() {
        let before = piece_columns(columns, parts, (n - 1) as nat);
        match parts[n - 1] {
            Piece::Column(name, _, declared) => set_column(before, name@, declared),
            _ => before,
        }
    } else {
        columns
    }
}

/// Whether `g` is what `parse` makes of a row whose text comes to `v`.
pub(in crate::kql) open spec fn parses(
    q: Asked,
    t: Tabled,
    p: Parse,
    row: Record,
    v: Fate<Value>,
    g: Fate<Seq<Record>>,
) -> bool {
    match v {
        Err(stop) => g == Err::<Seq<Record>, Stop>(stop),
        // "A `string` is never null".
        Ok(v) => parses_text(
            q,
            t,
            p,
            row,
            match v {
                Value::Str(s) => s,
                _ => Seq::empty(),
            },
            g,
        ),
    }
}

/// Whether a column of a match may stop: a conversion of its token does.
pub(in crate::kql) open spec fn column_stops(
    q: Asked,
    parts: Seq<Piece>,
    relaxed: bool,
    of: Seq<Text>,
    stop: Stop,
) -> bool {
    exists|i: int|
        0 <= i < parts.len() && (#[trigger] parts[i] matches Piece::Column(_, read, _)
            && read_piece(q, read, is_cut(parts, i, relaxed), of[i])(Err(stop)))
}

/// The same of a text.
pub(in crate::kql) open spec fn parses_text(
    q: Asked,
    t: Tabled,
    p: Parse,
    row: Record,
    text: Text,
    g: Fate<Seq<Record>>,
) -> bool {
    let parts = p.parts@;
    if has_match(text, parts, p.relaxed) {
        ||| exists|pre: Text, of: Seq<Text>, out: Record|
            #![trigger is_match(text, parts, p.relaxed, pre, of), with_pieces(q, t, parts, p.relaxed, row, Some(of), parts.len(), out)]
            is_match(text, parts, p.relaxed, pre, of) && with_pieces(
                q,
                t,
                parts,
                p.relaxed,
                row,
                Some(of),
                parts.len(),
                out,
            ) && g == Ok::<Seq<Record>, Stop>(seq![out])
        ||| exists|pre: Text, of: Seq<Text>, stop: Stop|
            #![trigger is_match(text, parts, p.relaxed, pre, of), column_stops(q, parts, p.relaxed, of, stop)]
            is_match(text, parts, p.relaxed, pre, of) && column_stops(q, parts, p.relaxed, of, stop)
                && g == Err::<Seq<Record>, Stop>(stop)
    } else if p.only {
        g == Ok::<Seq<Record>, Stop>(Seq::empty())
    } else {
        exists|out: Record| #[trigger]
            with_pieces(q, t, parts, p.relaxed, row, None, parts.len(), out) && g == Ok::<
                Seq<Record>,
                Stop,
            >(seq![out])
    }
}

/// Whether `g` is what `parse` makes of the row with this number: of its
/// text, the value as a `string`.
pub(in crate::kql) open spec fn parse_at(
    q: Asked,
    t: Tabled,
    p: Parse,
    e: Expr,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases e, 3nat,
{
    |i: int, g: Fate<Seq<Record>>|
        exists|v: Fate<Value>|
            converted(
                on_row(q, t, rows[i]),
                value(on_row(q, t, rows[i]), e),
                type_of(on_row(q, t, rows[i]), e),
                Type::Str,
            )(v) && #[trigger] parses(on_row(q, t, rows[i]), t, p, rows[i], v, g)
}

/// What `parse` makes of rows, row by row.
pub(in crate::kql) open spec fn parse_rows(q: Asked, t: Tabled, p: Parse, e: Expr) -> spec_fn(
    Seq<Record>,
) -> Rows
    decreases e, 4nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), parse_at(q, t, p, e, rows))
}

/// Whether the pieces of a pattern are all read.
pub(in crate::kql) open spec fn all_read(parts: Seq<Piece>) -> bool {
    forall|i: int| 0 <= i < parts.len() ==> !((#[trigger] parts[i]) is Unread)
}

// ------------------------------------------------------------------ `kind=regex`
/// The flags that Kusto takes: those of Rust's `regex`, and no `-`.
pub(in crate::kql) open spec fn regex_flags(flags: Text) -> bool {
    forall|i: int| 0 <= i < flags.len() ==> "imsUuxR"@.contains(#[trigger] flags[i])
}

/// The flag `i` is how letters are compared, and is not written.
pub(in crate::kql) open spec fn regex_case(flags: Text) -> Case {
    if flags.contains('i') {
        Case::Simple
    } else {
        Case::Exact
    }
}

/// Whether a flag is written.
pub(in crate::kql) open spec fn regex_other() -> spec_fn(char) -> bool {
    |c: char| c != 'i'
}

/// The other flags stand in front, as `(?Us)`.
pub(in crate::kql) open spec fn regex_front(flags: Text) -> Text {
    let others = flags.filter(regex_other());
    if others.len() == 0 {
        Seq::empty()
    } else {
        "(?"@ + others + ")"@
    }
}

/// The group of a column of a type, as the plan has it but for groups within its own, which
/// hold nothing here. None of a `timespan` or a `dynamic`, which are not covered.
pub(in crate::kql) open spec fn regex_group(ty: Type) -> Option<Text> {
    match ty {
        Type::Str => Some("(.*)"@),
        Type::Int | Type::Long => Some(r"\s*([-+]?\d+)\s*"@),
        Type::Real => Some(r"\s*([-+]?\d+(?:\.\d+)?)\s*"@),
        Type::Bool => Some(r"\s*((?i)true|false)\s*"@),
        Type::Time => Some(r"\s*(.*)\s*"@),
        Type::Guid => Some(
            r"\s*([[:xdigit:]]{8}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{12}|[[:xdigit:]]{32}|[\[\{](?:[[:xdigit:]]{8}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{4}-[[:xdigit:]]{12}|[[:xdigit:]]{32})[\]\}])\s*"@,
        ),
        Type::Span | Type::Dyn | Type::Unknown => None,
    }
}

/// What a piece is in the expression: a text as it is written, in no group of its own.
pub(in crate::kql) open spec fn regex_part(piece: Piece) -> Text {
    match piece {
        Piece::Skip => ".*?"@,
        Piece::Text(t) => t@,
        Piece::Column(_, ty, _) => regex_group(ty)->0,
        Piece::Unread => Seq::empty(),
    }
}

/// The first `n` pieces as they are written.
pub(in crate::kql) open spec fn regex_parts(parts: Seq<Piece>, n: nat) -> Text
    decreases n,
{
    if 0 < n <= parts.len() {
        regex_parts(parts, (n - 1) as nat) + regex_part(parts[n - 1])
    } else {
        Seq::empty()
    }
}

/// The one expression of a stage.
pub(in crate::kql) open spec fn regex_of(parts: Seq<Piece>, flags: Text) -> Text {
    regex_front(flags) + regex_parts(parts, parts.len())
}

/// How many groups a text has, read alone; none where it is no expression alone.
pub(in crate::kql) open spec fn text_groups(t: Text) -> Option<nat> {
    match read_pattern(Dialect::Kusto, t, Seq::empty(), Case::Exact, Asks::First) {
        Some(of) => Some(of.groups),
        None => None,
    }
}

/// How many groups the first `n` pieces have: one of each column, and those of each text.
pub(in crate::kql) open spec fn regex_count(parts: Seq<Piece>, n: nat) -> nat
    decreases n,
{
    if 0 < n <= parts.len() {
        regex_count(parts, (n - 1) as nat) + match parts[n - 1] {
            Piece::Column(..) => 1nat,
            Piece::Text(t) => text_groups(t@)->0,
            _ => 0nat,
        }
    } else {
        0
    }
}

/// The patterns of `kind=regex` that are said here: flags that Kusto takes; every piece read;
/// every text an expression alone, for a text that is not (`"(" x ")"`) moves the groups; each
/// column read as the type it is declared with, which has a group; no name twice.
pub(in crate::kql) open spec fn regex_covered(parts: Seq<Piece>, flags: Text) -> bool {
    &&& regex_flags(flags)
    &&& forall|i: int|
        0 <= i < parts.len() ==> match #[trigger] parts[i] {
            Piece::Skip => true,
            Piece::Text(t) => text_groups(t@) is Some,
            Piece::Column(_, ty, declared) => ty == declared && regex_group(ty) is Some,
            Piece::Unread => false,
        }
    &&& forall|i: int, j: int|
        0 <= i < j < parts.len() ==> (#[trigger] parts[i] matches Piece::Column(a, ..) ==> (
        #[trigger] parts[j] matches Piece::Column(b, ..) ==> a@ != b@))
}

/// What the column of the piece at `i` may be of a match: a `string` what its group takes;
/// another type a conversion of that without the white space around it.
pub(in crate::kql) open spec fn regex_value(
    q: Asked,
    parts: Seq<Piece>,
    found: Match,
    i: int,
) -> spec_fn(Fate<Value>) -> bool {
    let took = group_text(numbered_group(found, regex_count(parts, i as nat) + 1));
    match parts[i] {
        Piece::Column(_, ty, _) => if ty == Type::Str {
            just(Value::Str(took))
        } else {
            let tok = Value::Str(trimmed_back(trimmed_front(took)));
            as_written(converted(q, just(tok), Type::Str, ty), Type::Str, ty, Some(tok))
        },
        _ => just(Value::Missing),
    }
}

/// Whether `got` has, at the place of each column, a value that it may be of the match.
pub(in crate::kql) open spec fn regex_takes(
    q: Asked,
    parts: Seq<Piece>,
    found: Match,
    got: Seq<Value>,
) -> bool {
    &&& got.len() == parts.len()
    &&& forall|i: int|
        0 <= i < parts.len() && #[trigger] parts[i] is Column ==> regex_value(q, parts, found, i)(
            Ok(got[i]),
        )
}

/// Whether every value of a column that is no `string` is there.
pub(in crate::kql) open spec fn regex_all_read(parts: Seq<Piece>, got: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i] matches Piece::Column(_, ty, _) ==> ty
            != Type::Str ==> !(got[i] is Missing))
}

/// What the columns take of a row with no match.
pub(in crate::kql) open spec fn regex_nothing(parts: Seq<Piece>) -> Seq<Value> {
    Seq::new(
        parts.len(),
        |i: int|
            match parts[i] {
                Piece::Column(_, ty, _) => read_nothing(ty),
                _ => Value::Missing,
            },
    )
}

/// A row with the columns of the first `n` pieces set.
pub(in crate::kql) open spec fn regex_row(
    t: Tabled,
    parts: Seq<Piece>,
    row: Record,
    got: Seq<Value>,
    n: nat,
) -> Record
    decreases n,
{
    if 0 < n <= parts.len() {
        let before = regex_row(t, parts, row, got, (n - 1) as nat);
        match parts[n - 1] {
            Piece::Column(name, ..) => set_value(t.stored, before, name@, got[n - 1]),
            _ => before,
        }
    } else {
        row
    }
}

/// What a row with no match gives: nothing for `parse-where`, else the row with its columns
/// null, and a `string` "".
pub(in crate::kql) open spec fn regex_missed(t: Tabled, p: Parse, row: Record) -> Seq<Record> {
    if p.only {
        Seq::empty()
    } else {
        seq![regex_row(t, p.parts@, row, regex_nothing(p.parts@), p.parts@.len())]
    }
}

/// Whether `g` is what `parse kind=regex` makes of a row with this text. Of an expression
/// that is not read as a whole nothing is said.
pub(in crate::kql) open spec fn parses_regex(
    q: Asked,
    t: Tabled,
    p: Parse,
    row: Record,
    text: Text,
    g: Fate<Seq<Record>>,
) -> bool {
    let parts = p.parts@;
    match regex_matches(
        Dialect::Kusto,
        regex_of(parts, p.flags@),
        Seq::empty(),
        regex_case(p.flags@),
        Asks::First,
        text,
    ) {
        None => true,
        Some(all) => if all.len() == 0 {
            g == Ok::<Seq<Record>, Stop>(regex_missed(t, p, row))
        } else {
            ||| exists|got: Seq<Value>| #[trigger]
                regex_takes(q, parts, all[0], got) && g == Ok::<Seq<Record>, Stop>(
                    if regex_all_read(parts, got) {
                        seq![regex_row(t, parts, row, got, parts.len())]
                    } else {
                        regex_missed(t, p, row)
                    },
                )
            ||| exists|i: int, stop: Stop|
                0 <= i < parts.len() && #[trigger] parts[i] is Column && #[trigger] regex_value(
                    q,
                    parts,
                    all[0],
                    i,
                )(Err(stop)) && g == Err::<Seq<Record>, Stop>(stop)
        },
    }
}

/// The same of what the text comes to: its stop, or what its value has as a text, null none.
pub(in crate::kql) open spec fn regex_of_value(
    q: Asked,
    t: Tabled,
    p: Parse,
    row: Record,
    v: Fate<Value>,
    g: Fate<Seq<Record>>,
) -> bool {
    match v {
        Err(stop) => g == Err::<Seq<Record>, Stop>(stop),
        Ok(v) => parses_regex(
            q,
            t,
            p,
            row,
            match v {
                Value::Str(s) => s,
                _ => Seq::empty(),
            },
            g,
        ),
    }
}

/// The same of the row with this number: of its text, the value as a `string`.
pub(in crate::kql) open spec fn regex_at(
    q: Asked,
    t: Tabled,
    p: Parse,
    e: Expr,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases e, 3nat,
{
    |i: int, g: Fate<Seq<Record>>|
        exists|v: Fate<Value>|
            converted(
                on_row(q, t, rows[i]),
                value(on_row(q, t, rows[i]), e),
                type_of(on_row(q, t, rows[i]), e),
                Type::Str,
            )(v) && #[trigger] regex_of_value(on_row(q, t, rows[i]), t, p, rows[i], v, g)
}

/// What `parse kind=regex` makes of rows, row by row.
pub(in crate::kql) open spec fn regex_rows(q: Asked, t: Tabled, p: Parse, e: Expr) -> spec_fn(
    Seq<Record>,
) -> Rows
    decreases e, 4nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), regex_at(q, t, p, e, rows))
}

/// "`parse`" and "`parse-where`": each row with the columns its text's match
/// gives; the text is the value as a `string`.
pub(in crate::kql) open spec fn parsed(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 2nat, 0nat,
{
    match s.is {
        Does::Parse(p) => match p.of {
            Some(e) => {
                let columns = piece_columns(before.columns, p.parts@, p.parts@.len());
                if p.regex && regex_covered(p.parts@, p.flags@) {
                    Tabled { columns, may: then(before.may, regex_rows(q, before, p, e)), ..before }
                } else if p.regex || !all_read(p.parts@) {
                    Tabled {
                        columns,
                        may: then(before.may, |rows: Seq<Record>| boxed_each(q, "parse"@, rows)),
                        ..before
                    }
                } else {
                    Tabled { columns, may: then(before.may, parse_rows(q, before, p, e)), ..before }
                }
            },
            // Kusto refuses `parse` without what it reads.
            None => refused_table(before),
        },
        _ => before,
    }
}

// ------------------------------------------------------------------ the measured answers
/// A scanned column may be what its token reads as.
proof fn check_the_token_s_value_is_allowed(q: Asked, ty: Type, cut: bool, s: Text)
    requires
        scanned_type(ty),
        scans(ty, token_read(ty, cut, s)),
    ensures
        read_piece(q, ty, cut, s)(Ok(written_text(ty, token_read(ty, cut, s))->0)),
{
    let tok = token_read(ty, cut, s);
    assert(read_constant(Type::Str, ty, Value::Str(tok)) == Some(written_text(ty, tok)->0));
}

/// Three texts as one, and what stands before each.
proof fn lemma_three(of: Seq<Text>)
    requires
        of.len() == 3,
    ensures
        of.flatten() == of[0] + of[1] + of[2],
        of.take(1).flatten() == of[0],
{
    let two = of.drop_first();
    let one = two.drop_first();
    assert(one.drop_first() =~= Seq::empty());
    assert(one.drop_first().flatten() =~= Seq::empty());
    assert(one.flatten() =~= of[2]);
    assert(two.flatten() =~= of[1] + of[2]);
    assert(of.flatten() =~= of[0] + of[1] + of[2]);
    assert(of.take(1).drop_first() =~= Seq::empty());
    assert(of.take(1).drop_first().flatten() =~= Seq::empty());
    assert(of.take(1).flatten() =~= of[0]);
}

/// One or two digits are a `long`.
proof fn lemma_small_long(s: Text)
    requires
        1 <= s.len() <= 2,
        digit_run(s),
    ensures
        scans(Type::Long, s),
        written_text(Type::Long, s) == Some(Value::Int(digits_value(s) as int)),
{
    reveal_with_fuel(leading, 3);
    reveal_with_fuel(digits_value, 3);
    assert(is_decimal_digit(s[0]));
    assert(unsigned(s) == s);
    assert(without_sign(s) == s);
    if s.len() == 2 {
        assert(is_decimal_digit(s[1]));
        assert(s.skip(1).skip(1) =~= Seq::empty());
        assert(s.skip(1)[0] == s[1]);
        assert(s.drop_last().drop_last() =~= Seq::empty());
        assert(s.drop_last().last() == s[0]);
    } else {
        assert(s.skip(1) =~= Seq::empty());
        assert(s.drop_last() =~= Seq::empty());
    }
    assert(leading(s) == s.len());
    assert(s.skip(s.len() as int) =~= Seq::empty());
    assert(is_number(s));
    assert(digits_value(s) <= 99);
}

/// The shape of `"n=" x:long` and one piece more.
spec fn asks_n(parts: Seq<Piece>) -> bool {
    &&& parts.len() == 3
    &&& parts[0] matches Piece::Text(t) && t@ == seq!['n', '=']
    &&& parts[1] matches Piece::Column(_, ty, _) && ty == Type::Long
}

/// What the column takes where `a` spaces and then `k` digits stand, which no digit
/// follows: them, and white space behind.
proof fn lemma_token(parts: Seq<Piece>, rest: Text, of: Text, a: int, k: int)
    requires
        asks_n(parts),
        scanned_there(parts, 1, rest, of),
        0 <= a,
        1 <= k <= 2,
        a + k < rest.len(),
        forall|j: int| 0 <= j < a ==> #[trigger] rest[j] == ' ',
        digit_run(rest.subrange(a, a + k)),
        rest[a] != '0',
        !is_decimal_digit(rest[a + k]),
        !unicode_space(rest[a]),
    ensures
        a + k <= of.len() <= rest.len(),
        of == rest.take(of.len() as int),
        white_alone(of.skip(a + k)),
        texts_from(parts, 2) == seq![' '] ==> forall|j: int|
            a + k <= j < of.len() ==> #[trigger] of[j] != ' ',
{
    let (x, b) = choose|x: int, b: int| #[trigger] token_at(parts, 1, rest, of, x, b);
    let tok = of.subrange(x, b);
    assert(rest.subrange(a, a + k)[0] == rest[a]);
    assert(is_decimal_digit(rest[a]));
    assert(tok.len() > 0) by {
        assert(written_as(Type::Long, tok));
        assert(without_sign(Seq::<char>::empty()).len() == 0);
    }
    assert(tok[0] == rest[x]);
    if x > a {
        assert(of.take(x)[a] == rest[a]);
    }
    assert(x <= a);
    if x < a {
        assert(rest[x] == ' ');
        assert(without_sign(tok) == tok);
        assert(!is_decimal_digit(tok[0]));
        assert(false);
    }
    assert(without_sign(tok) == tok);
    if b > a + k {
        assert(tok[k] == rest[a + k]);
        assert(!is_decimal_digit(tok[k]));
        assert(!digit_run(tok));
        assert(false);
    }
    if b < a + k {
        lemma_small_long(rest.subrange(a, a + k));
        assert(false);
    }
}

/// A match of `"n=" x:long *` on `n=55x` gives 55, not 5, and there is one.
proof fn check_the_longest_token(parts: Seq<Piece>)
    requires
        asks_n(parts),
        parts[2] is Skip,
        !unicode_space('5'),
        !unicode_space('x'),
    ensures
        ({
            let text = seq!['n', '=', '5', '5', 'x'];
            &&& has_match(text, parts, false)
            &&& forall|pre: Text, of: Seq<Text>| #[trigger]
                is_match(text, parts, false, pre, of) ==> token_read(Type::Long, false, of[1])
                    == seq!['5', '5']
        }),
{
    reveal_with_fuel(may_stop, 3);
    let text = seq!['n', '=', '5', '5', 'x'];
    let rest = seq!['5', '5', 'x'];
    let token = seq!['5', '5'];
    lemma_small_long(token);
    assert(digits_value(token) == 55) by {
        reveal_with_fuel(digits_value, 3);
        assert(token.drop_last() =~= seq!['5']);
        assert(token.drop_last().drop_last() =~= Seq::empty());
    }
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_split(text, parts, p, o) && typed_fit(text, parts, false, p, o) implies p.len() == 0
        && o[0] == seq!['n', '='] && o[1] == token by {
        assert(parts[0] is Text);
        lemma_three(o);
        let all = p + o.flatten();
        assert(all[p.len() as int] == 'n');
        assert(text[p.len() as int] == 'n');
        assert(p.len() == 0);
        assert(is_scanned(parts, 1, false));
        assert(text.skip(starts_at(p, o, 1)) =~= rest);
        assert(rest.subrange(0, 2) =~= token);
        lemma_token(parts, rest, o[1], 0, 2);
        if o[1].len() > 2 {
            assert(o[1].skip(2)[0] == 'x');
        }
        assert(o[1] =~= token);
    }
    let of = seq![seq!['n', '='], token, Seq::<char>::empty()];
    let pre = Seq::<char>::empty();
    lemma_three(of);
    assert(token_at(parts, 1, rest, token, 0, 2)) by {
        assert(token =~= rest.take(2));
        assert(token.subrange(0, 2) =~= token);
        assert(texts_from(parts, 2) =~= Seq::empty());
        assert forall|n: int| 2 < n <= rest.len() implies !scans(
            Type::Long,
            #[trigger] rest.subrange(0, n),
        ) by {
            let longer = rest.subrange(0, n);
            assert(longer[2] == 'x');
            assert(without_sign(longer) == longer);
        }
    }
    assert(text.skip(starts_at(pre, of, 1)) =~= rest);
    assert(pre + of.flatten() =~= text.take(4));
    assert(is_split(text, parts, pre, of));
    assert(typed_fit(text, parts, false, pre, of));
    assert(reads(parts, of, false));
    assert(is_match(text, parts, false, pre, of));
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_match(text, parts, false, p, o) implies token_read(Type::Long, false, o[1]) == seq![
        '5',
        '5',
    ] by {
        assert(trimmed_front(token) == token);
        assert(trimmed_back(token) == token);
    }
}

/// `n= 5 ;` with `"n=" x:long ";"` takes the token `5`.
proof fn check_white_around_a_token(parts: Seq<Piece>)
    requires
        asks_n(parts),
        parts[2] matches Piece::Text(t) && t@ == seq![';'],
        unicode_space(' '),
        !unicode_space('5'),
        !unicode_space(';'),
    ensures
        ({
            let text = seq!['n', '=', ' ', '5', ' ', ';'];
            &&& has_match(text, parts, false)
            &&& forall|pre: Text, of: Seq<Text>| #[trigger]
                is_match(text, parts, false, pre, of) ==> token_read(Type::Long, false, of[1])
                    == seq!['5']
        }),
{
    reveal_with_fuel(may_stop, 3);
    let text = seq!['n', '=', ' ', '5', ' ', ';'];
    let rest = seq![' ', '5', ' ', ';'];
    let taken = seq![' ', '5', ' '];
    let token = seq!['5'];
    lemma_small_long(token);
    assert(digits_value(token) == 5) by {
        reveal_with_fuel(digits_value, 2);
        assert(token.drop_last() =~= Seq::empty());
    }
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_split(text, parts, p, o) && typed_fit(text, parts, false, p, o) implies p.len() == 0
        && o[0] == seq!['n', '='] && o[1] == taken && o[2] == seq![';'] by {
        assert(parts[0] is Text && parts[2] is Text);
        lemma_three(o);
        let all = p + o.flatten();
        assert(all == text);
        assert(text[p.len() as int] == 'n');
        assert(p.len() == 0);
        assert(is_scanned(parts, 1, false));
        assert(text.skip(starts_at(p, o, 1)) =~= rest);
        assert(rest.subrange(1, 2) =~= token);
        lemma_token(parts, rest, o[1], 1, 1);
        if o[1].len() > 3 {
            assert(o[1].skip(2)[1] == ';');
        }
        assert(o[1] =~= taken);
    }
    assert(token_at(parts, 1, rest, taken, 1, 2)) by {
        assert(taken =~= rest.take(3));
        assert(taken.subrange(1, 2) =~= token);
        assert(white_alone(taken.take(1)));
        assert(white_alone(taken.skip(2)));
        assert(texts_from(parts, 2) =~= seq![';']) by {
            reveal_with_fuel(texts_from, 2);
        }
        assert(seq![';'][0] != seq![' '][0]);
        assert forall|n: int| 2 < n <= rest.len() implies !scans(
            Type::Long,
            #[trigger] rest.subrange(1, n),
        ) by {
            let longer = rest.subrange(1, n);
            assert(longer[1] == ' ');
            assert(without_sign(longer) == longer);
        }
    }
    let of = seq![seq!['n', '='], taken, seq![';']];
    let pre = Seq::<char>::empty();
    lemma_three(of);
    assert(text.skip(starts_at(pre, of, 1)) =~= rest);
    assert(pre + of.flatten() =~= text);
    assert(is_split(text, parts, pre, of));
    assert(typed_fit(text, parts, false, pre, of));
    assert(reads(parts, of, false));
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_split(text, parts, p, o) && typed_fit(text, parts, false, p, o) implies !before(
        p,
        o,
        pre,
        of,
    ) by {
        assert forall|i: int| 0 <= i < 3 implies (#[trigger] o[i]).len() == of[i].len() by {}
    }
    assert(is_match(text, parts, false, pre, of));
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_match(text, parts, false, p, o) implies token_read(Type::Long, false, o[1]) == seq![
        '5',
    ] by {
        assert(taken.skip(1) =~= seq!['5', ' ']);
        assert(seq!['5', ' '].drop_last() =~= token);
        reveal_with_fuel(trimmed_front, 2);
        reveal_with_fuel(trimmed_back, 2);
        assert(trimmed_front(taken) == seq!['5', ' ']);
        assert(trimmed_back(seq!['5', ' ']) == token);
    }
}

/// `n=a;n=5;` with the same takes the token `5`: the search goes on to the next `n=`.
proof fn check_the_search_goes_on(parts: Seq<Piece>)
    requires
        asks_n(parts),
        parts[2] matches Piece::Text(t) && t@ == seq![';'],
        !unicode_space('a'),
        !unicode_space('5'),
        !unicode_space(';'),
    ensures
        ({
            let text = seq!['n', '=', 'a', ';', 'n', '=', '5', ';'];
            &&& has_match(text, parts, false)
            &&& forall|pre: Text, of: Seq<Text>| #[trigger]
                is_match(text, parts, false, pre, of) ==> token_read(Type::Long, false, of[1])
                    == seq!['5']
        }),
{
    reveal_with_fuel(may_stop, 3);
    let text = seq!['n', '=', 'a', ';', 'n', '=', '5', ';'];
    let token = seq!['5'];
    lemma_small_long(token);
    assert(digits_value(token) == 5) by {
        reveal_with_fuel(digits_value, 2);
        assert(token.drop_last() =~= Seq::empty());
    }
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_split(text, parts, p, o) && typed_fit(text, parts, false, p, o) implies p.len() == 4
        && o[0] == seq!['n', '='] && o[1] == token && o[2] == seq![';'] by {
        assert(parts[0] is Text && parts[2] is Text);
        lemma_three(o);
        let all = p + o.flatten();
        assert(all == text);
        assert(text[p.len() as int] == 'n');
        assert(p.len() == 0 || p.len() == 4);
        assert(is_scanned(parts, 1, false));
        let rest = text.skip(starts_at(p, o, 1));
        if p.len() == 0 {
            let (x, b) = choose|x: int, b: int| #[trigger] token_at(parts, 1, rest, o[1], x, b);
            let tok = o[1].subrange(x, b);
            assert(rest[0] == 'a');
            if x > 0 {
                assert(o[1].take(x)[0] == 'a');
            }
            assert(tok.len() > 0) by {
                assert(written_as(Type::Long, tok));
                assert(without_sign(Seq::<char>::empty()).len() == 0);
            }
            assert(tok[0] == 'a');
            assert(without_sign(tok) == tok);
            assert(!is_decimal_digit(tok[0]));
            assert(false);
        }
        assert(rest =~= seq!['5', ';']);
        assert(rest.subrange(0, 1) =~= token);
        lemma_token(parts, rest, o[1], 0, 1);
        if o[1].len() > 1 {
            assert(o[1].skip(1)[0] == ';');
        }
        assert(o[1] =~= token);
    }
    let rest = seq!['5', ';'];
    assert(token_at(parts, 1, rest, token, 0, 1)) by {
        assert(token =~= rest.take(1));
        assert(token.subrange(0, 1) =~= token);
        assert(texts_from(parts, 2) =~= seq![';']) by {
            reveal_with_fuel(texts_from, 2);
        }
        assert(seq![';'][0] != seq![' '][0]);
        assert forall|n: int| 1 < n <= rest.len() implies !scans(
            Type::Long,
            #[trigger] rest.subrange(0, n),
        ) by {
            let longer = rest.subrange(0, n);
            assert(longer[1] == ';');
            assert(without_sign(longer) == longer);
        }
    }
    let of = seq![seq!['n', '='], token, seq![';']];
    let pre = seq!['n', '=', 'a', ';'];
    lemma_three(of);
    assert(text.skip(starts_at(pre, of, 1)) =~= rest);
    assert(pre + of.flatten() =~= text);
    assert(is_split(text, parts, pre, of));
    assert(typed_fit(text, parts, false, pre, of));
    assert(reads(parts, of, false));
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_split(text, parts, p, o) && typed_fit(text, parts, false, p, o) implies !before(
        p,
        o,
        pre,
        of,
    ) by {
        assert forall|i: int| 0 <= i < 3 implies (#[trigger] o[i]).len() == of[i].len() by {}
    }
    assert(is_match(text, parts, false, pre, of));
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_match(text, parts, false, p, o) implies token_read(Type::Long, false, o[1]) == seq![
        '5',
    ] by {
        assert(trimmed_front(token) == token);
        assert(trimmed_back(token) == token);
    }
}

/// `n=5 ` with `"n=" x:long " "` has a match.
proof fn check_one_space_behind(parts: Seq<Piece>)
    requires
        asks_n(parts),
        parts[2] matches Piece::Text(t) && t@ == seq![' '],
        !unicode_space('5'),
    ensures
        ({
            let text = seq!['n', '=', '5', ' '];
            has_match(text, parts, false)
        }),
{
    reveal_with_fuel(may_stop, 3);
    reveal_with_fuel(texts_from, 2);
    let text = seq!['n', '=', '5', ' '];
    let rest = seq!['5', ' '];
    let token = seq!['5'];
    lemma_small_long(token);
    let of = seq![seq!['n', '='], token, seq![' ']];
    let pre = Seq::<char>::empty();
    lemma_three(of);
    assert(token_at(parts, 1, rest, token, 0, 1)) by {
        assert(token =~= rest.take(1));
        assert(token.subrange(0, 1) =~= token);
        assert forall|n: int| 1 < n <= rest.len() implies !scans(
            Type::Long,
            #[trigger] rest.subrange(0, n),
        ) by {
            let longer = rest.subrange(0, n);
            assert(longer[1] == ' ');
            assert(without_sign(longer) == longer);
        }
    }
    assert(text.skip(starts_at(pre, of, 1)) =~= rest);
    assert(pre + of.flatten() =~= text);
    assert(is_split(text, parts, pre, of));
    assert(typed_fit(text, parts, false, pre, of));
    assert(reads(parts, of, false));
    assert forall|p: Text, o: Seq<Text>| #[trigger]
        is_split(text, parts, p, o) && typed_fit(text, parts, false, p, o) implies !before(
        p,
        o,
        pre,
        of,
    ) by {
        assert(parts[0] is Text && parts[2] is Text);
        lemma_three(o);
        let all = p + o.flatten();
        assert(all == text);
        assert(text[p.len() as int] == 'n');
        assert(p.len() == 0);
        assert(is_scanned(parts, 1, false));
        assert(text.skip(starts_at(p, o, 1)) =~= rest);
        assert(rest.subrange(0, 1) =~= token);
        assert(texts_from(parts, 2) =~= seq![' ']);
        lemma_token(parts, rest, o[1], 0, 1);
        if o[1].len() > 1 {
            assert(o[1][1] == ' ');
        }
        assert(o[1] =~= token);
        assert forall|i: int| 0 <= i < 3 implies (#[trigger] o[i]).len() == of[i].len() by {}
    }
    assert(is_match(text, parts, false, pre, of));
}

/// `n= 5  ` with the same has none.
proof fn check_two_spaces_behind(parts: Seq<Piece>)
    requires
        asks_n(parts),
        parts[2] matches Piece::Text(t) && t@ == seq![' '],
        !unicode_space('5'),
    ensures
        ({
            let text = seq!['n', '=', ' ', '5', ' ', ' '];
            !has_match(text, parts, false)
        }),
{
    reveal_with_fuel(may_stop, 3);
    reveal_with_fuel(texts_from, 2);
    let text = seq!['n', '=', ' ', '5', ' ', ' '];
    let rest = seq![' ', '5', ' ', ' '];
    let token = seq!['5'];
    assert forall|p: Text, o: Seq<Text>| !#[trigger] is_match(text, parts, false, p, o) by {
        if is_match(text, parts, false, p, o) {
            assert(parts[0] is Text && parts[2] is Text);
            lemma_three(o);
            let all = p + o.flatten();
            assert(all == text);
            assert(text[p.len() as int] == 'n');
            assert(p.len() == 0);
            assert(is_scanned(parts, 1, false));
            assert(text.skip(starts_at(p, o, 1)) =~= rest);
            assert(rest.subrange(1, 2) =~= token);
            assert(texts_from(parts, 2) =~= seq![' ']);
            lemma_token(parts, rest, o[1], 1, 1);
            if o[1].len() > 2 {
                assert(o[1][2] == ' ');
            }
            assert(all.len() == 5);
        }
    }
}

/// Relaxed, the search looks no further: `n=a n=5 m=3` with `"n=" x:long * " m=" y` has
/// no match.
proof fn check_relaxed_looks_no_further(parts: Seq<Piece>)
    requires
        parts.len() == 5,
        parts[0] matches Piece::Text(t) && t@ == seq!['n', '='],
        parts[1] matches Piece::Column(_, ty, _) && ty == Type::Long,
        parts[2] is Skip,
        parts[3] matches Piece::Text(t) && t@ == seq![' ', 'm', '='],
        parts[4] matches Piece::Column(_, ty, _) && ty == Type::Str,
        !unicode_space('a'),
    ensures
        ({
            let text = seq!['n', '=', 'a', ' ', 'n', '=', '5', ' ', 'm', '=', '3'];
            !has_match(text, parts, true)
        }),
{
    reveal_with_fuel(may_stop, 3);
    reveal_with_fuel(texts_from, 3);
    let text = seq!['n', '=', 'a', ' ', 'n', '=', '5', ' ', 'm', '=', '3'];
    assert forall|p: Text, o: Seq<Text>| !#[trigger] is_match(text, parts, true, p, o) by {
        if is_match(text, parts, true, p, o) {
            let of = seq![
                seq!['n', '='],
                Seq::<char>::empty(),
                seq!['a', ' ', 'n', '=', '5'],
                seq![' ', 'm', '='],
                seq!['3'],
            ];
            let e = Seq::<char>::empty();
            reveal_with_fuel(Seq::flatten, 6);
            assert(e + of.flatten() =~= text);
            assert(is_split(text, parts, e, of));
            assert(cut_fit(parts, true, of));
            assert(p.len() == 0);
            assert(o[0] == seq!['n', '=']) by {
                assert(parts[0] is Text);
            }
            assert(is_scanned(parts, 1, true));
            lemma_three_first(o);
            let rest = text.skip(starts_at(p, o, 1));
            assert(rest =~= text.skip(2));
            let (x, b) = choose|x: int, b: int| #[trigger] token_at(parts, 1, rest, o[1], x, b);
            let tok = o[1].subrange(x, b);
            assert(rest[0] == 'a');
            if x > 0 {
                assert(o[1].take(x)[0] == 'a');
            }
            assert(tok.len() > 0) by {
                assert(written_as(Type::Long, tok));
                assert(without_sign(Seq::<char>::empty()).len() == 0);
            }
            assert(tok[0] == 'a');
            assert(without_sign(tok) == tok);
            assert(!is_decimal_digit(tok[0]));
            assert(false);
        }
    }
}

/// The first of some texts is what stands before the second.
proof fn lemma_three_first(of: Seq<Text>)
    requires
        of.len() >= 1,
    ensures
        of.take(1).flatten() == of[0],
{
    assert(of.take(1).drop_first() =~= Seq::empty());
    assert(of.take(1).drop_first().flatten() =~= Seq::empty());
    assert(of.take(1).flatten() =~= of[0]);
}

/// A `guid` is no run: 36 characters of one are, and more behind them are not.
proof fn check_a_guid_is_no_run(guid: Text, more: Text)
    requires
        guid.len() == 36,
        guid_bare(guid),
        more.len() > 0,
    ensures
        guid_written(guid),
        !guid_written(guid + more),
{
    assert(is_hex_character(guid[0]));
    assert((guid + more)[0] == guid[0]);
}

/// Digits are the number that they write, where 64 bits hold it.
proof fn lemma_digits_read(s: Text)
    requires
        digit_run(s),
    ensures
        read_number(s) matches Some(Value::Int(n)) ==> n == digits_value(s),
        digits_value(s) <= 0x7fff_ffff_ffff_ffff ==> read_number(s) == Some(
            Value::Int(digits_value(s) as int),
        ),
        digits_value(s) > 0x7fff_ffff_ffff_ffff ==> !(read_number(s) matches Some(v) && v is Int),
{
    lemma_leading_digits(s);
    assert(is_decimal_digit(s[0]));
    assert(unsigned(s) == s);
    assert(s.skip(s.len() as int) =~= Seq::empty());
    assert(is_number(s));
}

proof fn lemma_leading_digits(s: Text)
    requires
        forall|k: int| 0 <= k < s.len() ==> is_decimal_digit(#[trigger] s[k]),
    ensures
        leading(s) == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(is_decimal_digit(s[0]));
        let t = s.skip(1);
        assert forall|k: int| 0 <= k < t.len() implies is_decimal_digit(#[trigger] t[k]) by {
            assert(t[k] == s[k + 1]);
        }
        lemma_leading_digits(t);
    }
}

/// So many nines.
spec fn nines(n: nat) -> Text {
    Seq::new(n, |k: int| '9')
}

proof fn lemma_nines(n: nat)
    ensures
        digits_value(nines(n)) == ten_to(n) - 1,
    decreases n,
{
    if n > 0 {
        assert(nines(n).drop_last() =~= nines((n - 1) as nat));
        lemma_nines((n - 1) as nat);
    }
}

/// The longest start of eleven nines that an `int` holds is nine of them, and of twenty a
/// `long` holds eighteen.
proof fn check_the_longest_in_range()
    ensures
        scans(Type::Int, nines(9)),
        !scans(Type::Int, nines(10)),
        !scans(Type::Int, nines(11)),
        scans(Type::Long, nines(18)),
        !scans(Type::Long, nines(19)),
        !scans(Type::Long, nines(20)),
{
    reveal_with_fuel(ten_to, 21);
    assert forall|n: nat| 0 < n implies #[trigger] digit_run(nines(n)) && without_sign(nines(n))
        == nines(n) by {
        assert(nines(n)[0] == '9');
    }
    assert forall|n: nat| 0 < n <= 20 implies {
        &&& digits_value(#[trigger] nines(n)) == ten_to(n) - 1
        &&& ten_to(n) - 1 <= 0x7fff_ffff_ffff_ffff ==> read_number(nines(n)) == Some(
            Value::Int(ten_to(n) - 1),
        )
        &&& ten_to(n) - 1 > 0x7fff_ffff_ffff_ffff ==> !(read_number(nines(n)) matches Some(v)
            && v is Int)
    } by {
        lemma_nines(n);
        assert(digit_run(nines(n)));
        lemma_digits_read(nines(n));
    }
    assert(digit_run(nines(9)) && digit_run(nines(10)) && digit_run(nines(11)));
    assert(digit_run(nines(18)) && digit_run(nines(19)) && digit_run(nines(20)));
}

/// A typed column that is first stands at the start: `a5;6` with `x:long ";" y` has no
/// match.
proof fn check_a_typed_column_first(parts: Seq<Piece>)
    requires
        parts.len() == 3,
        parts[0] matches Piece::Column(_, ty, _) && ty == Type::Long,
        parts[1] matches Piece::Text(t) && t@ == seq![';'],
        parts[2] matches Piece::Column(_, ty, _) && ty == Type::Str,
        !unicode_space('a'),
    ensures
        ({
            let text = seq!['a', '5', ';', '6'];
            !has_match(text, parts, false)
        }),
{
    let text = seq!['a', '5', ';', '6'];
    assert forall|p: Text, o: Seq<Text>| !#[trigger] is_match(text, parts, false, p, o) by {
        if is_match(text, parts, false, p, o) {
            assert(is_scanned(parts, 0, false));
            assert(p.len() == 0);
            assert(o.take(0) =~= Seq::empty());
            assert(o.take(0).flatten() =~= Seq::empty());
            let r = text.skip(starts_at(p, o, 0));
            assert(r =~= text);
            let (x, b) = choose|x: int, b: int| #[trigger] token_at(parts, 0, r, o[0], x, b);
            let tok = o[0].subrange(x, b);
            if x > 0 {
                assert(o[0].take(x)[0] == 'a');
            }
            assert(tok.len() > 0) by {
                assert(written_as(Type::Long, tok));
                assert(without_sign(Seq::<char>::empty()).len() == 0);
            }
            assert(tok[0] == 'a');
            assert(without_sign(tok) == tok);
            assert(!is_decimal_digit(tok[0]));
            assert(false);
        }
    }
}

} // verus!
