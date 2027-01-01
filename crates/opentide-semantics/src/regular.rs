//! Regular expressions in the plain sense: a small language that a lowering
//! writes patterns in, the text each is written as, and which stretches of a text
//! it takes. [`lemma_regular`] says that the definition of a pattern in `re2`
//! reads the text so and matches so, which spares a proof about a written pattern
//! both the reader and the order of matches.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

mod ends;
mod reads;

use vstd::prelude::*;

use crate::pattern::alike;
#[cfg(verus_keep_ghost)]
use crate::pattern::fresh;
use crate::text::{Asks, regex_matches};
use crate::value::Text;
use crate::words::{Case, Dialect};

verus! {

/// A bound of a range in a class.
pub ghost struct Bound {
    /// The character that the bound is.
    pub of: char,
    /// Written as `\x` and two digits, small letters.
    pub hex: bool,
}

/// From one character to another; the same bound twice is written once.
pub ghost struct Span {
    /// The first character.
    pub low: Bound,
    /// The last character, itself included.
    pub high: Bound,
}

/// A part of a regular expression.
pub ghost enum Bit {
    /// A character as itself.
    Sign(char),
    /// `.`, which takes a line break too.
    Any,
    /// `[...]`, or with `true` `[^...]`.
    Class(bool, Seq<Span>),
    /// `*` behind a part that takes one character, or with `true` `+`.
    Many(Box<Bit>, bool),
    /// `(?:...|...)`.
    Either(Seq<Seq<Bit>>),
    /// `(...)?`.
    Maybe(Seq<Bit>),
}

/// Whether a part takes one character.
pub open spec fn is_single(of: Bit) -> bool {
    of is Sign || of is Any || of is Class
}

/// Whether a part that takes one character takes this one.
pub open spec fn has(of: Bit, case: Case, c: char) -> bool {
    match of {
        Bit::Sign(own) => alike(case, own, c),
        Bit::Any => true,
        Bit::Class(negated, spans) => (exists|i: int, d: char|
            0 <= i < spans.len() && (#[trigger] spans[i]).low.of <= d <= spans[i].high.of
                && #[trigger] alike(case, d, c)) != negated,
        _ => false,
    }
}

/// Whether a part takes what stands between two places of a text.
pub open spec fn takes(of: Bit, case: Case, s: Text, from: int, to: int) -> bool
    decreases of, 0nat,
{
    &&& 0 <= from <= to <= s.len()
    &&& match of {
        Bit::Many(one, some) => {
            &&& some ==> from < to
            &&& forall|k: int| from <= k < to ==> has(*one, case, #[trigger] s[k])
        },
        Bit::Either(rows) => exists|i: int|
            0 <= i < rows.len() && take(#[trigger] rows[i], case, s, from, to),
        Bit::Maybe(row) => from == to || take(row, case, s, from, to),
        _ => to == from + 1 && has(of, case, s[from]),
    }
}

/// Whether some parts, one behind the other, take it.
pub open spec fn take(of: Seq<Bit>, case: Case, s: Text, from: int, to: int) -> bool
    decreases of, of.len(),
{
    if of.len() == 0 {
        0 <= from == to <= s.len()
    } else {
        exists|mid: int| #[trigger]
            cut(mid) && takes(of[0], case, s, from, mid) && take(of.skip(1), case, s, mid, to)
    }
}

/// A place between two parts: what a proof names to say that [`take`] holds. A
/// solver can't find the place by the recursive functions themselves.
pub open spec fn cut(at: int) -> bool {
    true
}

// How they are written.
/// A character that is no sign of `re2`.
pub open spec fn sign_text(c: char) -> Text {
    if c == '\\' || c == '.' || c == '+' || c == '*' || c == '?' || c == '(' || c == ')' || c == '|'
        || c == '[' || c == ']' || c == '{' || c == '}' || c == '^' || c == '$' {
        seq!['\\', c]
    } else {
        seq![c]
    }
}

/// A digit of a hexadecimal number, as a small letter above 9.
pub open spec fn hex_digit(n: nat) -> char {
    if n < 10 {
        ('0' as nat + n) as char
    } else {
        ('a' as nat + n - 10) as char
    }
}

/// A bound as it is written.
pub open spec fn bound_text(of: Bound) -> Text {
    let c = of.of;
    if of.hex {
        seq!['\\', 'x', hex_digit(c as nat / 16), hex_digit(c as nat % 16)]
    } else if c == '\\' || c == ']' || c == '^' || c == '-' || c == '[' || c == '&' || c == '~' || c
        == '|' {
        seq!['\\', c]
    } else {
        seq![c]
    }
}

/// The ranges of a class as they are written.
pub open spec fn spans_text(of: Seq<Span>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        bound_text(of[0].low) + (if of[0].low == of[0].high {
            Seq::empty()
        } else {
            seq!['-'] + bound_text(of[0].high)
        }) + spans_text(of.skip(1))
    }
}

/// A part as it is written.
pub open spec fn bit_text(of: Bit) -> Text
    decreases of, 0nat,
{
    match of {
        Bit::Sign(c) => sign_text(c),
        Bit::Any => seq!['.'],
        Bit::Class(negated, spans) => (if negated {
            seq!['[', '^']
        } else {
            seq!['[']
        }) + spans_text(spans) + seq![']'],
        Bit::Many(one, some) => bit_text(*one).push(
            if some {
                '+'
            } else {
                '*'
            },
        ),
        Bit::Either(rows) => seq!['(', '?', ':'] + rows_text(rows) + seq![')'],
        Bit::Maybe(row) => seq!['('] + row_text(row) + seq![')', '?'],
    }
}

/// Some parts as they are written.
pub open spec fn row_text(of: Seq<Bit>) -> Text
    decreases of, of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        bit_text(of[0]) + row_text(of.skip(1))
    }
}

/// Some rows with `|` between them.
pub open spec fn rows_text(of: Seq<Seq<Bit>>) -> Text
    decreases of, of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else if of.len() == 1 {
        row_text(of[0])
    } else {
        row_text(of[0]) + seq!['|'] + rows_text(of.skip(1))
    }
}

/// Whether a range is one `re2` reads.
pub open spec fn is_span(of: Span) -> bool {
    &&& of.low.of <= of.high.of
    &&& of.low.hex ==> of.low.of < '\u{80}'
    &&& of.high.hex ==> of.high.of < '\u{80}'
    &&& of.low.of == of.high.of ==> of.low == of.high
}

/// Whether it is a regular expression of this language: a class has a range, `*`
/// and `+` stand behind one character, and there is something between `|`.
pub open spec fn is_bit(of: Bit) -> bool
    decreases of, 0nat,
{
    match of {
        Bit::Sign(_) | Bit::Any => true,
        Bit::Class(_, spans) => spans.len() > 0 && forall|i: int|
            0 <= i < spans.len() ==> is_span(#[trigger] spans[i]),
        Bit::Many(one, _) => is_single(*one) && is_bit(*one),
        Bit::Either(rows) => rows.len() > 0 && forall|i: int|
            0 <= i < rows.len() ==> (#[trigger] rows[i]).len() > 0 && is_row(rows[i]),
        Bit::Maybe(row) => row.len() > 0 && is_row(row),
    }
}

/// Whether each of some parts is.
pub open spec fn is_row(of: Seq<Bit>) -> bool
    decreases of, of.len(),
{
    of.len() == 0 || is_bit(of[0]) && is_row(of.skip(1))
}

/// A pattern of this language in `re2` under the flag `s` takes the whole of a
/// text exactly when its parts, one behind the other, do.
pub proof fn lemma_regular(of: Seq<Bit>, case: Case, s: Text)
    requires
        is_row(of),
        case is Exact || case is Ascii,
    ensures
        regex_matches(Dialect::Re2, row_text(of), "s"@, case, Asks::Whole, s) is Some,
        (regex_matches(Dialect::Re2, row_text(of), "s"@, case, Asks::Whole, s)->0.len() > 0)
            == take(of, case, s, 0, s.len() as int),
{
    let text = row_text(of);
    reads::lemma_read(of, case);
    let tree = reads::row_tree(of, case);
    ends::lemma_ends(of, case, s, fresh(0, 0));
    reveal(regex_matches);
}

} // verus!
