//! What a pattern of texts and of anything between them matches: `(?s)^.*?ab(.*?)c(.*?)$`
//! (specs/mir.md, "Regular expressions").
//!
//! Such a pattern is a list of [`Bit`]s. Its first match is a split of the text in as many
//! parts (`reaches`), and of the splits there are the one whose first part is as short as
//! can be, then the next (`sooner`): `.*?` prefers to stop. A part may be one that has to
//! hold a character that is no space, `( *[^ ].*?)`, or to end in one, `(.*?[^ ])`: either
//! is tried from short to long too. Languages say that of their own
//! patterns (KQL's `parse`), so a lowering that writes one as a regular expression is proved
//! with `lemma_captured` and `lemma_matched`.
//!
//! Here: what the bits are, what is claimed of them and the checks. The proofs are in the
//! modules below.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

mod bool_guid;
mod first_match;
mod numbers;
mod outcomes;
mod places;
mod read_bits;
mod read_row;
mod read_tokens;
mod real;
pub mod shapes;
pub mod shapes_plain;
mod shapes_plain_real;
mod shapes_real;
mod tree;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::anchors::{after_start, entries, lemma_matches_past, lemma_unquoted_head, no_met};
#[cfg(verus_keep_ghost)]
use crate::pattern::{
    Chars, How, Named, Part, Place, State, Tree, Want, all_matches, among, and_go_on, and_hold,
    and_then, behind_pass, captures, each, first_of, fresh, from_here, holding, is_in, is_place,
    less, matches_from, narrowest, outcomes, outcomes_in, passes, room, takes,
};
#[cfg(verus_keep_ghost)]
use crate::perl::*;
#[cfg(verus_keep_ghost)]
use crate::text::{Asks, read_pattern, regex_matches};
#[cfg(verus_keep_ghost)]
use crate::unicode::unicode_space;
use crate::value::Text;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};
#[cfg(verus_keep_ghost)]
use bool_guid::*;
#[cfg(verus_keep_ghost)]
use first_match::*;
#[cfg(verus_keep_ghost)]
use numbers::*;
#[cfg(verus_keep_ghost)]
use outcomes::*;
#[cfg(verus_keep_ghost)]
use places::*;
#[cfg(verus_keep_ghost)]
use read_bits::*;
#[cfg(verus_keep_ghost)]
use read_row::*;
#[cfg(verus_keep_ghost)]
use read_tokens::*;
#[cfg(verus_keep_ghost)]
use real::*;
#[cfg(verus_keep_ghost)]
use tree::*;

verus! {

/// A part of such a pattern.
pub ghost enum Bit {
    /// A text, as it is written.
    Letters(Text),
    /// `.*?`.
    Any,
    /// A group: `(.*?)`, or one that its part has to meet more with.
    Held(Must),
    /// `\s*`: white space, as much as there is tried first.
    Blank,
    /// A group around the pattern of a token.
    Token(Kind),
    /// `\s*?`, or with `true` `[^\S ]*?`: white space but no space (U+0020).
    Gap(bool),
}

/// Which token.
pub ghost enum Kind {
    /// A whole number, with a sign or none.
    Whole,
    /// `true`, `false`, or a whole number.
    Bool,
    /// Thirty-two hexadecimal digits and hyphens at least, a `{` in front or none, a `}`
    /// behind or none.
    Guid,
    /// A number, with a sign or none: hexadecimal, or digits with a `.` and an exponent or
    /// neither, or `inf` or `nan`.
    Real,
}

/// Whether a bit is a group.
pub open spec fn is_group(bit: Bit) -> bool {
    bit is Held || bit is Token
}

/// Whether a bit's part is tried from long to short.
pub open spec fn longer_first(bit: Bit) -> bool {
    bit is Blank || bit is Token
}

/// Whether a character is white space: what `\s` takes in `kusto`.
pub open spec fn is_white(c: char) -> bool {
    unicode_space(c)
}

/// Whether a text is white space alone, and with `true` holds no space (U+0020).
pub open spec fn all_white(t: Text, but_space: bool) -> bool {
    forall|k: int| 0 <= k < t.len() ==> is_white(#[trigger] t[k]) && (but_space ==> t[k] != ' ')
}

/// `0` to `9`.
pub open spec fn is_digit(c: char) -> bool {
    '0' <= c <= '9'
}

/// `0` to `9`, `a` to `f` and `A` to `F`.
pub open spec fn is_hex_digit(c: char) -> bool {
    '0' <= c <= '9' || 'a' <= c <= 'f' || 'A' <= c <= 'F'
}

/// How many characters the sign in front of a text takes.
pub open spec fn signs(t: Text) -> int {
    if t.len() > 0 && (t[0] == '-' || t[0] == '+') {
        1
    } else {
        0
    }
}

/// Digits, one at least.
pub open spec fn is_decimal(t: Text) -> bool {
    t.len() > 0 && forall|k: int| 0 <= k < t.len() ==> is_digit(#[trigger] t[k])
}

/// `0x` or `0X`, and any number of hexadecimal digits.
pub open spec fn is_hexadecimal(t: Text) -> bool {
    &&& t.len() >= 2
    &&& t[0] == '0'
    &&& t[1] == 'x' || t[1] == 'X'
    &&& forall|k: int| 2 <= k < t.len() ==> is_hex_digit(#[trigger] t[k])
}

/// Whether a word stands at a place of a text, each letter in either of its two forms.
pub open spec fn word_at(s: Text, at: int, w: Seq<(char, char)>) -> bool {
    &&& 0 <= at
    &&& at + w.len() <= s.len()
    &&& forall|k: int| 0 <= k < w.len() ==> s[at + k] == (#[trigger] w[k]).0 || s[at + k] == w[k].1
}

/// Whether a text is a word.
pub open spec fn is_word(t: Text, w: Seq<(char, char)>) -> bool {
    t.len() == w.len() && word_at(t, 0, w)
}

/// `true`.
pub open spec fn true_word() -> Seq<(char, char)> {
    seq![('T', 't'), ('R', 'r'), ('U', 'u'), ('E', 'e')]
}

/// `false`.
pub open spec fn false_word() -> Seq<(char, char)> {
    seq![('F', 'f'), ('A', 'a'), ('L', 'l'), ('S', 's'), ('E', 'e')]
}

/// A whole number, with a sign or none.
pub open spec fn is_whole(t: Text) -> bool {
    let u = t.skip(signs(t));
    is_decimal(u) || is_hexadecimal(u)
}

/// A hexadecimal digit or a hyphen.
pub open spec fn is_guid_char(c: char) -> bool {
    c == '-' || is_hex_digit(c)
}

/// A run of such characters, thirty-two at least, between braces or not.
pub open spec fn is_guid(t: Text) -> bool {
    let front: int = if t.len() > 0 && t[0] == '{' {
        1
    } else {
        0
    };
    let back: int = if t.len() > front && t[t.len() - 1] == '}' {
        1
    } else {
        0
    };
    &&& t.len() - front - back >= 32
    &&& forall|k: int| front <= k < t.len() - back ==> is_guid_char(#[trigger] t[k])
}

/// `e` or `E`, a sign or none, and any number of digits.
pub open spec fn is_exponent(t: Text) -> bool {
    &&& t.len() >= 1
    &&& t[0] == 'e' || t[0] == 'E'
    &&& forall|k: int| 1 + signs(t.skip(1)) <= k < t.len() ==> is_digit(#[trigger] t[k])
}

/// Digits, one at least, and in front of them digits and a `.` or neither.
pub open spec fn is_mantissa(t: Text) -> bool {
    is_decimal(t) || exists|d: int|
        0 <= d < t.len() && #[trigger] t[d] == '.' && (forall|k: int|
            0 <= k < d ==> is_digit(#[trigger] t[k])) && is_decimal(t.skip(d + 1))
}

/// A mantissa, with an exponent or none.
pub open spec fn is_decimal_real(t: Text) -> bool {
    exists|k: int|
        0 <= k <= t.len() && is_mantissa(#[trigger] t.take(k)) && (k == t.len() || is_exponent(
            t.skip(k),
        ))
}

/// `inf`.
pub open spec fn inf_word() -> Seq<(char, char)> {
    seq![('I', 'i'), ('N', 'n'), ('F', 'f')]
}

/// `nan`.
pub open spec fn nan_word() -> Seq<(char, char)> {
    seq![('N', 'n'), ('A', 'a'), ('N', 'n')]
}

/// A real number, with a sign or none.
pub open spec fn is_real(t: Text) -> bool {
    let u = t.skip(signs(t));
    is_hexadecimal(u) || is_decimal_real(u) || is_word(u, inf_word()) || is_word(u, nan_word())
}

/// Whether a text is a token of a kind.
pub open spec fn is_token(kind: Kind, t: Text) -> bool {
    match kind {
        Kind::Whole => is_whole(t),
        Kind::Bool => is_word(t, true_word()) || is_word(t, false_word()) || is_whole(t),
        Kind::Guid => is_guid(t),
        Kind::Real => is_real(t),
    }
}

/// What the part of a group has to be.
pub ghost enum Must {
    /// Anything: `(.*?)`.
    Any,
    /// A text with a character that is no space (U+0020): `( *[^ ].*?)`.
    HasSolid,
    /// A text that ends in such a character: `(.*?[^ ])`.
    EndsSolid,
}

/// Whether a text has a character that is no space (U+0020).
pub open spec fn has_solid(t: Text) -> bool {
    exists|k: int| 0 <= k < t.len() && #[trigger] t[k] != ' '
}

/// Whether a text ends in one.
pub open spec fn ends_solid(t: Text) -> bool {
    t.len() > 0 && t[t.len() - 1] != ' '
}

/// Whether a text may be the part of a bit.
pub open spec fn meets(bit: Bit, part: Text) -> bool {
    match bit {
        Bit::Held(Must::HasSolid) => has_solid(part),
        Bit::Held(Must::EndsSolid) => ends_solid(part),
        Bit::Blank => all_white(part, false),
        Bit::Token(kind) => is_token(kind, part),
        Bit::Gap(but_space) => all_white(part, but_space),
        _ => true,
    }
}

// ------------------------------------------------------------------ the splits
/// Whether some texts are a split of what stands from a place on: a part for each bit, up to
/// the end where the pattern is `closed`.
pub open spec fn reaches(bits: Seq<Bit>, closed: bool, s: Text, at: nat, of: Seq<Text>) -> bool
    decreases bits.len(),
{
    &&& of.len() == bits.len()
    &&& at <= s.len()
    &&& if bits.len() == 0 {
        closed ==> at == s.len()
    } else {
        let n = of[0].len();
        &&& at + n <= s.len()
        &&& of[0] == s.subrange(at as int, (at + n) as int)
        &&& bits[0] matches Bit::Letters(t) ==> of[0] == t
        &&& meets(bits[0], of[0])
        &&& reaches(bits.skip(1), closed, s, at + n, of.skip(1))
    }
}

/// Whether one split of some bits is tried before another: of the first part whose length
/// differs, the longer is where its bit takes from long to short, the shorter elsewhere.
pub open spec fn sooner(bits: Seq<Bit>, a: Seq<Text>, b: Seq<Text>) -> bool
    decreases a.len(),
{
    bits.len() > 0 && a.len() > 0 && b.len() > 0 && if a[0].len() == b[0].len() {
        sooner(bits.skip(1), a.skip(1), b.skip(1))
    } else if longer_first(bits[0]) {
        a[0].len() > b[0].len()
    } else {
        a[0].len() < b[0].len()
    }
}

/// Whether a split is the one that a pattern finds.
pub open spec fn is_first(bits: Seq<Bit>, closed: bool, s: Text, at: nat, of: Seq<Text>) -> bool {
    &&& reaches(bits, closed, s, at, of)
    &&& forall|o: Seq<Text>| #[trigger] reaches(bits, closed, s, at, o) ==> !sooner(bits, o, of)
}

/// How many groups some bits hold.
pub open spec fn held(bits: Seq<Bit>) -> nat
    decreases bits.len(),
{
    if bits.len() == 0 {
        0
    } else {
        held(bits.skip(1)) + if is_group(bits[0]) {
            1nat
        } else {
            0
        }
    }
}

/// What the groups hold behind a split, `n` of them being before it.
pub open spec fn holds_of(
    bits: Seq<Bit>,
    n: nat,
    at: nat,
    of: Seq<Text>,
    groups: Seq<Option<(nat, nat)>>,
) -> Seq<Option<(nat, nat)>>
    decreases bits.len(),
{
    if bits.len() == 0 || of.len() == 0 {
        groups
    } else {
        let to = at + of[0].len();
        if is_group(bits[0]) {
            holds_of(bits.skip(1), n + 1, to, of.skip(1), groups.update(n as int, Some((at, to))))
        } else {
            holds_of(bits.skip(1), n, to, of.skip(1), groups)
        }
    }
}

/// What a pattern finds in a text: the first split of it, or nothing where there is none.
pub open spec fn finds(
    bits: Seq<Bit>,
    seen: bool,
    closed: bool,
    s: Text,
    groups: nat,
    of: Seq<crate::pattern::Found>,
) -> bool {
    if of.len() == 0 {
        forall|o: Seq<Text>| !#[trigger] reaches(bits, closed, s, 0, o)
    } else {
        exists|o: Seq<Text>| #[trigger]
            is_first(bits, closed, s, 0, o) && of[0].end.groups == if seen {
                holds_of(bits, 0, 0, o, fresh(0, groups).groups)
            } else {
                fresh(0, groups).groups
            }
    }
}

/// The matches of `^` and such a pattern.
pub proof fn lemma_finds(bits: Seq<Bit>, seen: bool, closed: bool, s: Text, groups: nat)
    requires
        seen ==> held(bits) <= groups,
    ensures
        finds(
            bits,
            seen,
            closed,
            s,
            groups,
            all_matches(
                Dialect::Kusto,
                after_start(tree_of(bits, 0, seen, closed)),
                s,
                groups,
                false,
            ),
        ),
{
    let rest = tree_of(bits, 0, seen, closed);
    let t = after_start(rest);
    let st = fresh(0, groups);
    let d = Dialect::Kusto;
    reveal(is_place);
    assert(outcomes(Tree::At(Place::Start), s, st) == seq![st]);
    lemma_each_one(st, and_then(rest, s));
    assert(outcomes(t, s, st) == outcomes(rest, s, st));
    lemma_first(bits, 0, seen, closed, s, st);
    lemma_matches_past(d, rest, s, groups, 1, None);
    let all = matches_from(d, t, s, groups, 0, None);
    match from_here(t, s, groups, 0, Want::Any) {
        Some(x) => {
            assert(all.len() > 0 && all[0].end == x);
        },
        None => {
            assert(all.len() == 0);
        },
    }
}

// ------------------------------------------------------------------ the text
/// Whether a character stands in such a pattern behind a `\`: one of ASCII's signs, but for
/// `_`, and for `<` and `>`, which Kusto refuses so.
pub open spec fn is_sign(c: char) -> bool {
    ('!' <= c <= '/' || ':' <= c <= '@' || '[' <= c <= '`' || '{' <= c <= '~') && c != '_' && c
        != '<' && c != '>'
}

/// A character as a pattern of itself.
pub open spec fn sign_of(c: char) -> Text {
    if is_sign(c) {
        seq!['\\', c]
    } else {
        seq![c]
    }
}

/// A text as a pattern of itself.
pub open spec fn escaped(t: Text) -> Text
    decreases t.len(),
{
    if t.len() == 0 {
        Seq::empty()
    } else {
        sign_of(t[0]) + escaped(t.skip(1))
    }
}

/// `((?:[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)))`.
pub open spec fn whole_text() -> Text {
    seq!['(', '(', '?', ':'] + sign_text() + seq!['(', '?', ':'] + hex_text() + seq!['|']
        + digit_text() + seq![')', ')', ')']
}

/// `[-+]?`.
pub open spec fn sign_text() -> Text {
    seq!['[', '-', '+', ']', '?']
}

/// `0[xX][0-9a-fA-F]*`.
pub open spec fn hex_text() -> Text {
    seq!['0', '[', 'x', 'X', ']', '[', '0', '-', '9', 'a', '-', 'f', 'A', '-', 'F', ']', '*']
}

/// `[0-9]+`.
pub open spec fn digit_text() -> Text {
    seq!['[', '0', '-', '9', ']', '+']
}

/// `(?:0[xX][0-9a-fA-F]*|[0-9]+)`.
pub open spec fn either_text() -> Text {
    seq!['(', '?', ':'] + hex_text() + seq!['|'] + digit_text() + seq![')']
}

/// A word, each letter as a class of its two forms.
pub open spec fn word_text(w: Seq<(char, char)>) -> Text
    decreases w.len(),
{
    if w.len() == 0 {
        Seq::empty()
    } else {
        seq!['[', w[0].0, w[0].1, ']'] + word_text(w.skip(1))
    }
}

/// `[Tt][Rr][Uu][Ee]|[Ff][Aa][Ll][Ss][Ee]|[-+]?(?:0[xX][0-9a-fA-F]*|[0-9]+)`.
pub open spec fn bool_inside() -> Text {
    word_text(true_word()) + seq!['|'] + word_text(false_word()) + seq!['|'] + sign_text()
        + either_text()
}

/// `\{?[-0-9A-Fa-f]{32,}\}?`.
pub open spec fn guid_inside() -> Text {
    seq!['\\', '{', '?'] + seq!['[', '-', '0', '-', '9', 'A', '-', 'F', 'a', '-', 'f', ']'] + seq![
        '{',
        '3',
        '2',
        ',',
        '}',
    ] + seq!['\\', '}', '?']
}

/// `(?:[0-9]*\.)?[0-9]+(?:[eE][-+]?[0-9]*)?`.
pub open spec fn mantissa_text() -> Text {
    seq!['(', '?', ':', '[', '0', '-', '9', ']', '*', '\\', '.', ')', '?'] + digit_text() + seq![
        '(',
        '?',
        ':',
        '[',
        'e',
        'E',
        ']',
        '[',
        '-',
        '+',
        ']',
        '?',
        '[',
        '0',
        '-',
        '9',
        ']',
        '*',
        ')',
        '?',
    ]
}

/// `[-+]?(?:0[xX][0-9a-fA-F]*|…|[Ii][Nn][Ff]|[Nn][Aa][Nn])`.
pub open spec fn real_inside() -> Text {
    sign_text() + seq!['(', '?', ':'] + hex_text() + seq!['|'] + mantissa_text() + seq!['|']
        + word_text(inf_word()) + seq!['|'] + word_text(nan_word()) + seq![')']
}

/// A token in `((?:` and `))`.
pub open spec fn wrapped(inside: Text) -> Text {
    seq!['(', '(', '?', ':'] + inside + seq![')', ')']
}

/// A bit as it is written.
pub open spec fn bit_text(of: Bit) -> Text {
    match of {
        Bit::Letters(t) => escaped(t),
        Bit::Any => seq!['.', '*', '?'],
        Bit::Held(Must::Any) => seq!['(', '.', '*', '?', ')'],
        Bit::Held(Must::HasSolid) => seq!['(', ' ', '*', '[', '^', ' ', ']', '.', '*', '?', ')'],
        Bit::Held(Must::EndsSolid) => seq!['(', '.', '*', '?', '[', '^', ' ', ']', ')'],
        Bit::Blank => seq!['\\', 's', '*'],
        Bit::Token(Kind::Whole) => whole_text(),
        Bit::Token(Kind::Bool) => wrapped(bool_inside()),
        Bit::Token(Kind::Guid) => wrapped(guid_inside()),
        Bit::Token(Kind::Real) => wrapped(real_inside()),
        Bit::Gap(false) => seq!['\\', 's', '*', '?'],
        Bit::Gap(true) => seq!['[', '^', '\\', 'S', ' ', ']', '*', '?'],
    }
}

/// Bits as they are written, and the `$` behind them.
pub open spec fn body(bits: Seq<Bit>, closed: bool) -> Text
    decreases bits.len(),
{
    if bits.len() == 0 {
        if closed {
            seq!['$']
        } else {
            Seq::empty()
        }
    } else {
        bit_text(bits[0]) + body(bits.skip(1), closed)
    }
}

/// The whole pattern.
pub open spec fn lazy_text(bits: Seq<Bit>, closed: bool) -> Text {
    "(?s)^"@ + body(bits, closed)
}

/// Whether nothing at the start of a text says how often what stands before it is repeated.
pub open spec fn starts_well(t: Text) -> bool {
    t.len() > 0 ==> t[0] != '*' && t[0] != '+' && t[0] != '?' && t[0] != '{'
}

/// The reader reads such a pattern as its tree.
pub proof fn lemma_read(bits: Seq<Bit>, closed: bool, asks: Asks)
    requires
        !(asks is Every || asks is Groups),
    ensures
        read_pattern(
            Dialect::Kusto,
            lazy_text(bits, closed),
            Seq::empty(),
            Case::Exact,
            asks,
        ) matches Some(of) && of.tree == after_start(
            tree_of(bits, 0, asks is First || asks is Groups, closed),
        ) && of.groups == (if asks is First || asks is Groups {
            held(bits)
        } else {
            0
        }),
{
    let seen = asks is First || asks is Groups;
    let none = Seq::<char>::empty();
    let f0 = Flags {
        case: Case::Exact,
        dot: none.contains('s'),
        lines: none.contains('m'),
        spaced: none.contains('x'),
        swapped: false,
    };
    lemma_whole_read(bits, closed, f0);
    lemma_met_behind(bits, no_met());
    lemma_kept(bits, 0, seen, closed);
    let of = if seen {
        Kept::All
    } else {
        Kept::None
    };
    let start = Tree::At(Place::Start);
    assert(keeping(of, Seq::empty(), start) == start);
    assert(agreed(Dialect::Kusto, start));
    assert(agreed(Dialect::Kusto, after_start(tree_of(bits, 0, seen, closed))));
    reveal(read_pattern);
}

/// Such a pattern finds the first split of a text, or nothing where there is none.
pub proof fn lemma_matched(bits: Seq<Bit>, closed: bool, asks: Asks, s: Text)
    requires
        asks is Part || asks is First,
    ensures
        regex_matches(
            Dialect::Kusto,
            lazy_text(bits, closed),
            Seq::empty(),
            Case::Exact,
            asks,
            s,
        ) matches Some(all) && ((all.len() > 0) == exists|o: Seq<Text>| #[trigger]
            reaches(bits, closed, s, 0, o)),
{
    let seen = asks is First || asks is Groups;
    lemma_read(bits, closed, asks);
    reveal(regex_matches);
    lemma_finds(
        bits,
        seen,
        closed,
        s,
        if seen {
            held(bits)
        } else {
            0
        },
    );
}

/// Which group a bit is: how many before it hold one, and itself.
pub open spec fn number_of_bit(bits: Seq<Bit>, i: int) -> nat {
    held(bits.take(i)) + 1
}

/// What a group holds behind a split: the part of its bit.
proof fn lemma_holds(
    bits: Seq<Bit>,
    n: nat,
    at: nat,
    closed: bool,
    s: Text,
    of: Seq<Text>,
    groups: Seq<Option<(nat, nat)>>,
    i: int,
)
    requires
        0 <= i < bits.len(),
        is_group(bits[i]),
        reaches(bits, closed, s, at, of),
        n + held(bits) <= groups.len(),
    ensures
        held(bits.take(i)) < held(bits),
        holds_of(bits, n, at, of, groups).len() == groups.len(),
        holds_of(bits, n, at, of, groups)[(n + held(bits.take(i))) as int] matches Some((from, to))
            && from <= to <= s.len() && s.subrange(from as int, to as int) == of[i],
    decreases bits.len(),
{
    let more = bits.skip(1);
    let to = at + of[0].len();
    if i == 0 {
        assert(bits.take(0) =~= Seq::<Bit>::empty());
        lemma_before_stays(more, n + 1, to, of.skip(1), groups.update(n as int, Some((at, to))), n);
    } else {
        assert(bits.take(i).skip(1) =~= more.take(i - 1));
        assert(bits.take(i)[0] == bits[0]);
        assert(more[i - 1] == bits[i]);
        assert(of.skip(1)[i - 1] == of[i]);
        if is_group(bits[0]) {
            lemma_holds(
                more,
                n + 1,
                to,
                closed,
                s,
                of.skip(1),
                groups.update(n as int, Some((at, to))),
                i - 1,
            );
        } else {
            lemma_holds(more, n, to, closed, s, of.skip(1), groups, i - 1);
        }
    }
}

/// What a group before some bits holds, they leave.
proof fn lemma_before_stays(
    bits: Seq<Bit>,
    n: nat,
    at: nat,
    of: Seq<Text>,
    groups: Seq<Option<(nat, nat)>>,
    k: nat,
)
    requires
        k < n,
        n + held(bits) <= groups.len(),
    ensures
        holds_of(bits, n, at, of, groups).len() == groups.len(),
        holds_of(bits, n, at, of, groups)[k as int] == groups[k as int],
    decreases bits.len(),
{
    if bits.len() > 0 && of.len() > 0 {
        let to = at + of[0].len();
        if is_group(bits[0]) {
            let next = groups.update(n as int, Some((at, to)));
            lemma_before_stays(bits.skip(1), n + 1, to, of.skip(1), next, k);
        } else {
            lemma_before_stays(bits.skip(1), n, to, of.skip(1), groups, k);
        }
    }
}

/// Whether the groups of a match are the parts of a split.
pub open spec fn holds_parts(bits: Seq<Bit>, groups: Seq<Option<Text>>, of: Seq<Text>) -> bool {
    &&& groups.len() == held(bits) + 1
    &&& forall|i: int|
        0 <= i < bits.len() && is_group(#[trigger] bits[i]) ==> number_of_bit(bits, i)
            < groups.len() && groups[number_of_bit(bits, i) as int] == Some(of[i])
}

/// The first match of such a pattern holds the parts of the first split.
pub proof fn lemma_captured(bits: Seq<Bit>, closed: bool, s: Text)
    ensures
        regex_matches(
            Dialect::Kusto,
            lazy_text(bits, closed),
            Seq::empty(),
            Case::Exact,
            Asks::First,
            s,
        ) matches Some(all) && if all.len() == 0 {
            forall|o: Seq<Text>| !#[trigger] reaches(bits, closed, s, 0, o)
        } else {
            exists|o: Seq<Text>| #[trigger]
                is_first(bits, closed, s, 0, o) && holds_parts(bits, all[0].groups, o)
        },
{
    let asks = Asks::First;
    let n = held(bits);
    lemma_read(bits, closed, asks);
    reveal(regex_matches);
    lemma_finds(bits, true, closed, s, n);
    let t = after_start(tree_of(bits, 0, true, closed));
    let found = all_matches(Dialect::Kusto, t, s, n, false);
    let all = regex_matches(
        Dialect::Kusto,
        lazy_text(bits, closed),
        Seq::empty(),
        Case::Exact,
        asks,
        s,
    )->0;
    if found.len() > 0 {
        let none = fresh(0, n).groups;
        let o = choose|o: Seq<Text>| #[trigger]
            is_first(bits, closed, s, 0, o) && found[0].end.groups == holds_of(bits, 0, 0, o, none);
        lemma_holds_all(bits, 0, 0, o, none);
        assert forall|i: int|
            0 <= i < bits.len() && is_group(#[trigger] bits[i]) implies number_of_bit(bits, i)
            < all[0].groups.len() && all[0].groups[number_of_bit(bits, i) as int] == Some(o[i]) by {
            lemma_holds(bits, 0, 0, closed, s, o, none, i);
        }
        assert(holds_parts(bits, all[0].groups, o));
    }
}

/// There are as many groups behind it as before.
proof fn lemma_holds_all(
    bits: Seq<Bit>,
    n: nat,
    at: nat,
    of: Seq<Text>,
    groups: Seq<Option<(nat, nat)>>,
)
    ensures
        holds_of(bits, n, at, of, groups).len() == groups.len(),
    decreases bits.len(),
{
    if bits.len() > 0 && of.len() > 0 {
        let to = at + of[0].len();
        if is_group(bits[0]) {
            lemma_holds_all(
                bits.skip(1),
                n + 1,
                to,
                of.skip(1),
                groups.update(n as int, Some((at, to))),
            );
        } else {
            lemma_holds_all(bits.skip(1), n, to, of.skip(1), groups);
        }
    }
}

// ------------------------------------------------------------------ checks
/// `*b` of "bb" is the whole text where it has to end there, and its first letter where not.
proof fn check_the_first_split_is_the_shortest()
    ensures
        reaches(
            seq![Bit::Any, Bit::Letters(seq!['b'])],
            true,
            seq!['b', 'b'],
            0,
            seq![seq!['b'], seq!['b']],
        ),
        !reaches(
            seq![Bit::Any, Bit::Letters(seq!['b'])],
            true,
            seq!['b', 'b'],
            0,
            seq![Seq::empty(), seq!['b']],
        ),
        reaches(
            seq![Bit::Any, Bit::Letters(seq!['b'])],
            false,
            seq!['b', 'b'],
            0,
            seq![Seq::empty(), seq!['b']],
        ),
        sooner(
            seq![Bit::Any, Bit::Letters(seq!['b'])],
            seq![Seq::empty(), seq!['b']],
            seq![seq!['b'], seq!['b']],
        ),
{
    let bits = seq![Bit::Any, Bit::Letters(seq!['b'])];
    let s = seq!['b', 'b'];
    let b = seq!['b'];
    let none = Seq::<char>::empty();
    let last = bits.skip(1);
    assert(last =~= seq![Bit::Letters(b)]);
    assert(last.skip(1) =~= Seq::empty());
    assert(s.subrange(0, 1) =~= b);
    assert(s.subrange(1, 2) =~= b);
    assert(s.subrange(0, 0) =~= none);
    assert(seq![b, b].skip(1) =~= seq![b]);
    assert(seq![none, b].skip(1) =~= seq![b]);
    assert(seq![b].skip(1) =~= Seq::<Text>::empty());
    assert(reaches(last.skip(1), true, s, 2, seq![b].skip(1)));
    assert(!reaches(last.skip(1), true, s, 1, seq![b].skip(1)));
    assert(reaches(last.skip(1), false, s, 1, seq![b].skip(1)));
    assert(reaches(last, true, s, 1, seq![b]));
    assert(!reaches(last, true, s, 0, seq![b]));
    assert(reaches(last, false, s, 0, seq![b]));
}

} // verus!
